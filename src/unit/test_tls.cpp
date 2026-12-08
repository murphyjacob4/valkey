/*
 * Copyright (c) Valkey Contributors
 * All rights reserved.
 * SPDX-License-Identifier: BSD-3-Clause
 */

#include "generated_wrappers.hpp"

#include <gtest/gtest.h>

#if defined(USE_OPENSSL) && USE_OPENSSL == 1

#include <arpa/inet.h>
#include <errno.h>
#include <fcntl.h>
#include <netinet/in.h>
#include <openssl/evp.h>
#include <openssl/objects.h>
#include <openssl/ssl.h>
#include <openssl/x509.h>
#include <signal.h>
#include <string.h>
#include <sys/socket.h>
#include <unistd.h>

#define _Static_assert static_assert
extern "C" {
#include "ae.h"
#include "connection.h"
#include "server.h"
extern SSL_CTX *valkey_tls_ctx;
extern SSL_CTX *valkey_tls_client_ctx;
}
#undef _Static_assert

static int g_accept_calls = 0;
static int g_connect_calls = 0;
static int g_read_calls = 0;
static int g_write_calls = 0;

static void onTestAccept(connection *conn) {
    UNUSED(conn);
    g_accept_calls++;
}

static void onTestConnect(connection *conn) {
    UNUSED(conn);
    g_connect_calls++;
}

static void onTestRead(connection *conn) {
    UNUSED(conn);
    g_read_calls++;
}

static void onTestWrite(connection *conn) {
    UNUSED(conn);
    g_write_calls++;
}

static void ensureConnTypesInitialized(void) {
    int saved_verbosity = server.verbosity;
    server.verbosity = LL_NOTHING;
    ConnectionType *ct = connectionByType(CONN_TYPE_SOCKET);
    server.verbosity = saved_verbosity;
    if (ct == NULL) {
        connTypeInitialize();
    }
}

static int setNonBlocking(int fd) {
    int flags = fcntl(fd, F_GETFL, 0);
    if (flags == -1) return -1;
    return fcntl(fd, F_SETFL, flags | O_NONBLOCK);
}

static void setSmallSocketBuffers(int fd0, int fd1) {
    int bufsz = 4096;
    setsockopt(fd0, SOL_SOCKET, SO_SNDBUF, &bufsz, sizeof(bufsz));
    setsockopt(fd0, SOL_SOCKET, SO_RCVBUF, &bufsz, sizeof(bufsz));
    setsockopt(fd1, SOL_SOCKET, SO_SNDBUF, &bufsz, sizeof(bufsz));
    setsockopt(fd1, SOL_SOCKET, SO_RCVBUF, &bufsz, sizeof(bufsz));
}

static int addLargeDummyExtension(X509 *cert, size_t payload_len) {
    unsigned char *buf = (unsigned char *)zmalloc(payload_len);
    memset(buf, 'A', payload_len);
    ASN1_OCTET_STRING *oct = ASN1_OCTET_STRING_new();
    ASN1_OBJECT *obj = OBJ_txt2obj("1.3.6.1.4.1.99999.1", 1);
    X509_EXTENSION *ext = NULL;
    int ok = 0;
    if (oct && obj && ASN1_OCTET_STRING_set(oct, buf, (int)payload_len)) {
        ext = X509_EXTENSION_create_by_OBJ(NULL, obj, 0, oct);
        if (ext && X509_add_ext(cert, ext, -1)) {
            ok = 1;
        }
    }
    X509_EXTENSION_free(ext);
    ASN1_OBJECT_free(obj);
    ASN1_OCTET_STRING_free(oct);
    zfree(buf);
    return ok;
}

static int generateTestCertAndKey(EVP_PKEY **out_key, X509 **out_cert, size_t extra_ext_len) {
    EVP_PKEY_CTX *pctx = EVP_PKEY_CTX_new_id(EVP_PKEY_EC, NULL);
    EVP_PKEY *pkey = NULL;
    X509 *cert = NULL;
    X509_NAME *name = NULL;

    if (!pctx) goto error;
    if (EVP_PKEY_keygen_init(pctx) <= 0) goto error;
    if (EVP_PKEY_CTX_set_ec_paramgen_curve_nid(pctx, NID_X9_62_prime256v1) <= 0) goto error;
    if (EVP_PKEY_keygen(pctx, &pkey) <= 0) goto error;
    EVP_PKEY_CTX_free(pctx);
    pctx = NULL;

    cert = X509_new();
    if (!cert) goto error;
    if (X509_set_version(cert, 2) != 1) goto error;
    if (ASN1_INTEGER_set(X509_get_serialNumber(cert), 1) != 1) goto error;
#if OPENSSL_VERSION_NUMBER >= 0x10100000L
    X509_gmtime_adj(X509_getm_notBefore(cert), -60);
    X509_gmtime_adj(X509_getm_notAfter(cert), 3600);
#else
    X509_gmtime_adj(X509_get_notBefore(cert), -60);
    X509_gmtime_adj(X509_get_notAfter(cert), 3600);
#endif
    if (X509_set_pubkey(cert, pkey) != 1) goto error;

    name = X509_get_subject_name(cert);
    if (!name) goto error;
    if (X509_NAME_add_entry_by_txt(name, "CN", MBSTRING_ASC, (const unsigned char *)"valkey-test", -1, -1, 0) != 1) {
        goto error;
    }
    if (X509_set_issuer_name(cert, name) != 1) goto error;
    if (extra_ext_len > 0 && !addLargeDummyExtension(cert, extra_ext_len)) goto error;
    if (X509_sign(cert, pkey, EVP_sha256()) <= 0) goto error;

    *out_key = pkey;
    *out_cert = cert;
    return 1;

error:
    if (pctx) EVP_PKEY_CTX_free(pctx);
    if (cert) X509_free(cert);
    if (pkey) EVP_PKEY_free(pkey);
    return 0;
}

static SSL_CTX *createTestSSLContext(int is_server, int tls12_only, EVP_PKEY *pkey, X509 *cert) {
    SSL_CTX *ctx = SSL_CTX_new(is_server ? TLS_server_method() : TLS_client_method());
    if (!ctx) return NULL;
    SSL_CTX_set_mode(ctx, SSL_MODE_ENABLE_PARTIAL_WRITE | SSL_MODE_ACCEPT_MOVING_WRITE_BUFFER);
    SSL_CTX_set_verify(ctx, SSL_VERIFY_NONE, NULL);
    if (tls12_only) {
        SSL_CTX_set_min_proto_version(ctx, TLS1_2_VERSION);
        SSL_CTX_set_max_proto_version(ctx, TLS1_2_VERSION);
#ifdef SSL_OP_ALLOW_CLIENT_RENEGOTIATION
        if (is_server) {
            SSL_CTX_set_options(ctx, SSL_OP_ALLOW_CLIENT_RENEGOTIATION);
        }
#endif
    }
    if (is_server) {
        if (SSL_CTX_use_certificate(ctx, cert) != 1 || SSL_CTX_use_PrivateKey(ctx, pkey) != 1) {
            SSL_CTX_free(ctx);
            return NULL;
        }
    }
    return ctx;
}

static int createLoopbackListener(int *out_port) {
    int lfd = socket(AF_INET, SOCK_STREAM, 0);
    if (lfd < 0) return -1;

    int yes = 1;
    setsockopt(lfd, SOL_SOCKET, SO_REUSEADDR, &yes, sizeof(yes));

    struct sockaddr_in addr;
    memset(&addr, 0, sizeof(addr));
    addr.sin_family = AF_INET;
    addr.sin_addr.s_addr = htonl(INADDR_LOOPBACK);
    addr.sin_port = 0;

    if (bind(lfd, (struct sockaddr *)&addr, sizeof(addr)) != 0 || listen(lfd, 8) != 0) {
        close(lfd);
        return -1;
    }

    socklen_t len = sizeof(addr);
    if (getsockname(lfd, (struct sockaddr *)&addr, &len) != 0) {
        close(lfd);
        return -1;
    }

    *out_port = ntohs(addr.sin_port);
    return lfd;
}

class TlsWantFlagsTest : public ::testing::Test {
  protected:
    SSL_CTX *orig_tls_ctx;
    SSL_CTX *orig_tls_client_ctx;
    SSL_CTX *server_ctx;
    SSL_CTX *client_ctx;
    EVP_PKEY *test_key;
    X509 *test_cert;
    int orig_io_threads_num;
    int orig_active_io_threads_num;

    void SetUp() override {
        signal(SIGPIPE, SIG_IGN);
        g_accept_calls = 0;
        g_connect_calls = 0;
        g_read_calls = 0;
        g_write_calls = 0;

        server.logfile = strdup("");
        server.syslog_enabled = 0;
        server.debug_force_tls_write_error = 0;
        orig_io_threads_num = server.io_threads_num;
        orig_active_io_threads_num = server.active_io_threads_num;
        server.io_threads_num = 0;
        server.active_io_threads_num = 0;

        ensureConnTypesInitialized();
        server.el = aeCreateEventLoop(1024);
        ASSERT_NE(server.el, (aeEventLoop *)NULL);

        test_key = NULL;
        test_cert = NULL;
        ASSERT_EQ(generateTestCertAndKey(&test_key, &test_cert, 0), 1);

        server_ctx = createTestSSLContext(1, 0, test_key, test_cert);
        client_ctx = createTestSSLContext(0, 0, NULL, NULL);
        ASSERT_NE(server_ctx, (SSL_CTX *)NULL);
        ASSERT_NE(client_ctx, (SSL_CTX *)NULL);

        orig_tls_ctx = valkey_tls_ctx;
        orig_tls_client_ctx = valkey_tls_client_ctx;
        valkey_tls_ctx = server_ctx;
        valkey_tls_client_ctx = client_ctx;
    }

    void TearDown() override {
        server.debug_force_tls_write_error = 0;
        server.io_threads_num = orig_io_threads_num;
        server.active_io_threads_num = orig_active_io_threads_num;

        valkey_tls_ctx = orig_tls_ctx;
        valkey_tls_client_ctx = orig_tls_client_ctx;

        if (server_ctx) {
            SSL_CTX_free(server_ctx);
            server_ctx = NULL;
        }
        if (client_ctx) {
            SSL_CTX_free(client_ctx);
            client_ctx = NULL;
        }
        if (test_cert) {
            X509_free(test_cert);
            test_cert = NULL;
        }
        if (test_key) {
            EVP_PKEY_free(test_key);
            test_key = NULL;
        }
        if (server.el) {
            aeDeleteEventLoop(server.el);
            server.el = NULL;
        }
        if (server.logfile) {
            free(server.logfile);
            server.logfile = NULL;
        }
    }

    /* Drive a server-side Valkey TLS connection (connCreateAcceptedTLS) and a peer client SSL*
     * over a non-blocking socketpair until both sides finish the handshake. */
    void establishAcceptedPair(connection **out_conn, SSL **out_peer_ssl, int *out_peer_fd, int small_bufs) {
        int sv[2];
        ASSERT_EQ(socketpair(AF_UNIX, SOCK_STREAM, 0, sv), 0);
        ASSERT_EQ(setNonBlocking(sv[0]), 0);
        ASSERT_EQ(setNonBlocking(sv[1]), 0);
        if (small_bufs) {
            setSmallSocketBuffers(sv[0], sv[1]);
        }

        int no_auth = TLS_CLIENT_AUTH_NO;
        connection *conn = connCreateAccepted(connectionTypeTls(), sv[0], &no_auth);
        ASSERT_NE(conn, (connection *)NULL);
        ASSERT_EQ(conn->state, CONN_STATE_ACCEPTING);

        SSL *peer = SSL_new(client_ctx);
        ASSERT_NE(peer, (SSL *)NULL);
        SSL_set_fd(peer, sv[1]);
        SSL_set_connect_state(peer);

        ASSERT_EQ(connAccept(conn, onTestAccept), C_OK);

        int peer_done = 0;
        for (int i = 0; i < 200 && (conn->state != CONN_STATE_CONNECTED || !peer_done); i++) {
            if (!peer_done) {
                int r = SSL_connect(peer);
                if (r == 1) {
                    peer_done = 1;
                } else {
                    int err = SSL_get_error(peer, r);
                    ASSERT_TRUE(err == SSL_ERROR_WANT_READ || err == SSL_ERROR_WANT_WRITE);
                }
            }
            if (conn->state == CONN_STATE_ACCEPTING) {
                int mask = aeGetFileEvents(server.el, conn->fd);
                ASSERT_NE(mask, AE_NONE);
                conn->type->ae_handler(server.el, conn->fd, conn, mask);
            }
        }

        ASSERT_EQ(conn->state, CONN_STATE_CONNECTED);
        ASSERT_EQ(peer_done, 1);

        *out_conn = conn;
        *out_peer_ssl = peer;
        *out_peer_fd = sv[1];
    }

    /* Establish a TLS 1.2 server-side Valkey connection over a socketpair with custom contexts. */
    void establishTls12AcceptedPair(SSL_CTX *tls12_srv_ctx,
                                    SSL_CTX *tls12_cli_ctx,
                                    connection **out_conn,
                                    SSL **out_peer_ssl,
                                    int *out_peer_fd,
                                    int small_bufs) {
        SSL_CTX *saved_srv_ctx = valkey_tls_ctx;
        SSL_CTX *saved_cli_ctx = client_ctx;
        valkey_tls_ctx = tls12_srv_ctx;
        client_ctx = tls12_cli_ctx;

        establishAcceptedPair(out_conn, out_peer_ssl, out_peer_fd, small_bufs);

        valkey_tls_ctx = saved_srv_ctx;
        client_ctx = saved_cli_ctx;
    }
};

/* Regression: completing SSL_accept() after SSL_ERROR_WANT_READ must not leave
 * TLS_CONN_FLAG_WRITE_WANT_READ set once the connection transitions to CONNECTED. */
TEST_F(TlsWantFlagsTest, HandshakeAcceptDoesNotLeakWantFlags) {
    int sv[2];
    ASSERT_EQ(socketpair(AF_UNIX, SOCK_STREAM, 0, sv), 0);
    ASSERT_EQ(setNonBlocking(sv[0]), 0);
    ASSERT_EQ(setNonBlocking(sv[1]), 0);

    int no_auth = TLS_CLIENT_AUTH_NO;
    connection *conn = connCreateAccepted(connectionTypeTls(), sv[0], &no_auth);
    ASSERT_NE(conn, (connection *)NULL);

    SSL *peer = SSL_new(client_ctx);
    ASSERT_NE(peer, (SSL *)NULL);
    SSL_set_fd(peer, sv[1]);
    SSL_set_connect_state(peer);

    /* Peer has not sent ClientHello yet: SSL_accept() must hit WANT_READ and arm AE_READABLE. */
    ASSERT_EQ(connAccept(conn, onTestAccept), C_OK);
    EXPECT_EQ(conn->state, CONN_STATE_ACCEPTING);
    EXPECT_EQ(aeGetFileEvents(server.el, conn->fd), AE_READABLE);

    int peer_done = 0;
    for (int i = 0; i < 200 && (conn->state != CONN_STATE_CONNECTED || !peer_done); i++) {
        if (!peer_done) {
            int r = SSL_connect(peer);
            if (r == 1) peer_done = 1;
        }
        if (conn->state == CONN_STATE_ACCEPTING) {
            int mask = aeGetFileEvents(server.el, conn->fd);
            ASSERT_NE(mask, AE_NONE);
            conn->type->ae_handler(server.el, conn->fd, conn, mask);
        }
    }

    ASSERT_EQ(conn->state, CONN_STATE_CONNECTED);
    ASSERT_EQ(peer_done, 1);
    EXPECT_EQ(g_accept_calls, 1);

    /* Immediately after handshake, with only write_handler installed, AE_READABLE must NOT be armed. */
    ASSERT_EQ(connSetReadHandler(conn, NULL), C_OK);
    ASSERT_EQ(connSetWriteHandler(conn, onTestWrite), C_OK);
    EXPECT_EQ(aeGetFileEvents(server.el, conn->fd), AE_WRITABLE);

    g_write_calls = 0;
    conn->type->ae_handler(server.el, conn->fd, conn, AE_READABLE);
    EXPECT_EQ(g_write_calls, 0);

    /* With only read_handler installed, AE_WRITABLE must NOT be armed. */
    ASSERT_EQ(connSetWriteHandler(conn, NULL), C_OK);
    ASSERT_EQ(connSetReadHandler(conn, onTestRead), C_OK);
    EXPECT_EQ(aeGetFileEvents(server.el, conn->fd), AE_READABLE);

    connClose(conn);
    SSL_free(peer);
    close(sv[1]);
}

/* Regression: completing SSL_connect() after SSL_ERROR_WANT_READ must not leave
 * TLS_CONN_FLAG_WRITE_WANT_READ set once the connection transitions to CONNECTED. */
TEST_F(TlsWantFlagsTest, HandshakeConnectDoesNotLeakWantFlags) {
    int port = 0;
    int lfd = createLoopbackListener(&port);
    ASSERT_GE(lfd, 0);

    connection *conn = connCreate(connectionTypeTls());
    ASSERT_NE(conn, (connection *)NULL);
    ASSERT_EQ(connConnect(conn, "127.0.0.1", port, NULL, 0, onTestConnect), C_OK);

    int peer_fd = accept(lfd, NULL, NULL);
    close(lfd);
    ASSERT_GE(peer_fd, 0);
    ASSERT_EQ(setNonBlocking(peer_fd), 0);

    SSL *peer = SSL_new(server_ctx);
    ASSERT_NE(peer, (SSL *)NULL);
    SSL_set_fd(peer, peer_fd);
    SSL_set_accept_state(peer);

    /* First SSL_connect() sends ClientHello and waits for ServerHello (WANT_READ -> AE_READABLE). */
    conn->type->ae_handler(server.el, conn->fd, conn, AE_WRITABLE);
    EXPECT_EQ(conn->state, CONN_STATE_CONNECTING);
    EXPECT_EQ(aeGetFileEvents(server.el, conn->fd), AE_READABLE);

    int peer_done = 0;
    for (int i = 0; i < 400 && (conn->state != CONN_STATE_CONNECTED || !peer_done); i++) {
        if (!peer_done) {
            int r = SSL_accept(peer);
            if (r == 1) peer_done = 1;
        }
        if (conn->state == CONN_STATE_CONNECTING) {
            int mask = aeGetFileEvents(server.el, conn->fd);
            ASSERT_NE(mask, AE_NONE);
            conn->type->ae_handler(server.el, conn->fd, conn, mask);
        }
        if (conn->state != CONN_STATE_CONNECTED || !peer_done) {
            usleep(1000);
        }
    }

    ASSERT_EQ(conn->state, CONN_STATE_CONNECTED);
    ASSERT_EQ(peer_done, 1);
    EXPECT_EQ(g_connect_calls, 1);

    ASSERT_EQ(connSetReadHandler(conn, NULL), C_OK);
    ASSERT_EQ(connSetWriteHandler(conn, onTestWrite), C_OK);
    EXPECT_EQ(aeGetFileEvents(server.el, conn->fd), AE_WRITABLE);

    g_write_calls = 0;
    conn->type->ae_handler(server.el, conn->fd, conn, AE_READABLE);
    EXPECT_EQ(g_write_calls, 0);

    connClose(conn);
    SSL_free(peer);
    close(peer_fd);
}

/* Verify SSL_accept() returning SSL_ERROR_WANT_WRITE arms AE_WRITABLE via registerSSLEvent(),
 * completes once writable, and does not leak TLS_CONN_FLAG_READ_WANT_WRITE into CONNECTED. */
TEST_F(TlsWantFlagsTest, HandshakeAcceptWantWriteArmsWritableEvent) {
    EVP_PKEY *big_key = NULL;
    X509 *big_cert = NULL;
    ASSERT_EQ(generateTestCertAndKey(&big_key, &big_cert, 48 * 1024), 1);
    SSL_CTX *big_srv_ctx = createTestSSLContext(1, 0, big_key, big_cert);
    ASSERT_NE(big_srv_ctx, (SSL_CTX *)NULL);
    valkey_tls_ctx = big_srv_ctx;

    int sv[2];
    ASSERT_EQ(socketpair(AF_UNIX, SOCK_STREAM, 0, sv), 0);
    ASSERT_EQ(setNonBlocking(sv[0]), 0);
    ASSERT_EQ(setNonBlocking(sv[1]), 0);
    setSmallSocketBuffers(sv[0], sv[1]);

    int no_auth = TLS_CLIENT_AUTH_NO;
    connection *conn = connCreateAccepted(connectionTypeTls(), sv[0], &no_auth);
    ASSERT_NE(conn, (connection *)NULL);

    SSL *peer = SSL_new(client_ctx);
    ASSERT_NE(peer, (SSL *)NULL);
    SSL_set_fd(peer, sv[1]);
    SSL_set_connect_state(peer);

    /* Peer sends ClientHello first so SSL_accept() immediately tries to write the 48KB cert flight. */
    int r = SSL_connect(peer);
    ASSERT_LE(r, 0);
    ASSERT_EQ(SSL_get_error(peer, r), SSL_ERROR_WANT_READ);

    ASSERT_EQ(connAccept(conn, onTestAccept), C_OK);
    EXPECT_EQ(conn->state, CONN_STATE_ACCEPTING);
    EXPECT_EQ(aeGetFileEvents(server.el, conn->fd), AE_WRITABLE);

    int peer_done = 0;
    for (int i = 0; i < 400 && (conn->state != CONN_STATE_CONNECTED || !peer_done); i++) {
        if (!peer_done) {
            r = SSL_connect(peer);
            if (r == 1) peer_done = 1;
        }
        if (conn->state == CONN_STATE_ACCEPTING) {
            int mask = aeGetFileEvents(server.el, conn->fd);
            ASSERT_NE(mask, AE_NONE);
            conn->type->ae_handler(server.el, conn->fd, conn, mask);
        }
    }

    ASSERT_EQ(conn->state, CONN_STATE_CONNECTED);
    ASSERT_EQ(peer_done, 1);

    /* With only read_handler installed, AE_WRITABLE must NOT remain armed from the handshake. */
    ASSERT_EQ(connSetWriteHandler(conn, NULL), C_OK);
    ASSERT_EQ(connSetReadHandler(conn, onTestRead), C_OK);
    EXPECT_EQ(aeGetFileEvents(server.el, conn->fd), AE_READABLE);

    connClose(conn);
    SSL_free(peer);
    close(sv[1]);
    valkey_tls_ctx = server_ctx;
    SSL_CTX_free(big_srv_ctx);
    X509_free(big_cert);
    EVP_PKEY_free(big_key);
}

/* Regression: SSL_read() returning SSL_ERROR_WANT_READ must NOT set TLS_CONN_FLAG_WRITE_WANT_READ
 * or cause AE_READABLE to invoke write_handler. */
TEST_F(TlsWantFlagsTest, ReadWantReadDoesNotTriggerWriteHandler) {
    connection *conn = NULL;
    SSL *peer = NULL;
    int peer_fd = -1;
    establishAcceptedPair(&conn, &peer, &peer_fd, 0);

    ASSERT_EQ(connSetReadHandler(conn, onTestRead), C_OK);
    ASSERT_EQ(connSetWriteHandler(conn, onTestWrite), C_OK);

    /* No peer data available: SSL_read() returns SSL_ERROR_WANT_READ -> -1 with EAGAIN. */
    char buf[64];
    errno = 0;
    EXPECT_EQ(connRead(conn, buf, sizeof(buf)), -1);
    EXPECT_EQ(errno, EAGAIN);

    /* An AE_READABLE-only event must invoke only read_handler, never write_handler. */
    g_read_calls = 0;
    g_write_calls = 0;
    conn->type->ae_handler(server.el, conn->fd, conn, AE_READABLE);
    EXPECT_EQ(g_read_calls, 1);
    EXPECT_EQ(g_write_calls, 0);

    /* Removing read_handler while write_handler stays set must disarm AE_READABLE. */
    ASSERT_EQ(connSetReadHandler(conn, NULL), C_OK);
    EXPECT_EQ(aeGetFileEvents(server.el, conn->fd), AE_WRITABLE);

    connClose(conn);
    SSL_free(peer);
    close(peer_fd);
}

/* Regression: SSL_write() returning SSL_ERROR_WANT_WRITE must NOT set TLS_CONN_FLAG_READ_WANT_WRITE
 * or cause AE_WRITABLE to invoke read_handler. */
TEST_F(TlsWantFlagsTest, WriteWantWriteDoesNotTriggerReadHandler) {
    connection *conn = NULL;
    SSL *peer = NULL;
    int peer_fd = -1;
    establishAcceptedPair(&conn, &peer, &peer_fd, 1);

    ASSERT_EQ(connSetReadHandler(conn, onTestRead), C_OK);
    ASSERT_EQ(connSetWriteHandler(conn, onTestWrite), C_OK);

    /* Fill the socket send buffer until SSL_write() hits SSL_ERROR_WANT_WRITE -> -1 with EAGAIN. */
    char chunk[16384];
    memset(chunk, 'x', sizeof(chunk));
    int hit_eagain = 0;
    for (int i = 0; i < 256; i++) {
        errno = 0;
        int n = connWrite(conn, chunk, sizeof(chunk));
        if (n == -1 && errno == EAGAIN) {
            hit_eagain = 1;
            break;
        }
        ASSERT_GT(n, 0);
    }
    ASSERT_EQ(hit_eagain, 1);

    /* An AE_WRITABLE-only event must invoke only write_handler, never read_handler. */
    g_read_calls = 0;
    g_write_calls = 0;
    conn->type->ae_handler(server.el, conn->fd, conn, AE_WRITABLE);
    EXPECT_EQ(g_write_calls, 1);
    EXPECT_EQ(g_read_calls, 0);

    /* Removing write_handler while read_handler stays set must disarm AE_WRITABLE. */
    ASSERT_EQ(connSetWriteHandler(conn, NULL), C_OK);
    EXPECT_EQ(aeGetFileEvents(server.el, conn->fd), AE_READABLE);

    connClose(conn);
    SSL_free(peer);
    close(peer_fd);
}

/* Regression: debug_force_tls_write_error simulates SSL_ERROR_WANT_WRITE on write and must NOT
 * set TLS_CONN_FLAG_READ_WANT_WRITE. */
TEST_F(TlsWantFlagsTest, DebugForceTlsWriteErrorDoesNotSetReadWantWrite) {
    connection *conn = NULL;
    SSL *peer = NULL;
    int peer_fd = -1;
    establishAcceptedPair(&conn, &peer, &peer_fd, 0);

    ASSERT_EQ(connSetReadHandler(conn, onTestRead), C_OK);
    ASSERT_EQ(connSetWriteHandler(conn, NULL), C_OK);

    server.debug_force_tls_write_error = 1;
    errno = 0;
    EXPECT_EQ(connWrite(conn, "hello", 5), -1);
    EXPECT_EQ(errno, EAGAIN);
    server.debug_force_tls_write_error = 0;

    /* AE_WRITABLE must NOT be armed for read_handler, and AE_WRITABLE must not call read_handler. */
    EXPECT_EQ(aeGetFileEvents(server.el, conn->fd), AE_READABLE);
    g_read_calls = 0;
    conn->type->ae_handler(server.el, conn->fd, conn, AE_WRITABLE);
    EXPECT_EQ(g_read_calls, 0);

    /* Subsequent real write with >= last_failed_write_data_len succeeds cleanly. */
    EXPECT_EQ(connWrite(conn, "hello", 5), 5);
    char peer_buf[16];
    EXPECT_EQ(SSL_read(peer, peer_buf, sizeof(peer_buf)), 5);
    EXPECT_EQ(memcmp(peer_buf, "hello", 5), 0);

    connClose(conn);
    SSL_free(peer);
    close(peer_fd);
}

/* Verify genuine cross-direction SSL_read() -> SSL_ERROR_WANT_WRITE during TLS 1.2 renegotiation:
 * - arms AE_WRITABLE even with write_handler == NULL and fires read_handler on AE_WRITABLE;
 * - is NOT clobbered by an orthogonal SSL_write() returning SSL_ERROR_WANT_WRITE;
 * - is cleared and disarms AE_WRITABLE once SSL_read() succeeds (ret > 0). */
TEST_F(TlsWantFlagsTest, ReadWantWriteArmsWritableAndClearsOnSuccess) {
    EVP_PKEY *big_key = NULL;
    X509 *big_cert = NULL;
    ASSERT_EQ(generateTestCertAndKey(&big_key, &big_cert, 48 * 1024), 1);

    SSL_CTX *tls12_srv_ctx = createTestSSLContext(1, 1, big_key, big_cert);
    SSL_CTX *tls12_cli_ctx = createTestSSLContext(0, 1, NULL, NULL);
    ASSERT_NE(tls12_srv_ctx, (SSL_CTX *)NULL);
    ASSERT_NE(tls12_cli_ctx, (SSL_CTX *)NULL);

    connection *conn = NULL;
    SSL *peer = NULL;
    int peer_fd = -1;
    establishTls12AcceptedPair(tls12_srv_ctx, tls12_cli_ctx, &conn, &peer, &peer_fd, 1);

    ASSERT_EQ(connSetReadHandler(conn, onTestRead), C_OK);
    ASSERT_EQ(connSetWriteHandler(conn, NULL), C_OK);
    EXPECT_EQ(aeGetFileEvents(server.el, conn->fd), AE_READABLE);

    /* Client peer initiates TLS 1.2 renegotiation by sending ClientHello. */
    ASSERT_EQ(SSL_renegotiate(peer), 1);
    int pr = SSL_do_handshake(peer);
    ASSERT_LE(pr, 0);
    ASSERT_EQ(SSL_get_error(peer, pr), SSL_ERROR_WANT_READ);

    /* connRead() reads ClientHello and tries to write ServerHello+48KB Cert into the small
     * socket send buffer -> genuine SSL_ERROR_WANT_WRITE from SSL_read(). */
    char rbuf[64];
    errno = 0;
    EXPECT_EQ(connRead(conn, rbuf, sizeof(rbuf)), -1);
    EXPECT_EQ(errno, EAGAIN);

    /* Genuine READ_WANT_WRITE must arm AE_WRITABLE even with write_handler == NULL. */
    EXPECT_EQ(aeGetFileEvents(server.el, conn->fd), AE_READABLE | AE_WRITABLE);

    /* An orthogonal connWrite() hitting write backpressure must NOT clear READ_WANT_WRITE.
     * (Use debug_force_tls_write_error to avoid OpenSSL's BAD_WRITE_RETRY while SSL_read holds
     * a partial handshake record in the write BIO.) */
    const char *wmsg = "hi";
    server.debug_force_tls_write_error = 1;
    errno = 0;
    EXPECT_EQ(connWrite(conn, wmsg, 2), -1);
    EXPECT_EQ(errno, EAGAIN);
    server.debug_force_tls_write_error = 0;
    EXPECT_EQ(aeGetFileEvents(server.el, conn->fd), AE_READABLE | AE_WRITABLE);

    /* AE_WRITABLE must wake read_handler. */
    g_read_calls = 0;
    conn->type->ae_handler(server.el, conn->fd, conn, AE_WRITABLE);
    EXPECT_EQ(g_read_calls, 1);

    /* Drain peer's receive buffer so conn becomes writable, finish renegotiation, and send
     * application data from peer so connRead() succeeds with ret > 0. */
    char drain[16384];
    int peer_reneg_done = 0;
    int peer_sent = 0;
    int got_data = 0;
    for (int i = 0; i < 1000 && !got_data; i++) {
        if (!peer_reneg_done) {
            int hr = SSL_do_handshake(peer);
            if (hr == 1) {
                peer_reneg_done = 1;
            } else {
                while (SSL_read(peer, drain, sizeof(drain)) > 0) {
                }
            }
        } else {
            while (SSL_read(peer, drain, sizeof(drain)) > 0) {
            }
            if (!peer_sent) {
                int wr = SSL_write(peer, "after-reneg", 11);
                if (wr == 11) peer_sent = 1;
            }
        }
        int rd = connRead(conn, rbuf, sizeof(rbuf));
        if (rd > 0) {
            EXPECT_EQ(rd, 11);
            EXPECT_EQ(memcmp(rbuf, "after-reneg", 11), 0);
            got_data = 1;
            break;
        }
    }
    ASSERT_EQ(got_data, 1);

    /* Immediately after SSL_read() succeeds (ret > 0), READ_WANT_WRITE must be cleared and
     * AE_WRITABLE must be disarmed (write_handler is still NULL). */
    EXPECT_EQ(aeGetFileEvents(server.el, conn->fd), AE_READABLE);

    connClose(conn);
    SSL_free(peer);
    close(peer_fd);
    SSL_CTX_free(tls12_srv_ctx);
    SSL_CTX_free(tls12_cli_ctx);
    X509_free(big_cert);
    EVP_PKEY_free(big_key);
}

/* Verify genuine cross-direction SSL_write() -> SSL_ERROR_WANT_READ during TLS 1.2 renegotiation:
 * - arms AE_READABLE even with read_handler == NULL and fires write_handler on AE_READABLE;
 * - is NOT clobbered by an orthogonal SSL_read() returning SSL_ERROR_WANT_READ;
 * - is cleared and disarms AE_READABLE once SSL_write() succeeds (ret > 0). */
TEST_F(TlsWantFlagsTest, WriteWantReadArmsReadableAndClearsOnSuccess) {
    SSL_CTX *tls12_srv_ctx = createTestSSLContext(1, 1, test_key, test_cert);
    SSL_CTX *tls12_cli_ctx = createTestSSLContext(0, 1, NULL, NULL);
    ASSERT_NE(tls12_srv_ctx, (SSL_CTX *)NULL);
    ASSERT_NE(tls12_cli_ctx, (SSL_CTX *)NULL);

    connection *conn = NULL;
    SSL *peer = NULL;
    int peer_fd = -1;
    establishTls12AcceptedPair(tls12_srv_ctx, tls12_cli_ctx, &conn, &peer, &peer_fd, 0);

    /* Client peer initiates TLS 1.2 renegotiation by sending ClientHello. */
    ASSERT_EQ(SSL_renegotiate(peer), 1);
    int pr = SSL_do_handshake(peer);
    ASSERT_LE(pr, 0);
    ASSERT_EQ(SSL_get_error(peer, pr), SSL_ERROR_WANT_READ);

    /* Server reads ClientHello, sends ServerHello..ServerHelloDone, then pauses waiting for
     * ClientKeyExchange (SSL_ERROR_WANT_READ). */
    char rbuf[64];
    errno = 0;
    EXPECT_EQ(connRead(conn, rbuf, sizeof(rbuf)), -1);
    EXPECT_EQ(errno, EAGAIN);

    /* Install only write_handler (read_handler == NULL). */
    ASSERT_EQ(connSetReadHandler(conn, NULL), C_OK);
    ASSERT_EQ(connSetWriteHandler(conn, onTestWrite), C_OK);
    EXPECT_EQ(aeGetFileEvents(server.el, conn->fd), AE_WRITABLE);

    /* SSL_write() sees renegotiation waiting for ClientKeyExchange -> SSL_ERROR_WANT_READ. */
    const char *msg = "payload";
    errno = 0;
    EXPECT_EQ(connWrite(conn, msg, 7), -1);
    EXPECT_EQ(errno, EAGAIN);

    /* Genuine WRITE_WANT_READ must arm AE_READABLE even with read_handler == NULL. */
    EXPECT_EQ(aeGetFileEvents(server.el, conn->fd), AE_READABLE | AE_WRITABLE);

    /* An orthogonal connRead() hitting WANT_READ must NOT clear WRITE_WANT_READ. */
    errno = 0;
    EXPECT_EQ(connRead(conn, rbuf, sizeof(rbuf)), -1);
    EXPECT_EQ(errno, EAGAIN);
    EXPECT_EQ(aeGetFileEvents(server.el, conn->fd), AE_READABLE | AE_WRITABLE);

    /* AE_READABLE must wake write_handler. */
    g_write_calls = 0;
    conn->type->ae_handler(server.el, conn->fd, conn, AE_READABLE);
    EXPECT_EQ(g_write_calls, 1);

    /* Drive peer handshake and retry connWrite() with the same payload until it succeeds. */
    int peer_reneg_done = 0;
    int wrote = 0;
    char peer_buf[64];
    int peer_got = 0;
    for (int i = 0; i < 400 && (!wrote || peer_got < 7); i++) {
        if (!peer_reneg_done) {
            if (SSL_do_handshake(peer) == 1) peer_reneg_done = 1;
        }
        if (peer_reneg_done) {
            int rd = SSL_read(peer, peer_buf + peer_got, (int)(sizeof(peer_buf) - peer_got));
            if (rd > 0) peer_got += rd;
        }
        if (!wrote) {
            int wr = connWrite(conn, msg, 7);
            if (wr > 0) {
                EXPECT_EQ(wr, 7);
                wrote = 1;
                /* Immediately after SSL_write() succeeds (ret > 0), WRITE_WANT_READ must be
                 * cleared and AE_READABLE must be disarmed (read_handler is still NULL). */
                EXPECT_EQ(aeGetFileEvents(server.el, conn->fd), AE_WRITABLE);
            }
        }
    }
    ASSERT_EQ(wrote, 1);
    ASSERT_EQ(peer_got, 7);
    EXPECT_EQ(memcmp(peer_buf, "payload", 7), 0);

    connClose(conn);
    SSL_free(peer);
    close(peer_fd);
    SSL_CTX_free(tls12_srv_ctx);
    SSL_CTX_free(tls12_cli_ctx);
}

/* Regression: blocking connSyncRead() timing out (SSL_ERROR_WANT_READ) must NOT pollute
 * TLS_CONN_FLAG_WRITE_WANT_READ for subsequent async event handling. */
TEST_F(TlsWantFlagsTest, SyncReadTimeoutDoesNotPolluteWriteWantRead) {
    connection *conn = NULL;
    SSL *peer = NULL;
    int peer_fd = -1;
    establishAcceptedPair(&conn, &peer, &peer_fd, 0);

    char buf[64];
    EXPECT_EQ(connSyncRead(conn, buf, sizeof(buf), 10), -1);

    ASSERT_EQ(connSetReadHandler(conn, NULL), C_OK);
    ASSERT_EQ(connSetWriteHandler(conn, onTestWrite), C_OK);
    EXPECT_EQ(aeGetFileEvents(server.el, conn->fd), AE_WRITABLE);

    g_write_calls = 0;
    conn->type->ae_handler(server.el, conn->fd, conn, AE_READABLE);
    EXPECT_EQ(g_write_calls, 0);

    connClose(conn);
    SSL_free(peer);
    close(peer_fd);
}

/* Regression: CONN_FLAG_WRITE_BARRIER and postponed state updates (used by IO threads)
 * must not trigger cross-direction handlers on same-direction WANT_READ / WANT_WRITE. */
TEST_F(TlsWantFlagsTest, WriteBarrierAndPostponedStateUpdate) {
    connection *conn = NULL;
    SSL *peer = NULL;
    int peer_fd = -1;
    establishAcceptedPair(&conn, &peer, &peer_fd, 1);

    ASSERT_EQ(connSetReadHandler(conn, onTestRead), C_OK);
    ASSERT_EQ(connSetWriteHandlerWithBarrier(conn, onTestWrite, 1), C_OK);

    /* Simulate IO-thread postponed read hitting WANT_READ, then main-thread connUpdateState(). */
    connSetPostponeUpdateState(conn, 1);
    char buf[64];
    errno = 0;
    EXPECT_EQ(connRead(conn, buf, sizeof(buf)), -1);
    EXPECT_EQ(errno, EAGAIN);
    connSetPostponeUpdateState(conn, 0);
    connUpdateState(conn);

    /* With WRITE_BARRIER set, AE_READABLE must still invoke only read_handler, not write_handler. */
    g_read_calls = 0;
    g_write_calls = 0;
    conn->type->ae_handler(server.el, conn->fd, conn, AE_READABLE);
    EXPECT_EQ(g_read_calls, 1);
    EXPECT_EQ(g_write_calls, 0);

    /* Simulate IO-thread postponed write hitting WANT_WRITE, then main-thread connUpdateState(). */
    connSetPostponeUpdateState(conn, 1);
    char chunk[16384];
    memset(chunk, 'z', sizeof(chunk));
    int hit_eagain = 0;
    for (int i = 0; i < 256; i++) {
        errno = 0;
        int n = connWrite(conn, chunk, sizeof(chunk));
        if (n == -1 && errno == EAGAIN) {
            hit_eagain = 1;
            break;
        }
        ASSERT_GT(n, 0);
    }
    ASSERT_EQ(hit_eagain, 1);
    connSetPostponeUpdateState(conn, 0);
    connUpdateState(conn);

    /* With WRITE_BARRIER set, AE_WRITABLE must invoke only write_handler, not read_handler. */
    g_read_calls = 0;
    g_write_calls = 0;
    conn->type->ae_handler(server.el, conn->fd, conn, AE_WRITABLE);
    EXPECT_EQ(g_write_calls, 1);
    EXPECT_EQ(g_read_calls, 0);

    connClose(conn);
    SSL_free(peer);
    close(peer_fd);
}

/* Regression: tlsProcessPendingData() dispatches tlsHandleEvent(conn, AE_READABLE).
 * A prior SSL_read() returning WANT_READ must not cause pending-data processing to fire write_handler. */
TEST_F(TlsWantFlagsTest, PendingDataDoesNotTriggerWriteHandler) {
    connection *conn = NULL;
    SSL *peer = NULL;
    int peer_fd = -1;
    establishAcceptedPair(&conn, &peer, &peer_fd, 0);

    ASSERT_EQ(connSetReadHandler(conn, onTestRead), C_OK);
    ASSERT_EQ(connSetWriteHandler(conn, onTestWrite), C_OK);

    /* Trigger SSL_ERROR_WANT_READ first. */
    char buf[16];
    errno = 0;
    EXPECT_EQ(connRead(conn, buf, sizeof(buf)), -1);
    EXPECT_EQ(errno, EAGAIN);

    /* Peer writes 32 bytes; read only 8 bytes so 24 bytes remain buffered in SSL_pending(). */
    const char *msg = "0123456789abcdef0123456789abcdef";
    ASSERT_EQ(SSL_write(peer, msg, 32), 32);
    ASSERT_EQ(connRead(conn, buf, 8), 8);
    connUpdateState(conn);
    ASSERT_GT(connTypeHasPendingData(), 0);

    g_read_calls = 0;
    g_write_calls = 0;
    EXPECT_EQ(connTypeProcessPendingData(), 1);
    EXPECT_EQ(g_read_calls, 1);
    EXPECT_EQ(g_write_calls, 0);

    connClose(conn);
    SSL_free(peer);
    close(peer_fd);
}

#endif /* defined(USE_OPENSSL) && USE_OPENSSL == 1 */
