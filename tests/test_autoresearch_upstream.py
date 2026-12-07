import multiprocessing
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
from threading import Thread
import time
import unittest

from epoch.infrastructure.upstream import upstream_transport

class _DaemonHTTPServer(ThreadingHTTPServer):
    daemon_threads = True

class _DelayedErrorBodyHandler(BaseHTTPRequestHandler):
    def do_POST(self):
        self.send_response(418)
        self.send_header("Content-Length", "6")
        self.end_headers()
        self.wfile.flush()
        time.sleep(3)
        try:
            self.wfile.write(b"secret")
        except (BrokenPipeError, ConnectionResetError):
            pass

    def log_message(self, format, *args):
        return

class _TrickledSuccessHandler(BaseHTTPRequestHandler):
    def do_POST(self):
        self.send_response(200)
        self.send_header("Content-Length", "6")
        self.end_headers()
        for value in b"abcdef":
            try:
                self.wfile.write(bytes((value,)))
                self.wfile.flush()
            except (BrokenPipeError, ConnectionResetError):
                break
            time.sleep(0.3)

    def log_message(self, format, *args):
        return

class _SofaHeaderHandler(BaseHTTPRequestHandler):
    observed = None

    def do_POST(self):
        type(self).observed = {
            "trace": self.headers.get("SOFA-TraceId"),
            "rpc": self.headers.get("SOFA-RpcId"),
            "authorization": self.headers.get("Authorization"),
        }
        self.send_response(200)
        self.send_header("Content-Length", "2")
        self.end_headers()
        self.wfile.write(b"{}")

    def log_message(self, format, *args):
        return

class UpstreamTransportTest(unittest.TestCase):
    def _serve(self, handler):
        server = _DaemonHTTPServer(("127.0.0.1", 0), handler)
        thread = Thread(target=server.serve_forever, daemon=True)
        thread.start()
        self.addCleanup(thread.join, 2)
        self.addCleanup(server.server_close)
        self.addCleanup(server.shutdown)
        host, port = server.server_address
        return f"http://{host}:{port}/v1/chat/completions"

    def test_http_error_body_is_not_read(self):
        endpoint = self._serve(_DelayedErrorBodyHandler)
        transport = upstream_transport(endpoint, timeout=1.0)
        started = time.monotonic()

        response = transport(
            {"model": "x", "messages": [{"role": "user", "content": "probe"}]},
            "fixture-credential",
        )

        self.assertEqual(418, response.status)
        self.assertEqual(b"", response.body)
        self.assertLess(time.monotonic() - started, 2.0)

    def test_parent_deadline_terminates_a_trickled_success(self):
        endpoint = self._serve(_TrickledSuccessHandler)
        transport = upstream_transport(endpoint, timeout=0.5)
        children_before = {child.pid for child in multiprocessing.active_children()}
        started = time.monotonic()

        response = transport(
            {"model": "x", "messages": [{"role": "user", "content": "probe"}]},
            "fixture-credential",
        )

        self.assertEqual(503, response.status)
        self.assertEqual(b"", response.body)
        self.assertLess(time.monotonic() - started, 2.0)
        children_after = {child.pid for child in multiprocessing.active_children()}
        self.assertEqual(children_before, children_after)

    def test_antchat_sofa_headers_are_generated_per_request(self):
        _SofaHeaderHandler.observed = None
        endpoint = self._serve(_SofaHeaderHandler)
        response = upstream_transport(endpoint, timeout=1.0)(
            {"model": "DeepSeek-V4-Flash", "messages": []},
            "fixture-credential",
        )

        self.assertEqual(200, response.status)
        self.assertEqual(b"{}", response.body)
        observed = _SofaHeaderHandler.observed
        self.assertIsNotNone(observed)
        self.assertRegex(observed["trace"], r"^[0-9a-f]{32}$")
        self.assertEqual("0", observed["rpc"])
        self.assertEqual("Bearer fixture-credential", observed["authorization"])

if __name__ == "__main__":
    unittest.main()





