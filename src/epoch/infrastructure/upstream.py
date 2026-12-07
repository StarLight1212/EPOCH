"""Deadline-bounded parent HTTP transport with body-free errors."""

from __future__ import annotations

from dataclasses import dataclass
import json
import multiprocessing
from multiprocessing.connection import Connection
import uuid
from urllib.error import HTTPError
from urllib.parse import urlsplit
from urllib.request import ProxyHandler, Request, build_opener, urlopen

@dataclass(frozen=True)
class ProxyTransportResponse:
    status: int
    body: bytes


def _open(request: Request, *, timeout: float):
    """Keep local test/supervisor traffic out of environment HTTP proxies."""
    host = (urlsplit(request.full_url).hostname or "").lower()
    if host in {"127.0.0.1", "localhost", "::1"}:
        return build_opener(ProxyHandler({})).open(request, timeout=timeout)
    return urlopen(request, timeout=timeout)

def _upstream_worker(
    endpoint: str,
    payload: dict,
    key: str,
    timeout: float,
    sender: Connection,
) -> None:
    result = (503, b"")
    try:
        request = Request(
            endpoint,
            data=json.dumps(payload, ensure_ascii=False).encode("utf-8"),
            headers={
                "Authorization": f"Bearer {key}",
                "Content-Type": "application/json",
                "SOFA-TraceId": uuid.uuid4().hex,
                "SOFA-RpcId": "0",
            },
            method="POST",
        )
        try:
            with _open(request, timeout=timeout) as response:
                result = (response.status, response.read())
        except HTTPError as error:
            result = (error.code, b"")
            error.close()
        except OSError:
            result = (503, b"")
        sender.send(result)
    except (OSError, TypeError, ValueError):
        try:
            sender.send((503, b""))
        except OSError:
            pass
    finally:
        sender.close()

def upstream_transport(endpoint: str, *, timeout: float = 120):
    if (
        not isinstance(timeout, (int, float))
        or isinstance(timeout, bool)
        or timeout <= 0
    ):
        raise ValueError("upstream timeout must be positive")
    context = multiprocessing.get_context("spawn")

    def send(payload: dict, key: str) -> ProxyTransportResponse:
        receiver, sender = context.Pipe(duplex=False)
        process = context.Process(
            target=_upstream_worker,
            args=(endpoint, payload, key, float(timeout), sender),
        )
        try:
            process.start()
            sender.close()
            if not receiver.poll(float(timeout)):
                return ProxyTransportResponse(503, b"")
            try:
                status, body = receiver.recv()
            except (EOFError, OSError, TypeError, ValueError):
                return ProxyTransportResponse(503, b"")
            if (
                not isinstance(status, int)
                or isinstance(status, bool)
                or not isinstance(body, bytes)
            ):
                return ProxyTransportResponse(503, b"")
            return ProxyTransportResponse(status, body)
        except (OSError, RuntimeError):
            return ProxyTransportResponse(503, b"")
        finally:
            receiver.close()
            sender.close()
            if process.is_alive():
                process.terminate()
            process.join(timeout=1)

    return send
