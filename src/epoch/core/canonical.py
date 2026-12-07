"""Stable serialization used for content-addressed research evidence."""

from __future__ import annotations

from dataclasses import fields, is_dataclass
from hashlib import sha256
import json
from collections.abc import Mapping
from typing import Any

def _plain(value: Any) -> Any:
    if is_dataclass(value):
        return {field.name: _plain(getattr(value, field.name)) for field in fields(value)}
    if isinstance(value, Mapping):
        return {str(key): _plain(item) for key, item in value.items()}
    if isinstance(value, (list, tuple)):
        return [_plain(item) for item in value]
    if isinstance(value, (str, int, float, bool)) or value is None:
        return value
    raise TypeError(f"unsupported canonical value: {type(value).__name__}")

def canonical_json(value: Any) -> str:
    return json.dumps(
        _plain(value),
        sort_keys=True,
        separators=(",", ":"),
        ensure_ascii=False,
        allow_nan=False,
    )

def content_id(value: Any) -> str:
    return sha256(canonical_json(value).encode("utf-8")).hexdigest()
