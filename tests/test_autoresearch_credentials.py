from collections import Counter
from concurrent.futures import ThreadPoolExecutor
import threading
import time
import unittest

from epoch.infrastructure.credentials import (
    CredentialLeasePool,
    probe_credentials,
)
from epoch.infrastructure.upstream import ProxyTransportResponse
from epoch.core.canonical import canonical_json

class AutoResearchCredentialsTest(unittest.TestCase):
    def test_two_slots_allow_two_calls_but_never_two_calls_per_slot(self):
        pool = CredentialLeasePool(("k1", "k2"), (1, 2))
        lock = threading.Lock()
        active = Counter()
        peaks = Counter()
        global_peak = 0

        def upstream(payload, key):
            nonlocal global_peak
            slot = {"k1": 1, "k2": 2}[key]
            with lock:
                active[slot] += 1
                peaks[slot] = max(peaks[slot], active[slot])
                global_peak = max(global_peak, sum(active.values()))
            time.sleep(0.05)
            with lock:
                active[slot] -= 1
            return ProxyTransportResponse(200, b"{}")

        with ThreadPoolExecutor(max_workers=4) as executor:
            futures = [
                executor.submit(pool.call, 1 + index % 2, {}, upstream)
                for index in range(4)
            ]
            [future.result() for future in futures]

        self.assertEqual(2, global_peak)
        self.assertEqual({1: 1, 2: 1}, dict(peaks))

    def test_auth_failure_quarantines_slot_globally_without_persisting_key(self):
        pool = CredentialLeasePool(("secret-one", "secret-two"), (1, 2))

        response = pool.call(
            1,
            {},
            lambda payload, key: ProxyTransportResponse(401, b"private"),
        )

        self.assertEqual(ProxyTransportResponse(401, b""), response)
        self.assertEqual((2,), pool.eligible_slots)
        public = canonical_json(pool.public_state())
        self.assertNotIn("secret-one", public)
        self.assertNotIn("secret-two", public)

    def test_quarantined_slot_never_calls_upstream_again(self):
        pool = CredentialLeasePool(("k1", "k2"), (1, 2))
        pool.quarantine(1)

        response = pool.call(
            1,
            {},
            lambda payload, key: self.fail("quarantined slot called upstream"),
        )

        self.assertEqual(401, response.status)
        self.assertEqual(b"", response.body)

    def test_rotated_order_balances_slots(self):
        pool = CredentialLeasePool(("k1", "k2"), (1, 2))

        keys_one, slots_one = pool.ordered_credentials(1)
        keys_two, slots_two = pool.ordered_credentials(2)

        self.assertEqual((1, 2), slots_one)
        self.assertEqual((2, 1), slots_two)
        self.assertEqual(("k1", "k2"), keys_one)
        self.assertEqual(("k2", "k1"), keys_two)

    def test_probe_runs_all_slots_and_returns_only_public_health(self):
        status_by_key = {"secret-a": 200, "secret-b": 401, "secret-c": 503}

        health = probe_credentials(
            tuple(status_by_key),
            lambda payload, key: ProxyTransportResponse(status_by_key[key], b"private"),
            {"model": "DeepSeek-V4-Flash", "messages": []},
            clock=lambda: 10.0,
        )

        self.assertEqual((1, 2, 3), tuple(item.slot for item in health))
        self.assertEqual((200, 401, 503), tuple(item.status for item in health))
        self.assertEqual((True, False, False), tuple(item.eligible for item in health))
        public = canonical_json(health)
        for key in status_by_key:
            self.assertNotIn(key, public)

    def test_pool_rejects_duplicate_or_out_of_range_slots(self):
        with self.assertRaises(ValueError):
            CredentialLeasePool(("k1", "k2"), (1, 1))
        with self.assertRaises(ValueError):
            CredentialLeasePool(("k1", "k2"), (3,))

if __name__ == "__main__":
    unittest.main()




