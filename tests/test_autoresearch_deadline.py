import unittest

from epoch.infrastructure.deadline import CellDeadline

class FakeClock:
    def __init__(self, value=100.0):
        self.value = value

    def __call__(self):
        return self.value

    def advance(self, seconds):
        self.value += seconds

class AutoResearchDeadlineTest(unittest.TestCase):
    def test_deadline_reserves_search_drain_and_finalization_stages(self):
        clock = FakeClock()
        deadline = CellDeadline(
            5_860_000,
            60_000,
            proxy_drain_reserve_ms=600_000,
            clock=clock,
        )

        self.assertEqual(5_200.0, deadline.search_timeout())
        clock.advance(5_200.0)
        self.assertEqual(600.0, deadline.proxy_drain_timeout())
        clock.advance(600.0)
        self.assertEqual(60.0, deadline.finalization_timeout())

    def test_invalid_drain_reserve_is_rejected(self):
        with self.assertRaisesRegex(ValueError, "drain reserve"):
            CellDeadline(
                1_000,
                100,
                proxy_drain_reserve_ms=900,
            )
        with self.assertRaisesRegex(ValueError, "drain reserve"):
            CellDeadline(
                1_000,
                100,
                proxy_drain_reserve_ms=1_000,
            )
        with self.assertRaisesRegex(ValueError, "drain reserve"):
            CellDeadline(
                1_000,
                100,
                proxy_drain_reserve_ms=-1,
            )

    def test_deadline_reserves_finalization_without_extending_wall(self):
        clock = FakeClock()
        deadline = CellDeadline(1_020_000, 60_000, clock=clock)

        self.assertEqual(960.0, deadline.search_timeout())
        clock.advance(950.0)
        self.assertEqual(10.0, deadline.search_timeout())
        self.assertEqual(70.0, deadline.finalization_timeout())
        clock.advance(71.0)
        with self.assertRaisesRegex(TimeoutError, "cell deadline"):
            deadline.finalization_timeout()

    def test_invalid_reserve_is_rejected(self):
        with self.assertRaisesRegex(ValueError, "reserve"):
            CellDeadline(1_000, 1_000)

    def test_replay_timeout_divides_remaining_wall_across_instances(self):
        clock = FakeClock()
        deadline = CellDeadline(20_000, 10_000, clock=clock)

        clock.advance(10.0)
        self.assertEqual(2.0, deadline.replay_timeout(5, per_instance_cap=5.0))
        clock.advance(5.0)
        self.assertEqual(1.0, deadline.replay_timeout(5, per_instance_cap=5.0))
        with self.assertRaisesRegex(ValueError, "instance"):
            deadline.replay_timeout(0)

if __name__ == "__main__":
    unittest.main()





