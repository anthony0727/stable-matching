"""Small exact computations and regression tests. No construction module needed."""

from dataclasses import replace
import unittest
from unittest.mock import patch

import z3

from exact import (F, G, Market, Search, Unknown, blockers, da, edges, extensions,
                   ideal_count, lost, maximize, normalize, verify, violations)


def rows(text):
    return tuple(tuple(map(int, row)) for row in text.split())


# Two fixed markets. Each string within P or R lists names best to worst;
# each two-digit string within D is a (row,column) pair.
SEVEN = Market(
    rows('1230456 3012456 0162345 1023456 4501326 5614032 6451032'),
    rows('0324156 1230546 2031456 3102456 6541032 4651032 5261034'),
    frozenset(rows('01 02 13 20 21 30 31 40 45 51 56 64')), (2, 6))
FORK = Market(
    rows('23104567 04213567 01324567 10243567 32074156 56012347 67501234 75601234'),
    rows('04321567 12304567 23401567 30421567 41302567 76501234 57601234 64701235'),
    frozenset(rows('02 03 10 14 20 21 30 31 32 40 42 43 56 67 75')),
    (4, 7), (1, 0), (1, 4))


class Posets(unittest.TestCase):
    def test_counts_and_successors(self):
        # Independent subset definition, only for the tiny posets in this test.
        level = [()]
        for size in range(6):
            following = []
            for p in level:
                ideals = [x for x in range(1 << size) if all(
                    not x & (1 << i) or x & pred == pred for i, pred in enumerate(p))]
                self.assertEqual(ideal_count(p), len(ideals))
                expected = [p + (x,) for x in ideals if not p or x >= p[-1]]
                self.assertEqual(list(extensions(p)), expected)
                following.extend(expected)
            level = following
        self.assertEqual(ideal_count((0, 0, 3)), 5)
        with self.assertRaises(ValueError):
            ideal_count((0, 1, 2))  # missing transitive predecessor


class DeferredAcceptance(unittest.TestCase):
    def test_two_extremes_and_singles(self):
        P, R = rows('01 10'), rows('10 01')
        self.assertEqual(da(P, R, edges(2)), (0, 1))
        self.assertEqual(da(P, R, edges(2), True), (1, 0))
        self.assertEqual(da(P, R, {(0, 0), (1, 0)}), (-1, 0))
        self.assertEqual(blockers(P, R, (-1, 0)), {(0, 1), (1, 1)})

    def test_forced_couple_needs_receiver_worst(self):
        # The receiver at 2 gets 2 or 1 in the residual market. Only the
        # first completion is lost; considering the other extreme would miss it.
        P, R = rows('120 021 201'), rows('210 012 102')
        X = lost(P, R, F, G[1])
        self.assertEqual(X, (1, 0, 2))
        self.assertFalse(blockers(P, R, X))
        self.assertEqual(blockers(rows('210 021 201'), R, X), {G})
        self.assertIsNone(lost(P, rows('210 012 120'), F, G[1]))
        # Reverse the names of the two columns and the direction of loss.
        self.assertEqual(lost(rows('210 012 102'), rows('210 102 012'), G, F[1]), (2, 0, 1))
        # A mutually first pair prevents any completion with the pin.
        self.assertIsNone(lost(rows('120 102 201'), rows('210 102 012'), F, G[1]))


class Optimization(unittest.TestCase):
    def test_unrestricted(self):
        r = maximize(5, 6, seconds=5)
        self.assertEqual((r.status, r.lower, r.upper), ('exact', 0, 0))
        self.assertGreater(r.checks, 0)
        self.assertIsNone(r.witness)
        self.assertEqual(maximize(2, 3).upper, 0)
        with self.assertRaises(ValueError):
            maximize(3, 10)

    def test_fixed_seven(self):
        r = maximize(7, 12, fixed=SEVEN)
        self.assertEqual((r.status, r.lower, r.upper), ('exact', 2, 2))
        c = r.witness
        self.assertEqual(c.marks, rows('2301564 2310564'))
        self.assertEqual(verify(c, n=7, m=12), (2,))
        with self.assertRaises(ValueError):
            verify(c, m=11)
        with self.assertRaises(ValueError):
            verify(replace(c, marks=c.marks[::-1]))

    def test_five_ideals_and_direction_of_separation(self):
        r = maximize(8, 15, fixed=FORK)
        self.assertEqual((r.status, r.lower, r.upper), ('exact', 5, 5))
        self.assertEqual(r.witness.pred, (0, 0, 3))
        s = Search(8, 15, fixed=FORK)
        self.assertIsNone(s.feasible((0, 1, 1)))  # dual orientation
        self.assertIsNone(s.feasible((0, 0, 0)))
        # Earlier assumptions must not persist. A chain can be certified
        # even though the three-event poset of the fiber is not a chain.
        for p in [(0, 1, 3), (0, 0), ()]:
            self.assertIsNotNone(s.feasible(p))

    def test_lazy_cuts_are_conditional(self):
        c = maximize(7, 12, fixed=SEVEN).witness
        # Modify a few comparisons without changing D or base stability.
        # The first two markets fail uniqueness. The third has an imperfect
        # opening and also loses a stable matching on reversing f,g.
        other_m = replace(SEVEN, R=SEVEN.R[:6] + rows('5246103'))
        alt = replace(SEVEN, R=rows('0324156 1230546 2043156') + SEVEN.R[3:])
        loss = replace(SEVEN, P=rows('1230456 2301456 3016245 0123456') + SEVEN.P[4:],
                       R=SEVEN.R[:3] + rows('3104256') + SEVEN.R[4:])
        bad = []
        for a in [other_m, alt, loss]:
            bad.extend(violations(replace(c, market=a)))
            s = Search(7, 12, fixed=a)
            self.assertIsNone(s.feasible(()))
            self.assertGreater(s.cuts, 0)
        self.assertEqual({b.kind for b in bad}, {'M', 'N', 'Q', 'opening', 'full'})
        self.assertTrue(any(b.kind == 'opening' and b.Y is not None for b in bad))
        self.assertTrue(any(-1 in b.X for b in bad))
        # A change of the tail order changes both D and e in normal form.
        other = replace(SEVEN, P=rows('1230465') + SEVEN.P[1:])
        a = normalize(other, 7, 12)
        self.assertNotEqual(a.D, SEVEN.D)
        self.assertNotEqual(a.e, SEVEN.e)
        for market in [SEVEN, other]:
            s = Search(7, 12, fixed=market)
            s.smt.add(*[s.cut(b) for b in bad])
            self.assertIsNotNone(s.feasible((0,)))

    def test_incomplete_is_not_unsat(self):
        r = maximize(7, 12, fixed=SEVEN, max_checks=1)
        self.assertEqual((r.status, r.lower, r.upper), ('unknown', 1, 4))
        self.assertEqual(verify(r.witness), ())
        s = Search(7, 12, fixed=SEVEN, seconds=0)
        with self.assertRaises(Unknown):
            s.feasible(())
        s = Search(7, 12, fixed=SEVEN)
        with patch.object(s.smt, 'check', return_value=z3.unknown), \
                patch.object(s.smt, 'reason_unknown', return_value='timeout'):
            with self.assertRaisesRegex(Unknown, 'timeout'):
                s.feasible(())


if __name__ == '__main__':
    unittest.main()
