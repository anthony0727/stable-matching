"""Compare the interactive examples with the Python constructions. Requires Node.js."""

import json
import subprocess
from importlib import import_module
from pathlib import Path

import alternatives
import frontier
import one_edge

second = import_module("preprints.The-second-opening-December-22-2026.check")
budget = import_module("preprints.One-hidden-comparison-December-22-2026.budget")


def assignment(pairs, n=100):
    partners = dict(pairs)
    return [partners.get(i, -1) for i in range(n)]


def samples(lo, hi, *turns):
    """All small budgets; endpoints, interior and both sides of large breakpoints."""
    if hi - lo < 150:
        return range(lo, hi + 1)
    points = (lo, hi, (lo + hi) // 2, *turns)
    return sorted({p + k for p in points for k in (-1, 0, 1) if lo <= p + k <= hi})


def cascades():
    for n in (*range(2, 13), 100):
        for lost in (0, 1):
            peak = 2*n - lost
            turn = n*n - one_edge.bound(n, peak, lost)
            for h in samples(n + 2 - lost, n*n - lost, peak, turn):
                args = n, h, lost
                yield 'ceiling', args, one_edge.bound(*args)
                if n < 3:
                    continue
                market = one_edge.witness(*args)
                result = dict(P=market.P, R=market.R)
                for stage, pairs in zip(('before', 'after'), market.run()):
                    result[stage] = dict(assignment=assignment(pairs, n),
                                         blockers=sorted(market.score(pairs)))
                yield 'cascade', args, result


def squares():
    market = alternatives.two_missing(100)
    before, after = market.run()
    for mask in (0, 1, 1 << 49, 0x215809A070451, (1 << 50) - 1):
        bits = [bool(mask & (1 << i)) for i in range(50)]
        chosen = alternatives.square_assignment(100, mask)
        for stage, ref in ((False, before), (True, after)):
            left, right = dict(ref), {j: i for i, j in ref}
            improved = sum(market.P[i].index(j) < market.P[i].index(left[i]) for i, j in chosen)
            improved += sum(market.R[j].index(i) < market.R[j].index(right[j]) for i, j in chosen)
            yield 'squares', (bits, stage), dict(
                assignment=assignment(chosen), blockers=len(market.score(chosen)),
                improved=improved, reference=assignment(ref), referenceBlockers=len(market.score(ref)))


def openings():
    profiles = dict(original=second.profile(), A=second.profile(), B=second.profile('swap'))
    for twin in ('A', 'B'):
        P, R, D = profiles[twin]
        P[3][:2] = [0, 1]
    options = sorted(profiles['original'][2])
    yield 'options', (), options
    for pair in options:
        result = {}
        for name, (P, R, D) in profiles.items():
            outcome, blockers = second.run(P, R, D - {pair})
            _, stable = second.counts(P, R, blockers)
            result[name] = dict(assignment=assignment(outcome), blockers=len(blockers), count=stable)
        yield 'opening', pair, result


def bounds():
    for n in (*range(6, 13), 99, 100):
        for d in range(1, n//2 - 1):
            _, high = frontier.interval(n, 2*n, d)
            for h in samples(2*n, n*n - n*d, n*n - high):
                yield 'interval', (n, h, d), frontier.interval(n, h, d)
    for n in (*range(1, 13), 99, 100):
        for m in range(n*n + 1):
            for args in ((n, m), (n, m, False), (n, m, True)):
                value = budget.closed(*args)
                # Keep unknown (null) distinct from a sharp zero (0n).
                yield 'gap', args, None if value is None else str(value)


NODE = """
const assert = require('node:assert/strict');
const fs = require('node:fs');
const vm = require('node:vm');
const Engine = require('./docs/engine.js');
const Bounds = require('./docs/bounds.js');
const page = vm.createContext({});
vm.runInContext(fs.readFileSync('./docs/engine.js', 'utf8'), page);
for (const name of ['cascade', 'squares', 'options', 'opening']) {
    assert.equal(vm.runInContext('typeof Engine.' + name, page), 'function');
}
const cases = JSON.parse(fs.readFileSync(0, 'utf8'));
for (const [name, args, expected] of cases) {
    const api = ['ceiling', 'interval', 'gap'].includes(name) ? Bounds : Engine;
    const want = name === 'gap' && expected !== null ? BigInt(expected) : expected;
    try {
        assert.deepEqual(api[name](...args), want);
    } catch (error) {
        console.error(name, args);
        throw error;
    }
}
console.log(`PASS: ${cases.length} visual checks`);
"""


if __name__ == '__main__':
    cases = [*cascades(), *squares(), *openings(), *bounds()]
    subprocess.run(['node', '-e', NODE], cwd=Path(__file__).resolve().parent,
                   input=json.dumps(cases), text=True, check=True)
