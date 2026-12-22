const Engine = (() => {
  "use strict";

  const indices = n => Array.from({length: n}, (_, i) => i);

  // Invert either a ranking (partner -> rank) or a matching. Singles stay -1.
  function inverse(a) {
    const result = Array(a.length).fill(-1);
    a.forEach((j, i) => { if (j !== -1) result[j] = i; });
    return result;
  }

  // The old partner is always i. Complete each prefix in numerical order.
  function rankings(next, hidden, wins) {
    const ids = indices(next.length);
    return ids.map(i => {
      const now = next[i] === -1 ? [] : [next[i]];
      const top = wins(i) || next[i] === i
        ? [...hidden[i], ...now, i]
        : [i, ...hidden[i].slice().reverse(), ...now];
      return [...new Set([...top, ...ids])];
    });
  }

  function market(P, R) {
    return {P, R, pr: P.map(inverse), rr: R.map(inverse)};
  }

  function prefers(rank, candidate, current) {
    return current === -1 || rank[candidate] < rank[current];
  }

  // Proposer-side deferred acceptance, skipping only unavailable proposals.
  function da({P, rr}, allowed, free = indices(P.length), onProposal) {
    const cursor = Array(P.length).fill(0);
    const held = Array(P.length).fill(-1);
    while (free.length) {
      const i = free.pop();
      while (cursor[i] < P[i].length) {
        const j = P[i][cursor[i]++];
        if (!allowed(i, j)) continue;
        const current = held[j];
        const accepted = prefers(rr[j], i, current);
        if (accepted) {
          if (current !== -1) free.push(current);
          held[j] = i;
        }
        onProposal?.({p: i, r: j, evicted: accepted ? current : -1, held: inverse(held)});
        if (accepted) break;
      }
    }
    return inverse(held);
  }

  function blocks({pr, rr}, left, right, i, j) {
    return prefers(pr[i], j, left[i]) && prefers(rr[j], i, right[j]);
  }

  // Score on the full market, including every forbidden pair.
  function blockers(m, assignment) {
    const right = inverse(assignment), pairs = [];
    for (let i = 0; i < assignment.length; i++) {
      for (let j = 0; j < right.length; j++) {
        if (blocks(m, assignment, right, i, j)) pairs.push([i, j]);
      }
    }
    return pairs;
  }

  function cascade(n, h, lost, onAfterProposal = null) {
    if (!Number.isInteger(n) || n < 3 || n > 100 || (lost !== 0 && lost !== 1) ||
        !Number.isInteger(h) || h < n + 2 - lost || h > n * n - lost) {
      throw new RangeError("Invalid cascade size, budget or loss");
    }
    const ids = indices(n), t = Math.min(n, h - n + lost);
    const next = ids.map(i => i < t ? (i + 1) % t : i);
    if (lost) next[t - 1] = -1;

    // Forbid marked pairs first, in row order, reserving the singles' pair
    // before all others. The hidden ranking layer itself stays in row order.
    const marked = [], rest = [];
    for (const i of ids) for (const j of ids) {
      if (i === j || next[i] === j) continue;
      const group = (1 <= i && i < t) || j === 0 ? marked : rest;
      group.push([i, j]);
    }
    const banned = ids.map(() => new Set());
    let remaining = n * n - h;
    if (lost) {
      banned[t - 1].add(0);
      remaining--;
    }
    for (const [i, j] of marked.concat(rest)) {
      if (!remaining) break;
      if (banned[i].has(j)) continue;
      banned[i].add(j);
      remaining--;
    }
    const p = ids.map(() => []), r = ids.map(() => []);
    for (const [i, j] of marked) {
      if (!banned[i].has(j)) continue;
      p[i].push(j);
      r[j].push(i);
    }
    const P = rankings(next, p, i => i === 0);
    const R = rankings(inverse(next), r, j => j >= 1 && j < t);
    const m = market(P, R);
    function run(added, onProposal) {
      const allowed = (i, j) => !banned[i].has(j) && (added || i !== 0 || j !== 1);
      // Pop P1, ..., P(n-1), then P0 so the opening triggers the cascade last.
      const free = [0, ...ids.slice(1).reverse()];
      const assignment = da(m, allowed, free, onProposal);
      return {assignment, blockers: blockers(m, assignment)};
    }
    return {P, R, before: run(false), after: run(true, onAfterProposal)};
  }

  // Two hidden perfect matchings: shift back one square within each half,
  // then optionally swap the two receivers in that square.
  const side = indices(100);
  const straight = side.map(i => (i < 50 ? 0 : 50) + (i + 48) % 50);
  const crossed = straight.map(j => j ^ 1);
  const hidden = (a, b) => side.map(i => [a[i], b[i]]);
  const shift = side.map(i => (i + 1) % 100);
  const P = rankings(shift, hidden(straight, crossed), i => i < 50);
  const R = rankings(inverse(shift), hidden(inverse(straight), inverse(crossed)), j => j >= 50);
  const original = market(P, R);

  // Both twins put 0 before 1 for P3. Only twin B reverses P2's top two.
  const twinP = P.slice();
  twinP[3] = [0, 1, ...P[3].slice(2)];
  const twinA = market(twinP, R);
  const twinBP = twinP.slice();
  twinBP[2] = [1, 0, ...P[2].slice(2)];
  const twinB = market(twinBP, R);

  function missing(i, j) {
    return j === straight[i] || j === crossed[i];
  }

  function squares(bits, after) {
    if (!Array.isArray(bits) || bits.length !== 50 || [...bits].some(b => typeof b !== "boolean") ||
        typeof after !== "boolean") throw new TypeError("Expected 50 booleans and a boolean stage");
    const assignment = side.map(i => bits[Math.floor(i / 2)] ? crossed[i] : straight[i]);
    const reference = da(original, (i, j) => !missing(i, j) && (after || i !== 49 || j !== 50));
    const right = inverse(assignment), refRight = inverse(reference);
    let improved = 0;
    for (const i of side) {
      if (prefers(original.pr[i], assignment[i], reference[i])) improved++;
      if (prefers(original.rr[i], right[i], refRight[i])) improved++;
    }
    return {
      assignment, blockers: blockers(original, assignment).length, improved,
      reference, referenceBlockers: blockers(original, reference).length
    };
  }

  function options() {
    return side.flatMap(i => {
      const j = Math.min(straight[i], crossed[i]);
      return [[i, j], [i, j + 1]];
    });
  }

  // A unanimous improvement uses only blocking edges. Any pair blocking
  // that improvement would also block the reference, so components decouple.
  function stableCount(m, pairs) {
    const rows = side.map(() => []), cols = side.map(() => []);
    for (const [i, j] of pairs) {
      rows[i].push(j);
      cols[j].push(i);
    }
    if (rows.some(a => !a.length) || cols.some(a => !a.length)) return 0;

    const seen = new Set();
    let total = 1;
    for (const start of side) {
      if (seen.has(start)) continue;
      const component = [start], receivers = new Set();
      seen.add(start);
      for (const i of component) for (const j of rows[i]) {
        if (receivers.has(j)) continue;
        receivers.add(j);
        for (const k of cols[j]) {
          if (seen.has(k)) continue;
          seen.add(k);
          component.push(k);
        }
      }
      if (component.length !== receivers.size) return 0;

      // Enumerate only local perfect matchings, never their Cartesian product.
      const left = [], right = [];
      function count(k) {
        if (k === component.length) {
          for (const i of component) for (const j of rows[i]) {
            if (blocks(m, left, right, i, j)) return 0;
          }
          return 1;
        }
        const i = component[k];
        let sum = 0;
        for (const j of rows[i]) {
          if (right[j] !== undefined) continue;
          left[i] = j;
          right[j] = i;
          sum += count(k + 1);
          right[j] = undefined;
        }
        return sum;
      }
      total *= count(0);
      if (!total) return 0;
    }
    return total;
  }

  function opening(i, j) {
    if (!Number.isInteger(i) || i < 0 || i >= side.length || !Number.isInteger(j) || !missing(i, j)) {
      throw new RangeError("Expected a pair from Engine.options()");
    }
    const allowed = (p, r) => !missing(p, r) || (p === i && r === j);
    function run(m) {
      const assignment = da(m, allowed);
      const pairs = blockers(m, assignment);
      return {assignment, blockers: pairs.length, count: stableCount(m, pairs)};
    }
    return {original: run(original), A: run(twinA), B: run(twinB)};
  }

  return {cascade, squares, options, opening};
})();

if (typeof module !== "undefined" && module.exports) module.exports = Engine;
