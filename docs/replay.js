const Replay = (() => {
  "use strict";

  function chain(n) {
    if (![4, 8, 12].includes(n)) throw new RangeError("Invalid chain size");
    const engine = typeof module !== "undefined" && module.exports ? require("./engine.js") : Engine;
    const {P, R} = engine.cascade(n, 2*n, 0);

    // At 2n the only eligible pairs are the diagonal and the forward shift.
    const lists = P.map((row, p) => row.filter(r => r === p || r === (p+1) % n));
    const free = P.map((_, i) => (i+1) % n); // P1, ..., P(n-1), P0
    const held = Array(n).fill(-1), events = [];
    while (free.length) {
      const p = free.shift();
      if (!lists[p].length) continue;
      const r = lists[p].shift(), current = held.indexOf(r);
      let evicted = -1;
      if (current === -1 || R[r].indexOf(p) < R[r].indexOf(current)) {
        if (current !== -1) {
          evicted = current;
          held[current] = -1;
          free.push(current);
        }
        held[p] = r;
      } else {
        free.push(p);
      }
      events.push({p, r, evicted, held: held.slice()});
    }
    return events;
  }

  // frontier.witness shifts back by k within each of two consecutive blocks.
  function layers(n, d) {
    if (![12, 24, 100].includes(n) || !Number.isInteger(d) || d < 1 || d > n/2-2) {
      throw new RangeError("Invalid layer size or count");
    }
    const a = d + 2;
    return Array.from({length: d}, (_, t) => {
      const k = t + 1;
      return Array.from({length: n}, (_, i) => {
        const start = i < a ? 0 : a, size = i < a ? a : n-a;
        return start + (i - start + size - k) % size;
      });
    });
  }

  return {chain, layers};
})();

if (typeof module !== "undefined" && module.exports) module.exports = Replay;
