const Replay = (() => {
  "use strict";

  function cascade(n) {
    if (![4, 8, 12].includes(n)) throw new RangeError("Invalid chain size");
    const engine = typeof module !== "undefined" && module.exports ? require("./engine.js") : Engine;
    const events = [];
    const market = engine.cascade(n, 2*n, 0, event => events.push(event));
    // In this 2n-edge construction the before and after assignments
    // are disjoint, so their union accounts for every eligible pair.
    function orders(opened) {
      const eligible = (p, r) => market.before.assignment[p] === r ||
        (market.after.assignment[p] === r && (opened || p !== 0));
      return {
        P: market.P.map((row, p) => row.filter(r => eligible(p, r))),
        R: market.R.map((row, r) => row.filter(p => eligible(p, r))),
      };
    }
    const ranks = {before: orders(false), after: orders(true)};
    return {n, market, events, ranks};
  }

  function chain(n) {
    return cascade(n).events;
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

  return {cascade, chain, layers};
})();

if (typeof module !== "undefined" && module.exports) module.exports = Replay;
