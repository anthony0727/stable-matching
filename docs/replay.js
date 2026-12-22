const Replay = (() => {
  "use strict";

  function cascade(n) {
    if (![4, 8, 12].includes(n)) throw new RangeError("Invalid chain size");
    const engine = typeof module !== "undefined" && module.exports ? require("./engine.js") : Engine;
    const events = [];
    const market = engine.cascade(n, 2*n, 0, event => events.push(event));
    return {n, market, events};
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
