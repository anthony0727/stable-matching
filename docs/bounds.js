// Mirrors frontier.interval, one_edge.bound and budget.closed.
// A missing explicit value is null, never a rounded estimate or zero.
const Bounds = (() => {
  "use strict";
  function check(ok) {
    if (!ok) throw new RangeError("Outside the parameter range of the theorem");
  }
  function interval(n, h, d) {
    check([n, h, d].every(Number.isSafeInteger) && d >= 1 && n >= 2*d+4 &&
          h >= 2*n && h <= n*n-n*d);
    return [n*d, Math.min(n*n-h, (n-1)**2 - (d+2)*(n-d-2))];
  }
  function ceiling(n, h, lost = 0) {
    check([n, h, lost].every(Number.isSafeInteger) && n >= 2 &&
          (lost === 0 || lost === 1) && n+2-lost <= h && h <= n*n-lost);
    return Math.min(n*n-h, (n-3)*Math.min(n, h-n+lost) + 2+lost);
  }
  function gap(n, m, atMost = false) {
    check([n,m].every(Number.isSafeInteger) && n > 0 && m >= 0 && m <= n*n);
    if (n <= 6 || m <= n) return 0n;
    if (atMost && n <= 9) m = Math.min(m, {7:21, 8:29, 9:39}[n]);
    if (!atMost && m > n*n-6*n+14) return 0n;
    const k = Math.floor((m-n-1)/2);
    const d = 2*k - (n-1);
    const power = e => 1n << BigInt(e);
    if (n === 7) return k === 0 ? 1n : 2n;
    if (n === 8) return m <= 14 ? power(k) : m === 15 || m === 30 ? 5n : 6n;
    if (n === 9) {
      if (m <= 17) return power(k);
      if (m <= 19 || m >= 40) return 12n;
      return m <= 21 ? 16n : 20n;
    }
    if (d <= 0) return power(k);
    if (d === 1) return 3n * power(k-2);
    if (d === 2) return 5n * power(k-3);
    if (d === 3) return power(k-1);
    if (d === 4) return 7n * power(k-4);
    return null;
  }
  return { interval, ceiling, gap };
})();
if (typeof module !== "undefined") module.exports = Bounds;
