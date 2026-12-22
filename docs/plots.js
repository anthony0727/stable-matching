// A discrete, clickable plot. Every vertex is evaluated at an integer parameter.
// Missing entries have no line or dot, even when a known zero occurs later.
const Plot = (() => {
  "use strict";
  const fmt = x => x.toLocaleString("en-US");
  const short = x => x >= 1e6 ? new Intl.NumberFormat("en-US", {
    notation: "compact", maximumSignificantDigits: 3
  }).format(x) : fmt(x);

  function draw(host, {points, focus, label, step, onPick}) {
    const width = Math.max(250, host.clientWidth);
    const height = width < 420 ? 215 : 244;
    const left = 52, right = width-18, bottom = height-30, top = 20;
    const min = points[0][0], max = points.at(-1)[0];
    const values = points.flatMap(p => p.slice(1)).filter(v => v !== null);
    const high = Math.max(1, ...values);
    const low = step ? 0 : Math.min(...values);
    const unit = 10**Math.floor(Math.log10(Math.max(high-low, 1)/4));
    const tick = [1,2,2.5,5,10].map(k => unit*k)
      .find(k => k >= Math.max((high-low)/4,1)) || 1;
    const floor = Math.max(0, Math.floor(low/tick)*tick - (low === high ? tick : 0));
    const ceil = Math.ceil(high/tick)*tick;
    const x = i => left + ((i-min)/(max-min))*(right-left);
    const y = v => bottom - (v-floor)/(ceil-floor)*(bottom-top);
    const cursor = x(focus);
    let art = `<defs>
      <linearGradient id="wash" x2="0" y2="1"><stop stop-color="#6eedd3" stop-opacity=".17"/>
        <stop offset="1" stop-color="#6eedd3" stop-opacity=".01"/></linearGradient>
      <pattern id="hatch" width="7" height="7" patternUnits="userSpaceOnUse">
        <path d="M0 7L7 0" stroke="#909fa8" stroke-width="1" opacity=".34"/>
      </pattern></defs>`;
    for (let v = floor; values.length && v < ceil + tick/2; v += tick) {
      art += `<path d="M${left} ${y(v)}H${right}" class="gridline"/>
        <text x="${left-9}" y="${y(v)+4}" text-anchor="end">${short(v)}</text>`;
    }
    const stride = Math.max(1, Math.ceil((max-min)/(width < 410 ? 4 : 7)));
    const ticks = [min,max];
    for (let i=min+stride; i<=max-.7*stride; i+=stride) ticks.push(i);
    for (const i of ticks) {
      if (Math.abs(x(i)-cursor) < 32) continue;
      art += `<text x="${x(i)}" y="${bottom+21}">${fmt(i)}</text>`;
    }

    // Hatch the span in which at least one series is not evaluated.
    const absent = points.filter(p => p.slice(1).includes(null));
    if (absent.length) {
      const start = Math.max(left,x(absent[0][0]-.5));
      art += `<rect x="${start}" y="${top}" width="${right-start}" height="${bottom-top}" fill="url(#hatch)"/>`;
    }
    art += `<path d="M${cursor} ${top-7}V${bottom}" class="guide"/>
      <text x="${cursor}" y="${bottom+21}" class="cursor">${fmt(focus)}</text>`;
    const dots = [];
    for (const index of [1,2]) {
      const cls = index === 1 ? "curve" : "compare";
      let path = "", active = false;
      for (const p of points) {
        const val = p[index];
        if (val === null) { active = false; continue; }
        const pos = x(p[0]), level = y(val);
        path += !active ? `M${pos} ${level}` : step ? `H${pos}V${level}` : `L${pos} ${level}`;
        active = true;
        if (p[0] === focus) {
          dots.push(`<circle class="${cls}" cx="${pos}" cy="${level}" r="${index === 1 ? 5 : 8}" fill="#0b0f16"/>`);
        } else if (index === 1 && (points.length<=75 || p[0]===min || p[0]===max)) {
          art += `<circle fill="#6eedd3" cx="${pos}" cy="${level}" r="2.6"/>`;
        }
      }
      if (!step && index === 1) {
        art += `<path d="${path}V${bottom}H${left}Z" fill="url(#wash)"/>`;
      }
      art += `<path class="${cls}" d="${path}" fill="none"/>`;
    }
    if (!values.length) {
      art += `<rect x="${width/2-83}" y="${height/2-18}" width="200" height="30" fill="#0b0f16"/>
        <text x="${width/2+17}" y="${height/2+1}">No tabulated values</text>`;
    }
    art += dots.reverse().join("");
    host.innerHTML = `<svg viewBox="0 0 ${width} ${height}" role="img" aria-label="${label}">${art}</svg>`;
    host.onclick = event => {
      const r = host.getBoundingClientRect();
      const t = ((event.clientX-r.left)*width/r.width-left)/(right-left);
      onPick(Math.max(min, Math.min(max, min+Math.round(t*(max-min)))));
    };
  }
  return { draw };
})();
