"use strict";
const byId = id => document.getElementById(id);
const fmt = n => n.toLocaleString("en-US");
const clamp = (n, min, max) => Math.max(min, Math.min(n, max));
const text = (id, value) => { byId(id).textContent = value; };

function panel(body, controls, footer) {
  byId("experiment").innerHTML = `<div class="work">
    <div class="visual">${body}</div><div class="controls">${controls}</div>
    </div><div class="take"><span>In this market</span><p id="insight" aria-live="polite"></p></div>`;
  byId("notes").innerHTML = footer;
}

function dial(id, name) {
  return `<div class="dial">
    <div><label for="${id}">${name}</label>
      <input id="${id}N" type="number" inputmode="numeric" aria-label="${name}, exact value"></div>
    <input type="range" id="${id}">
    <div class="limits"><span></span><span></span></div></div>`;
}

function sync(id, min, max, value) {
  const slider = byId(id);
  for (const input of [slider, byId(id+"N")]) {
    input.min = min;
    input.max = max;
    input.value = value;
    input.disabled = min === max;
  }
  slider.style.setProperty("--fill", ((value-min)/(max-min || 1)*100)+"%");
  const tips = slider.nextElementSibling.children;
  tips[0].textContent = fmt(min);
  tips[1].textContent = fmt(max);
}

function connect(id, change) {
  const input = byId(id+"N");
  byId(id).oninput = e => change(e.target.valueAsNumber);
  input.onchange = () => change(clamp(Math.round(input.valueAsNumber || 0), +input.min, +input.max));
  input.onkeydown = e => { if (e.key === "Enter") input.blur(); };
}

function presets(entries, choose) {
  byId("presets").innerHTML = entries.map(([s]) => `<button>${s}</button>`).join("");
  [...byId("presets").children].forEach((b,i) => { b.onclick = () => choose(...entries[i].slice(1)); });
}

// Move in single integer steps. Manual input or a study change stops playback.
let pause = () => {};
function sweep(id, label) {
  const input = byId(id), play = byId("play");
  const move = amount => {
    input.value = clamp(+input.value + amount, +input.min, +input.max);
    input.dispatchEvent(new Event("input"));
  };
  let timer;
  pause = () => {
    clearInterval(timer);
    timer = null;
    play.textContent = "▶";
    play.setAttribute("aria-label","Play");
    play.title = "Play";
  };
  byId("back").onclick = () => { pause(); move(-1); };
  byId("forward").onclick = () => { pause(); move(1); };
  play.onclick = () => {
    if (timer) return pause();
    if (+input.value === +input.max) move(-Infinity);
    play.textContent = "Ⅱ";
    play.setAttribute("aria-label","Pause");
    play.title = "Pause";
    timer = setInterval(() => {
      move(1);
      if (+input.value === +input.max) pause();
    }, 520);
  };
  const stop = event => {
    if (event.target.closest("#experiment") && !event.target.closest(".transport")) pause();
  };
  byId("experiment").onpointerdown = stop;
  byId("experiment").onkeydown = stop;
  pause();
  return () => {
    text("position",label+" = "+fmt(+input.value));
    byId("back").disabled = +input.value === +input.min;
    byId("forward").disabled = +input.value === +input.max;
    play.disabled = input.disabled;
  };
}
document.addEventListener("visibilitychange", () => { if (document.hidden) pause(); });

function plotFrame(label, keyA, keyB) {
  return `<div class="plot" id="plot"></div>
    <div class="axis">${label}</div>
    <div class="transport"><button id="back" aria-label="Previous value" title="Previous">‹</button>
      <button id="play" aria-label="Play">▶</button>
      <button id="forward" aria-label="Next value" title="Next">›</button>
      <span id="position"></span></div>
    <div class="key"><span>${keyA}</span><span class="dash">${keyB}</span></div>`;
}

function metric(label,id,style="") {
  return `<div class="metric ${style}"><span>${label}</span><strong id="${id}"></strong></div>`;
}

function frontier() {
  let n = 100, h = 200, d = 1;
  panel(
    `<div class="metrics">${metric("Maximum blockers","high")}${metric("Without the requirement","base","warm")}</div>`+
    plotFrame("Required alternatives with no shared couple (d)", "Sharp ceiling", "No requirement"),
    `<div class="bar"><h2>Market</h2><button id="reset">Reset</button></div>
    ${dial("n","People per side")}${dial("h","Eligible pairs after opening")}${dial("d","Required alternatives")}
    <div class="presets" id="presets"></div>`,
    `<h2>Why a ceiling?</h2><p>Each alternative is a full-market stable matching that everyone strictly prefers to the new outcome. Every couple it uses must therefore be a blocking pair. Requiring several such matchings with no couple shared between them also constrains <em>which</em> pairs can block.</p>
    <p>Both restricted outcomes here are perfect. With <i>n</i> people per side, <i>h</i> eligible pairs after opening and at least <i>d</i> ≥ 1 disjoint alternatives, the attainable integers are</p>
    <div class="formula"><i>nd</i> ≤ <i>b</i> ≤ min { <i>n</i>² − <i>h</i>, (<i>n</i> − 1)² − (<i>d</i> + 2)(<i>n</i> − <i>d</i> − 2) }.</div>
    <p>Changing the inputs selects a different market. For a fixed point, all scores in the interval can use the same eligible lists, both assignments and the same designated alternatives. Only the placement of forbidden names in the full rankings needs to vary. See also the <a href="#cascade">unconstrained example</a>.</p>`
  );
  const position = sweep("d","d");
  function render() {
    const k = Math.min(Math.floor(n/2)-2, Math.floor((n*n-h)/n));
    d = Math.min(d,k);
    sync("n",6,100,n);
    sync("h",2*n,n*n-n,h);
    sync("d",1,k,d); position();
    const base = Bounds.ceiling(n,h);
    const [lo, hi] = Bounds.interval(n,h,d);
    text("high",fmt(hi)); text("base",fmt(base));
    const points = Array.from({length:k+1}, (_,i) => [i,i ? Bounds.interval(n,h,i)[1] : base, base]);
    Plot.draw(byId("plot"), {
      points, focus:d, label:`Blocker ceiling by disjoint alternatives. At ${d}, ${hi} instead of ${base}.`,
      step:false, onPick:i => { d = Math.max(1,i); render(); }
    });
    const effect = base === hi ? "The eligibility budget already limits the ceiling." :
      `The requirement lowers the ceiling by <b>${fmt(base-hi)}</b>.`;
    const range = lo === hi ? `Only <b>${fmt(lo)}</b> blockers are possible.` :
      `Every count from <b>${fmt(lo)} to ${fmt(hi)}</b> is attainable.`;
    byId("insight").innerHTML = range+" "+effect;
  }
  function set(size, allowed, required) {
    n=size; h=allowed; d=required; render();
  }
  connect("n", v => set(v,2*v,d));
  connect("h", v => set(n,v,d));
  connect("d", v => set(n,h,v));
  byId("reset").onclick = () => set(100,200,1);
  presets([["6 × 6",6,12,1],["48 alternatives",100,200,48],["Dense",100,9800,2]],set);
  render();
  return render;
}

function budgets() {
  let n = 9, m = 40;
  panel(
    `<div class="metrics">${metric("Exactly m forbidden","exact")}${metric("At most m forbidden","upto","warm")}</div>`+
    plotFrame("Forbidden pairs before the chosen opening (m)", "Exact budget", "At most")+
    `<p class="annotation" id="omitted"></p>`,
    `<div class="bar"><h2>Budget</h2><button id="reset">Reset</button></div>
    ${dial("n","People per side")}${dial("m","Forbidden pairs · m")}
    <div class="presets" id="presets"></div>
    <div class="support"><b>Positive exact gap</b><div id="positive"></div></div>`,
    `<h2>When one more restriction hurts</h2>
    <p>Hold fixed the full-market stable set, the initial unanimous alternatives, and all visible lists and unique assignments from individual openings. Reverse one adjacent comparison of two forbidden names. The gap is the largest possible difference between the two counts of unanimously preferred stable matchings after a chosen opening.</p>
    <p>With nine per side, <button class="inline" id="cliff">39 forbidden pairs</button> permit a split into groups of four and five. At 40 that split is impossible. The remaining split, six and three, supports only 12 changing alternatives. A cap of 40 still lets you spend 39.</p>
    <p>The exact gap is positive precisely for <i>n</i> ≥ 7 and <i>n</i> + 1 ≤ <i>m</i> ≤ <i>n</i>² − 6<i>n</i> + 14. Every value through size nine is explicit. Larger markets have a dense region where the paper gives a finite optimization instead of a formula. The plot does not run a solver or substitute a lower bound.</p>`
  );
  const position = sweep("m","m");
  function render() {
    sync("n",1,100,n); sync("m",0,n*n,m); position();
    const exact = Bounds.gap(n,m), cap = Bounds.gap(n,m,true);
    const limit = n*n-6*n+14;
    text("positive",n < 7 ? "None at this size" : `${n+1}–${fmt(limit)} forbidden pairs`);
    for (const [key,val] of [["exact",exact],["upto",cap]]) {
      text(key,val === null ? "Not tabulated" : fmt(val));
      byId(key).classList.toggle("long",val === null || val > 9999999n);
    }
    // Zoom to a neighbourhood for very large domains; the control still spans n².
    const width = Math.min(n*n,Math.max(50,2*n+10));
    const start = clamp(m-Math.floor(width*.84),0,n*n-width);
    const points = Array.from({length:width+1}, (_,i) => {
      const j=start+i;
      return [j, ...[false,true].map(cap => {
        const v = Bounds.gap(n,j,cap);
        return v === null ? null : Number(v);
      })];
    });
    Plot.draw(byId("plot"), {
      points, focus:m, label:`Maximum gap at ${m} forbidden pairs. Exact: ${exact ?? "not tabulated"}. Cap: ${cap ?? "not tabulated"}.`,
      step:true, onPick:i => { m=i; render(); }
    });
    text("omitted",points.some(row => row.includes(null)) ?
      "Hatching: at least one curve has no explicit value. Missing does not mean zero." : "");
    const lower = n >= 7 && n+1 <= m && m <= limit;
    if (exact === null || cap === null) {
      text("insight", (lower ? "A positive gap is possible." : "No positive gap is possible at exactly this budget.")+
        " The unlisted optimum requires the paper’s separate finite optimization.");
    } else if (exact < cap) {
      let j = m;
      while (j > 0 && Bounds.gap(n,j-1,true) === cap) j--;
      byId("insight").innerHTML = `Using exactly ${m} gives <b>${fmt(exact)}</b>. With a cap of ${m}, use ${j} instead to get <b>${fmt(cap)}</b>.`;
    } else {
      text("insight", lower ? `Spending all ${m} attains the maximum under the cap. The two values coincide.` :
        "No positive gap is possible under either budget.");
    }
  }
  function set(size, budget) { n=size; m=budget; render(); }
  connect("n", v => set(v,Math.min(v*v, v === 9 ? 40 : v*2)));
  connect("m", v => set(n,v));
  byId("reset").onclick = () => set(9,40);
  byId("cliff").onclick = () => { pause(); set(9,39); byId("experiment").scrollIntoView(); };
  presets([["9 · 39",9,39],["9 · 40",9,40],["9 · 42",9,42],["100 · 200",100,200]],set);
  render();
  return render;
}
