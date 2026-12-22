"use strict";

function opening() {
  const options = Engine.options();
  const results = options.map(([i,j]) => Engine.opening(i,j));
  const differs = row => row.A.count !== row.B.count;
  const special = results.findIndex(differs);
  const surviving = results.filter(differs).length;
  const count = v => v === 0 ? "0" : `2<sup>${Math.log2(v)}</sup>`;
  const peak = 2**50, half = 2**49;
  panel(
    `<div class="bar"><h2>Unanimous alternatives</h2><span class="aside">100 per side</span></div>
    <div class="outcomes">
      <div class="tablehead"><span>Full rankings</span><span>Before</span><span>After</span><span>Blockers after</span></div>
      ${[["original","Original","Peak example",peak],["A","Market A","P₂: R₀ ≻ R₁",half],["B","Market B","P₂: R₁ ≻ R₀",half]].map(
        ([id,name,rule,n]) => `<div class="outrow"><span><b>${name}</b><small>${rule}</small></span>
        <span>${count(n)}</span><span id="out-${id}"></span><span id="block-${id}"></span></div>`).join("")}
    </div>
    <div class="comparison"><div class="kicker">Same assignment in A &amp; B</div>
      <div id="pairChanges"></div></div>`,
    `<div class="bar"><h2>Open a pair</h2><button id="reset">Reset</button></div>
    <label for="chosen" class="sr">Additional pair to admit</label>
    <div class="stepping"><button id="prev" aria-label="Previous opening">‹</button>
      <select id="chosen">${options.map(([i,j],idx)=>`<option value="${idx}">P${i} + R${j}</option>`).join("")}</select>
      <button id="next" aria-label="Next opening">›</button></div>
    <div class="openings" id="dots" role="group" aria-label="Map of the 200 openings"></div>
    <p class="small">Each dot opens one of 200 pairs. Only <button class="inline" id="outlier">${surviving} in 200</button> separates A and B.</p>`,
    `<h2>One observation is missing</h2>
    <p>The first opening, P49 + R50, has already happened. In the <a href="#squares">original example</a> all 2<sup>50</sup> alternatives disappear after any further nonempty expansion. This is a statement about every stable outcome, not just the single openings shown here.</p>
    <p>A and B are two <em>modified</em> markets. They start with the same 2<sup>49</sup> alternatives. Only P2’s order of two forbidden partners differs. All full-market stable matchings, eligible lists and unique assignments agree across the 200 single-opening trials. The full blocker counts are not among those observations.</p>
    <p>Try the highlighted pair. P2 gets R0 in both markets but gets R1 in every old alternative. That one comparison decides whether anyone dissents. The underlying stable set has not changed.</p>`
  );
  const dots = results.map((row,i) => {
    const b = document.createElement("button");
    b.title = `P${options[i][0]} + R${options[i][1]}`;
    b.setAttribute("aria-label",b.title + (differs(row) ? ", different counts" : ""));
    b.classList.toggle("different",differs(row));
    b.onclick = () => pick(i);
    b.onkeydown = e => {
      const delta = {ArrowRight:1,ArrowLeft:-1,ArrowUp:-20,ArrowDown:20}[e.key];
      if (delta) {
        e.preventDefault();
        pick(clamp(i+delta,0,199));
        dots[current].focus();
      }
    };
    byId("dots").append(b);
    return b;
  });
  let current;
  function pick(index) {
    const row = results[index];
    current = index;
    byId("chosen").value = String(current);
    dots.forEach((b,i) => {
      b.tabIndex = i === current ? 0 : -1;
      b.setAttribute("aria-pressed",i === current);
    });
    for (const [k,stats] of Object.entries(row)) {
      const el = byId("out-"+k);
      el.innerHTML = count(stats.count);
      el.className = stats.count ? "survived" : "gone";
      el.title = fmt(stats.count);
      text("block-"+k,fmt(stats.blockers));
    }
    const change = row.A.assignment.flatMap((j,i) => {
      const old=(i+1)%100;
      return j === old ? [] : [`<span>P${i} : R${old} <span>→</span> <b>R${j}</b></span>`];
    });
    byId("pairChanges").innerHTML = change.slice(0,3).join("")+
      (change.length>3 ? `<span>+ ${change.length-3} more changes</span>` : "");
    byId("insight").innerHTML = differs(row) ?
      `P2 prefers R0 in A and R1 in B. All <b>${fmt(row.B.count)}</b> alternatives survive in B. None survive in A.` :
      `This opening leaves <b>zero</b> alternatives in all three markets. Try P2 + R0 to see why the two modified markets can disagree.`;
  }
  byId("chosen").onchange = e => pick(+e.target.value);
  byId("prev").onclick = () => pick((current+199)%200);
  byId("next").onclick = () => pick((current+1)%200);
  byId("reset").onclick = byId("outlier").onclick = () => pick(special);
  pick(special);
}

function switches(first,second) {
  return `<div class="switch"><button id="before">${first}</button><button id="after">${second}</button></div>`;
}
function pressed(after) {
  byId("before").setAttribute("aria-pressed",!after);
  byId("after").setAttribute("aria-pressed",after);
}

function squares() {
  let bits = Array(50).fill(false), focus = 24, after = true;
  panel(
    `<div class="bar"><h2>50 independent squares</h2><span class="aside" id="crossed"></span></div>
    <div class="tiles" id="tiles" role="group" aria-label="Flip any square"></div>
    <div class="selection"><div id="couples"></div><span id="code"></span></div>`,
    `<div class="bar"><h2>Compare against</h2><button id="reset">Reset</button></div>
    ${switches("Before","After opening")}
    <div class="summary">${metric("People who prefer your choice","prefer")}
      <p id="tested"></p><p id="ref"></p></div>
    <div class="presets"><button id="straight">All straight</button><button id="cross">All crossed</button><button id="invert">Invert</button></div>`,
    `<h2>Why every combination works</h2>
    <p>The only full-market blocker before the opening is P49 + R50. Admit them and they match each other. The 200 remaining forbidden pairs now all block. They form 50 disjoint groups, each with two proposers and two receivers.</p>
    <p>Flip a square to change the selected partners. The browser checks all 10,000 possible pairs for blocking and compares all 200 partners with the selected reference. Switch between before and after without changing your choices.</p>
    <p>Two independent choices in each group give 2<sup>50</sup> full-market stable matchings. They were stable all along. Only the comparison outcome changes. At most two of this family can share no couple: a choice and its complete inverse.</p>`
  );
  function glyph(cross) {
    return `<svg viewBox="0 0 48 34" aria-hidden="true"><path d="${cross?"M7 6L41 28M7 28L41 6":"M7 6H41M7 28H41"}" stroke="currentColor" stroke-width="2.2"/>
      <g fill="currentColor"><circle cx="7" cy="6" r="3.8"/><circle cx="7" cy="28" r="3.8"/></g>
      <g fill="var(--paper)" stroke="currentColor" stroke-width="2"><circle cx="41" cy="6" r="3.5"/><circle cx="41" cy="28" r="3.5"/></g></svg>`;
  }
  const tiles = bits.map((_,i) => {
    const b = document.createElement("button");
    byId("tiles").append(b);
    b.onclick = () => { focus=i; bits[i]=!bits[i]; render(); };
    return b;
  });
  function render() {
    const s=Engine.squares(bits,after), a=s.assignment;
    pressed(after);
    const couples = i => `P${2*i} + R${a[2*i]}   /   P${2*i+1} + R${a[2*i+1]}`;
    tiles.forEach((b,i) => {
      b.innerHTML = glyph(bits[i]);
      b.title = `Square ${i+1}: ${couples(i)}`;
      b.setAttribute("aria-label",b.title);
      b.setAttribute("aria-pressed",bits[i]);
      b.classList.toggle("chosen",i === focus);
    });
    text("crossed",`${bits.filter(Boolean).length} crossed`);
    text("couples",`${focus+1} · ${couples(focus)}`);
    const code=bits.reduce((num,b,i)=>num+(b?2**i:0),0);
    text("code","Choice "+fmt(code));
    text("prefer",`${s.improved} / 200`);
    text("tested",`Your matching: ${s.blockers} blockers across all 10,000 pairs.`);
    text("ref",`Restricted outcome: ${s.referenceBlockers} ${s.referenceBlockers === 1 ? "blocker" : "blockers"}.`);
    byId("insight").innerHTML = after ?
      `All <b>${fmt(2**50)}</b> choices are unanimous improvements. Even P49 and R50 prefer their partners in your choice to each other.` :
      `Your choice is still stable, but <b>${200-s.improved} people</b> prefer their original partners. No choice is unanimous.`;
  }
  byId("before").onclick = () => { after=false; render(); };
  byId("after").onclick = () => { after=true; render(); };
  byId("straight").onclick = () => { bits.fill(false); render(); };
  byId("cross").onclick = () => { bits.fill(true); render(); };
  byId("invert").onclick = () => { bits=bits.map(b=>!b); render(); };
  byId("reset").onclick = () => { after=true; focus=24; bits.fill(false); render(); };
  render();
}

function cascade() {
  let n=4, h=8, lost=0, after=true, i=1, j=0;
  let market, board;
  panel(
    `<div class="bar"><h2>Who wants to switch?</h2>${switches("Before","After")}</div>
    <div class="matrix"><canvas id="board" role="img"></canvas>
      <div>${metric("Blocking pairs","score","warm")}
        <p class="dimension" id="matches"></p>
        <div class="swatches"><span>Matched</span><span>Blocking</span></div>
        <div class="inspect"><b>Inspect a pair</b>
        <div><label>P<select id="row"></select></label><label>R<select id="col"></select></label></div>
        <p id="pair"></p></div></div></div>`,
    `<div class="bar"><h2>Construction</h2><button id="reset">Reset</button></div>
    ${dial("n","People per side")}${dial("h","Eligible pairs after opening")}
    <label class="check"><input type="checkbox" id="lost"> Lose one match</label>
    <div class="presets" id="presets"></div>`,
    `<h2>A cascade, one pair at a time</h2>
    <p>Rows are proposers and columns are receivers. Select any cell to see how both people rank the switch. A pair blocks only if both prefer each other to their current partners. Even forbidden pairs count. Being single ranks last.</p>
    <p>Each parameter setting builds a fresh extremal market and reruns deferred acceptance. Within that example the only change between the two views is admitting P0 + R1. In the four-by-four case all four original matches break. At 100 per side the ceiling is 9,702 blockers if everyone stays matched and 9,703 if one match is lost.</p>
    <p>Requiring a full stable alternative everyone prefers lowers the ceiling. Explore the <a href="#frontier">joint result</a>.</p>`
  );
  const canvas = byId("board");
  const style = getComputedStyle(canvas);
  const color = key => style.getPropertyValue("--"+key).trim();
  const empty = color("faint"), ink = color("ink"), red = color("accent");
  function paint() {
    const stage = after ? market.after : market.before;
    const size = canvas.clientWidth, dpr = window.devicePixelRatio || 1;
    const ctx = canvas.getContext("2d");
    canvas.width = canvas.height = Math.round(size*dpr);
    ctx.scale(dpr,dpr);
    const pad=n<=12 ? 25 : 5, stride=(size-pad-4)/n;
    const gap = Math.min(4,stride*.09);
    const center = k => pad + stride*(k+.5);
    const fill = (a,b,color) => {
      ctx.fillStyle=color;
      ctx.fillRect(pad+stride*b+gap/2,pad+stride*a+gap/2,stride-gap,stride-gap);
    };
    ctx.textAlign="center"; ctx.textBaseline="middle"; ctx.font="italic 14px "+color("display");
    for (let a=0;a<n;a++) {
      for (let b=0;b<n;b++) fill(a,b,empty);
      if (stage.assignment[a] !== -1) fill(a,stage.assignment[a],ink);
      if (pad>5) {
        ctx.fillStyle=ink;
        ctx.fillText("R"+a,center(a),12); ctx.fillText("P"+a,12,center(a));
      }
    }
    for (const [a,b] of stage.blockers) fill(a,b,red);
    ctx.strokeStyle=ink; ctx.lineWidth=2;
    ctx.strokeRect(pad+stride*j-1,pad+stride*i-1,stride+2,stride+2);
    canvas.onclick = event => {
      const rect=canvas.getBoundingClientRect();
      i=clamp(Math.floor((event.clientY-rect.top-pad)/stride),0,n-1);
      j=clamp(Math.floor((event.clientX-rect.left-pad)/stride),0,n-1);
      inspect();
    };
  }
  function inspect() {
    const stage=after?market.after:market.before;
    const partner=stage.assignment[i], suitor=stage.assignment.indexOf(j);
    const betterP=partner<0 || market.P[i].indexOf(j)<market.P[i].indexOf(partner);
    const betterR=suitor<0 || market.R[j].indexOf(i)<market.R[j].indexOf(suitor);
    const verdict = partner === j ? "Already matched." :
      (betterP && betterR ? "Both would switch." : betterP ? "Only P would switch." : betterR ? "Only R would switch." : "Neither would switch.");
    byId("row").value=String(i); byId("col").value=String(j);
    text("pair",verdict);
    text("score",fmt(stage.blockers.length)); text("matches",`${n-stage.assignment.filter(x=>x<0).length} matches`);
    const p = partner<0 ? "is single" : `has R${partner}`;
    const r = suitor<0 ? "is single" : `has P${suitor}`;
    byId("insight").innerHTML = `P${i} ${p}; R${j} ${r}. <b>${verdict}</b> The full blocker count goes from 1 to <b>${fmt(market.after.blockers.length)}</b> when P0 + R1 become eligible.`;
    canvas.setAttribute("aria-label",`${n} by ${n} pair matrix, ${stage.blockers.length} blockers. Use the P and R selectors to inspect pairs.`);
    pressed(after);
    paint();
  }
  function render() {
    sync("n",3,100,n);
    sync("h",n+2-lost,n*n-lost,h);
    byId("lost").checked=Boolean(lost);
    market=Engine.cascade(n,h,lost);
    i=Math.min(n-1,i); j=Math.min(n-1,j);
    for (const key of ["row","col"]) {
      byId(key).innerHTML=Array.from({length:n},(_,k)=>`<option>${k}</option>`).join("");
    }
    inspect();
  }
  function set(size, loss) {
    n=size; lost=loss; h=2*n-lost; i=1; j=0; after=true; render();
  }
  connect("n", v=>set(v,lost));
  connect("h", v=>{ h=v; render(); });
  byId("row").onchange=e=>{ i=+e.target.value; inspect(); };
  byId("col").onchange=e=>{ j=+e.target.value; inspect(); };
  byId("before").onclick=()=>{after=false; inspect();};
  byId("after").onclick=()=>{after=true; inspect();};
  byId("lost").onchange=e=>set(n,+e.target.checked);
  byId("reset").onclick=()=>set(4,0);
  presets([["4 × 4",4,0],["100 × 100",100,0],["One loss",100,1]],set);
  render();
  return paint;
}
