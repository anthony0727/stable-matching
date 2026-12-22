"use strict";
const repo = "https://github.com/anthony0727/stable-matching";
const studies = {
  frontier: {
    number: "01",
    title: "One more pair",
    question: "How many pairs can want to switch?",
    intro: "Admit the only blocking pair and keep everyone matched. Now require at least one full-market stable matching that everyone prefers to the new outcome. How far does that lower the maximum number of blockers?",
    folder: "One-more-pair-December-21-2026",
    check: "Lean 4 proves the joint interval and its attainment. The replay shows the disjoint alternatives in the construction; the chart evaluates the bounds.",
    link: ["Lean proof","lean/OneEdge/Frontier.lean"],
    show: frontier
  },
  opening: {
    number: "02",
    title: "The second opening",
    question: "Same assignments. Same welfare?",
    intro: "Markets A and B agree on every visible ranking and every assignment. Try all 200 openings. For just one, a hidden comparison decides whether everyone prefers the alternatives.",
    folder: "The-second-opening-December-22-2026",
    check: "The paper proves the collapse theorem. The browser reruns deferred acceptance and counts alternatives for all 200 single openings in each example.",
    link: ["Python checks","check.py"],
    show: opening
  },
  budgets: {
    number: "03",
    title: "One hidden comparison",
    question: "Can a larger budget shrink the gap?",
    intro: "One person swaps the order of two hidden names. The assignments stay the same. Compare the largest possible difference in unanimous alternatives when the number of forbidden pairs is fixed versus capped.",
    folder: "One-hidden-comparison-December-22-2026",
    check: "The paper gives proofs and an exact finite optimization. The chart evaluates explicit formulas only. AnTT checks three arithmetic implications, not the full theorem.",
    link: ["Formula checker","budget.py"],
    show: budgets
  },
  cascade: {
    number: "A",
    title: "Blocking pairs",
    question: "One new pair. Who moves?",
    intro: "Initially just one pair would rather be together. Let them match and run deferred acceptance again. Switch between the two outcomes or select a cell to inspect it.",
    folder: "Blocking-pairs-after-one-edge-insertion-December-21-2026",
    check: "Lean 4 proves the sharp bound. Each matrix is computed from the constructed rankings and both deferred-acceptance outcomes.",
    link: ["Lean proof","lean/OneEdge/Sharp.lean"],
    show: cascade
  },
  squares: {
    number: "B",
    title: "Unanimous improvements",
    question: "Can everyone agree on a better match?",
    intro: "After one opening, 200 people agree that every one of these alternatives is better. Flip any square to build a matching, then compare it with the original outcome.",
    folder: "Unanimous-improvements-after-one-edge-insertion-December-21-2026",
    check: "Lean 4 proves the bound and construction. The live check verifies one selected alternative, not the entire family by enumeration.",
    link: ["Lean guide","lean/README.md"],
    show: squares
  }
};

const scenes={
  frontier: {
    tag:"Disjoint alternatives", name:"One more pair",
    deck:"Suppose all 200 people still have partners. Requiring one stable alternative they all prefer lowers the maximum number of blocking pairs from 9,702 to 9,510.",
    replay:"Layers", explore:"Bounds",
    guide:"Each dark line joins a proposer above to a receiver below. The red line traces one couple. Each layer pairs everyone, with no pair repeated across layers. Each step constructs a new market at the indicated requirement, with twice as many eligible pairs as people on one side. The 9,702 and 9,510 ceilings are for 100 per side, with no one left single."
  },
  opening:{
    tag:"Hidden preferences",name:"The second opening",
    deck:"Two markets give the same assignments in all 200 trials. In one trial a hidden preference decides whether all 2⁴⁹ alternatives survive or none do.",
    replay:"Two markets",explore:"200 openings",
    guide:"After P49 and R50 become eligible, the modified markets have the same 2⁴⁹ unanimous alternatives. Watch what happens when P2 and R0 also become eligible. Only the two changed assignments are drawn. R1 is a reference partner in the alternatives, not an eligible option for P2."
  },
  budgets:{
    tag:"Exact vs. capped",name:"One hidden comparison",
    deck:"With nine on each side, raising the exact number of forbidden pairs from 39 to 40 cuts the largest possible gap from 20 to 12. A cap of 40 still permits 20.",
    replay:"The drop",explore:"Budgets",
    guide:"Each bar is a distinct optimization with exactly that many forbidden pairs. The dashed line is a running maximum with at most that many. The nine dots show the sizes of the two blocks in the sharp examples. Once the budget reaches 40, the 4 + 5 split no longer works."
  },
  cascade:{
    tag:"Deferred acceptance",name:"The cascade",
    deck:"Admit one pair and repeat the proposals. By the time the last proposal is accepted, not one of the original couples remains.",
    replay:"Proposals",explore:"Pair matrix",
    guide:"Start from a perfect matching. After opening P0 + R1 we rerun deferred acceptance with P0 last in the queue. Each step shows the proposals held after one decision. The lists rank eligible partners from best to worst. The final red lines count blocking pairs across the full rankings."
  },
  squares:{
    tag:"Independent choices",name:"Fifty squares",
    deck:"Each square admits two choices. All 200 people prefer every one of the 2⁵⁰ combinations to the new assignment.",
    replay:"Switches",explore:"Check a choice",
    guide:"Each group contains two proposers and two receivers. Flip the connections and compare the same candidate with the restricted assignment before and after P49 + R50 open. Playback crosses one more square at each step. The check runs against all 10,000 pairs."
  }
};
const keys=Object.keys(studies);
const figure = entry => "Fig. " + entry.number.replace(/^0/, "") + ".";
for (const a of byId("galleryList").querySelectorAll("a")) {
  const key=a.hash.slice(1), entry=studies[key], card=scenes[key];
  a.innerHTML=`<div class="teaser"><div class="eyebrow"><i>${figure(entry)}</i> ${card.tag}</div>
    <h2>${card.name}</h2><p>${card.deck}</p>
    <span class="launch">View figure ${Art.icon("right")}</span></div>
    <canvas class="preview" data-scene="${key}" aria-hidden="true"></canvas>`;
  byId("selectStudy").add(new Option(entry.number+"   "+card.name,key));
}
Art.button("home","back"); Art.button("info","info"); Art.button("expand","expand"); Art.button("close","exit");
byId("selectStudy").onchange=e=>{location.hash=e.target.value;};
byId("info").onclick=()=>byId("reading").showModal();
byId("close").onclick=()=>byId("reading").close();
byId("reading").onclick=e=>{
  const r=e.currentTarget.getBoundingClientRect();
  if (e.clientX<r.left || e.clientX>r.right || e.clientY<r.top || e.clientY>r.bottom) e.currentTarget.close();
};
byId("expand").hidden=!document.fullscreenEnabled;
byId("expand").onclick=async()=>{
  try {
    if (document.fullscreenElement) await document.exitFullscreen();
    else await document.documentElement.requestFullscreen();
  } catch { byId("expand").hidden=true; }
};
document.addEventListener("fullscreenchange",()=>{
  const full=Boolean(document.fullscreenElement);
  Art.button("expand",full?"collapse":"expand",full?"Exit full screen":"Full screen");
});

let cleanup=()=>{};
function route() {
  const [key,which]=location.hash.slice(1).split("/");
  const home=!keys.includes(key);
  const explore=which==="explore";
  cleanup();
  pause();
  byId("reading").close();
  byId("experiment").onpointerdown=byId("experiment").onkeydown=null;
  byId("experiment").replaceChildren();
  byId("gallery").hidden=!home;
  byId("study").hidden=home;
  byId("player").hidden=home || explore;
  byId("explorer").hidden=home || !explore;
  document.body.classList.toggle("watching",!home && !explore);
  if (home) {
    document.title="Stable matching · Anthony W. Jung";
    cleanup=Art.gallery();
    return;
  }
  const entry=studies[key], card=scenes[key];
  document.title=card.name+" · Stable matching";
  text("studyname",card.name);
  byId("line").dataset.figure=figure(entry);
  byId("studyname").title=card.name;
  if (key==="budgets") byId("studyname").innerHTML='<span class="prefix">One </span>hidden comparison';
  byId("selectStudy").value=key;
  for (const [id,selected,hash,label] of [
    ["viewMotion",!explore,key,card.replay],["viewExplore",explore,key+"/explore",card.explore]
  ]) {
    const tab=byId(id);
    tab.href="#"+hash;
    tab.textContent=label;
    if (selected) tab.setAttribute("aria-current","page"); else tab.removeAttribute("aria-current");
  }
  text("question",entry.question);text("intro",entry.intro);
  text("issue",`${entry.number.length===1?"Component note":"Paper"} ${entry.number}   /   ${card.tag}`);
  text("topic",card.name);
  text("guide",card.guide);
  const path="preprints/"+entry.folder+"/";
  byId("pdf").href=repo+"/blob/main/"+path+"paper.pdf";
  const [label,file]=entry.link;
  const proof=repo+"/blob/main/"+(file.includes("/") ? file : path+file);
  byId("reference").innerHTML=`<div><b>Verification.</b> ${entry.check}</div>
    <div class="links"><a href="${proof}">${label} ↗</a>
    <a href="${repo}/tree/main/${path}">Source &amp; citation ↗</a></div>`;
  document.querySelector(".glossary").open=false;
  if (explore) {
    const resize=entry.show();
    const box=byId("experiment");
    let lastWidth=box.getBoundingClientRect().width;
    const observer=new ResizeObserver(()=>{
      const w=box.getBoundingClientRect().width;
      if (w!==lastWidth && resize) resize();
      lastWidth=w;
    });
    observer.observe(box);
    cleanup=()=>observer.disconnect();
  } else cleanup=Art.mount(key);
  window.scrollTo(0,0);
}
window.addEventListener("hashchange",route);
route();
