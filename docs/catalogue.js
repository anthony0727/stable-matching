"use strict";
const repo = "https://github.com/anthony0727/stable-matching";
const studies = {
  frontier: {
    number: "01",
    title: "One more pair",
    question: "How many pairs can want to switch?",
    intro: "Admit the only blocking pair. Now require at least one full-market stable matching that everyone prefers to the new outcome. How far does that lower the maximum number of blockers?",
    folder: "One-more-pair-December-21-2026",
    check: "Lean 4 proves the joint interval and its attainment. The chart evaluates that theorem.",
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

let resize;
let previousWidth;
const route = () => {
  pause();
  byId("experiment").onpointerdown = null;
  byId("experiment").onkeydown = null;
  const key=location.hash.slice(1);
  const slug=Object.hasOwn(studies,key) ? key : "frontier";
  const entry=studies[slug];
  for (const a of document.querySelectorAll("nav a")) {
    if (a.hash === "#"+slug) a.setAttribute("aria-current","page");
    else a.removeAttribute("aria-current");
  }
  document.title = entry.title+" · Stable matching";
  text("issue",`${entry.number.length === 1 ? "Component note" : "Paper"} ${entry.number}   /   ${entry.title}`);
  text("question",entry.question);
  text("intro",entry.intro);
  const path="preprints/"+entry.folder+"/";
  byId("pdf").href=repo+"/blob/main/"+path+"paper.pdf";
  const [label,file]=entry.link;
  const proof=repo+"/blob/main/"+(file.includes("/") ? file : path+file);
  byId("reference").innerHTML=`<div><b>Verification.</b> ${entry.check}</div>
    <div class="links"><a href="${proof}">${label} ↗</a>
    <a href="${repo}/tree/main/${path}">Source &amp; citation ↗</a></div>`;
  document.querySelector(".glossary").open=false;
  resize=entry.show();
  previousWidth=byId("experiment").clientWidth;
  window.scrollTo(0,0);
};
byId("skip").onclick=e=>{e.preventDefault(); byId("main").focus();};
window.addEventListener("hashchange",route);
route();
new ResizeObserver(entries => {
  const width=entries[0].contentRect.width;
  if (width !== previousWidth) {
    previousWidth=width;
    if (resize) resize();
  }
}).observe(byId("experiment"));
