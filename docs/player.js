"use strict";

const Art = (() => {
  const reduced = matchMedia("(prefers-reduced-motion: reduce)");
  const icons = {
    back:'<path d="M20 12H4m7-7-7 7 7 7"/>',
    right:'<path d="M4 12h16m-7-7 7 7-7 7"/>',
    restart:'<path d="M5 10a7.5 7.5 0 1 1 1 7M5 5v5h5"/>',
    play:'<path fill="currentColor" stroke="none" d="M7 4.5v15L20 12z"/>',
    pause:'<path stroke-width="3.2" stroke-linecap="butt" d="M9 5v14m6-14v14"/>',
    previous:'<path d="M6 5v14"/><path fill="currentColor" stroke="none" d="M18 6v12L8 12z"/>',
    next:'<path d="M18 5v14"/><path fill="currentColor" stroke="none" d="M6 6v12l10-6z"/>',
    info:'<circle cx="12" cy="12" r="9"/><path d="M12 11v5m0-9v.5" stroke-width="2"/>',
    exit:'<path d="M6 6l12 12M18 6 6 18"/>',
    expand:'<path d="M4 9V4h5m6 0h5v5m0 6v5h-5m-6 0H4v-5"/>',
    collapse:'<path d="M4 9h5V4m6 0v5h5m0 6h-5v5m-6 0v-5H4"/>'
  };
  const icon = name => `<svg viewBox="0 0 24 24" width="20" height="20" fill="none" stroke="currentColor" stroke-width="1.65" stroke-linecap="round" stroke-linejoin="round" aria-hidden="true">${icons[name]}</svg>`;
  function button(id,name,label) {
    const b=byId(id);
    b.innerHTML=icon(name);
    if (label) { b.setAttribute("aria-label",label); b.title=label; }
  }

  // Running clocks accumulate visible time only. Every route owns its listeners.
  function clock(tick,fps) {
    let raf,alive=true,last;
    const run = t => {
      if (!alive || document.hidden) return;
      if (last===undefined || t-last>=1000/fps-1) {
        tick(last===undefined?0:Math.min(100,t-last));
        last=t;
      }
      raf=requestAnimationFrame(run);
    };
    function restart() {
      cancelAnimationFrame(raf);
      last=undefined;
      if (!document.hidden) raf=requestAnimationFrame(run);
    }
    document.addEventListener("visibilitychange",restart);
    restart();
    return () => {
      alive=false;cancelAnimationFrame(raf);
      document.removeEventListener("visibilitychange",restart);
    };
  }
  let animate=!reduced.matches;
  function gallery() {
    const cards=[...document.querySelectorAll(".preview")].map(c=>({
      surface:new Motion.Surface(c),key:c.dataset.scene,visible:true
    }));
    const observer=new IntersectionObserver(entries=>{
      for (const entry of entries) {
        const card=cards.find(item=>item.surface.canvas===entry.target);
        card.visible=entry.isIntersecting;
      }
    });
    let t=0, stop;
    function refresh(dt=0,force=false) {
      t+=dt;
      for (const card of cards) if (force || card.visible) Motion.preview(card.key,card.surface,t);
    }
    const sizes=new ResizeObserver(()=>{
      cards.forEach(o=>o.surface.resize());
      refresh(0,true);
    });
    for (const {surface} of cards) {
      sizes.observe(surface.canvas);observer.observe(surface.canvas);
    }
    function toggle() {
      if (stop) stop();
      button("ambient",animate?"pause":"play",animate?"Pause previews":"Play previews");
      byId("ambient").append(animate?"Pause":"Play");
      refresh(0,true);
      if (animate) stop=clock(refresh,28);
    }
    byId("ambient").onclick=()=>{ animate=!animate;toggle(); };
    toggle();
    return ()=>{ if (stop) stop(); observer.disconnect();sizes.disconnect(); };
  }

  // One frame is one integer change, assignment comparison, or DA proposal.
  function mount(slug) {
    const canvas=byId("screen"), s=new Motion.Surface(canvas);
    const timeline=byId("time"), variants=byId("variants");
    let k=0, last=0, ms=0, playing=!reduced.matches, stop, freeze=true;
    let render, narrative, duration=()=>1500, jump=()=>{}, hit;
    function choose(names, value, callback) {
      variants.replaceChildren(...names.map(([label,key])=>{
        const b=document.createElement("button");
        b.textContent=label;
        b.setAttribute("aria-pressed",key===value);
        b.onclick=()=>callback(key);
        return b;
      }));
    }
    // Keep the text equivalent of each label while typesetting the index.
    function caption(id, value) {
      const node=byId(id);
      node.replaceChildren();
      let from=0;
      for (const match of value.matchAll(/\b([PR])(\d+)\b/g)) {
        const letter=document.createElement("i"), index=document.createElement("sub");
        letter.textContent=match[1];index.textContent=match[2];
        node.append(value.slice(from,match.index),letter,index);
        from=match.index+match[0].length;
      }
      node.append(value.slice(from));
    }
    function sync() {
      const {status,description}=narrative();
      caption("counter",status);caption("line",description);
      canvas.setAttribute("aria-label",status+". "+description);
      timeline.max=last;timeline.value=k;timeline.setAttribute("aria-valuetext",status);
      timeline.style.setProperty("--fill",k/last*100+"%");
      text("clock",`${k+1} / ${last+1}`);
      byId("stepBack").disabled=k===0;
      byId("stepNext").disabled=k===last;
    }
    function paint() {
      s.clear();
      render(k,freeze?1:clamp(ms/duration(),0,1));
    }
    function seek(to,autoplay=false) {
      k=clamp(to,0,last);ms=0;
      freeze=!autoplay;
      jump(k);
      sync();
      run(autoplay);
    }
    function run(go) {
      if (stop) {stop();stop=null;}
      playing=go;
      if (go) freeze=false;
      button("toggle",go?"pause":"play",go?"Pause":"Play");
      paint();
      if (!go) return;
      stop=clock(dt=>{
        ms+=dt*+byId("rate").value;
        if (ms>=duration()) {
          if (k===last) {freeze=true;run(false);return;}
          ms=0;k++;jump(k);sync();
        }
        paint();
      },40);
    }

    if (slug==="frontier") {
      let n=24, selected=-1;
      function size(value) {
        n=value;last=n/2-3;selected=-1;
        choose([12,24,100].map(i=>[`${i} × ${i}`,i]),n,v=>{size(v);seek(0);});
      }
      size(n);
      duration=()=>n===100?750:1850;
      render=(k,t)=>Motion.weave(s,n,k+1,k,t,false,selected);
      narrative=()=>{
        const d=k+1;
        const ceiling=Bounds.interval(n,2*n,d)[1];
        const status=`${d} ${d===1?"layer":"layers"} · ${fmt(ceiling)} blockers max`;
        const r=selected<0?null:Replay.layers(n,d)[k][selected];
        const line=selected<0 ?
          `${2*n} eligible pairs. Everyone prefers each layer to the new outcome. No two layers share a couple. Tap a dot to trace one.` :
          `In alternative ${d}, P${selected} gets R${r}. Tap the column again to show all ${d} alternatives.`;
        return {status,description:line};
      };
      hit=(x,y)=>{
        let i=clamp(Math.floor((x-14)/(s.w-28)*n),0,n-1);
        if (y>s.h*.78) i=Replay.layers(n,k+1)[k].indexOf(i);
        selected=selected===i?-1:i;
        sync();run(false);
      };
    } else if (slug==="opening") {
      const row=Engine.opening(2,0);
      const old=Engine.squares(Array(50).fill(false),true).reference;
      last=3;
      const changes=row.A.assignment;
      const lines=[
        "In both markets P2 has R3. In every one of the old alternatives P2 gets R1. Only P2’s ranking of R0 and R1 differs.",
        `Admit P2 + R0. P2 moves from R${old[2]} to R${changes[2]}, and P99 moves from R${old[99]} to R${changes[99]} in both markets.`,
        "The dashed line is the alternative, not a new opening. Does P2 prefer R1 to the new partner R0?",
        `A: P2 says no. B: everyone says yes. Same assignment, a difference of ${fmt(row.B.count-row.A.count)} unanimous alternatives.`
      ];
      const labels=["Start","Open","Compare","Count"];
      const steps=["2⁴⁹ each","P2 + R0","R1 or R0?","0 vs 2⁴⁹"];
      jump=()=>[...variants.children].forEach((b,i)=>b.setAttribute("aria-pressed",i===k));
      choose(labels.map((l,i)=>[l,i]),k,seek);
      narrative=()=>({status:steps[k],description:lines[k]});
      duration=()=>[2900,1750,2700,2000][k];
      render=(k,t)=>Motion.twins(s,k,t);
    } else if (slug==="budgets") {
      last=33; k=reduced.matches?30:28;
      const presets=[["39",29],["40",30],["42",32]];
      choose(presets,null,seek);
      jump=()=>[...variants.children].forEach((b,i)=>b.setAttribute("aria-pressed",k===presets[i][1]));
      duration=()=>k>=28?1550:470;
      render=(k,t)=>{
        const diagram=Math.max(40,Math.min(84,s.h*.24));
        const plotHeight=s.h-diagram;
        const panel=Object.create(s);
        panel.h=plotHeight;
        Motion.bars(panel,k+10,t);
        s.ctx.save();s.ctx.translate(0,plotHeight);
        panel.h=diagram;Motion.groups(panel,k+10);
        s.ctx.restore();
      };
      narrative=()=>{
        const m=k+10,[v,cap]=Motion.budgets[m];
        const description=m<40 ?
          "With nine per side, a 4 + 5 split is feasible. Bars show the exact gap. The dashed line allows underspending." :
          m<42 ? "The 4 + 5 split no longer fits. A 6 + 3 split gives 12. Under a cap, spending only 39 still gives 20." :
          "The exact gap is now zero. With a cap you can still choose just 39 forbidden pairs and reach 20.";
        return {status:`${m} pairs · ${v} exact / ${cap} cap`,description};
      };
      hit=x=>seek(Math.floor((x-32)*34/(s.w-47)));
    } else if (slug==="cascade") {
      let data;
      function size(n) {
        data=Replay.cascade(n);
        last=data.events.length+1;
        choose([4,8,12].map(i=>[`${i} × ${i}`,i]),n,v=>{size(v);seek(0);});
      }
      size(8);
      narrative=()=>{
        const n=data.n;
        if (k===0) return {status:"1 blocker",description:"All pairs are diagonal. Only P0 and R1 prefer each other. Admit them, then restart deferred acceptance from scratch."};
        if (k===last) return {status:`${data.market.after.blockers.length} blockers`,description:"Every couple has changed. The red lines are pairs who would both rather switch, including forbidden pairs."};
        const e=data.events[k-1];
        const status=`Proposal ${k} / ${last-1}`;
        let description=`P${e.p} proposes to R${e.r}.`;
        if (e.evicted!==-1) description+=` R${e.r} lets P${e.evicted} go. P${e.evicted} must try the next eligible partner.`;
        else if (k===last-1) description+=" R0 was free. The new matching is complete.";
        else description+=" R"+e.r+" holds the proposal. P0 goes last in the initial queue.";
        return {status,description};
      };
      duration=()=>k===0?2200:k<data.n?610:k===last?2200:1300;
      render=(k,t)=>Motion.chain(s,data,Math.min(k,last-1),t,false,k===last);
    } else if (slug==="squares") {
      let after=true,bits=Array(50).fill(false),focus=0;
      last=50;
      function stage(value) {
        after=value;
        choose([["Before",false],["After opening",true]],after,v=>{stage(v);sync();run(false);});
      }
      stage(true);
      jump=()=>{bits=bits.map((_,i)=>i<k);focus=Math.max(0,k-1);};
      render=(k,t)=>Motion.grid(s,bits,focus,t);
      duration=()=>380;
      narrative=()=>{
        const row=Engine.squares(bits,after);
        const i=2*focus, a=row.assignment;
        return {status:`${row.improved} / 200 prefer it`,
          description:`Square ${focus+1}: P${i} + R${a[i]}, P${i+1} + R${a[i+1]}. ${row.blockers} blockers in 10,000 pairs. Tap any square to flip its partners.`};
      };
      hit=(x,y)=>{
        const cols=s.w/s.h<1.2?5:10;
        focus=clamp(Math.floor(x/s.w*cols),0,cols-1)+cols*clamp(Math.floor(y/s.h*(50/cols)),0,50/cols-1);
        bits[focus]=!bits[focus];sync();run(false);
      };
    }

    function toggle() {
      if (!playing && k===last) seek(0,true); else run(!playing);
    }
    const step=delta=>seek(k+delta);
    button("rewind","restart");button("stepNext","next");button("stepBack","previous");
    byId("stepNext").onclick=()=>step(1);byId("stepBack").onclick=()=>step(-1);
    byId("rewind").onclick=()=>seek(0,true);byId("toggle").onclick=toggle;
    timeline.oninput=()=>seek(+timeline.value);
    canvas.style.cursor=hit?"crosshair":"pointer";
    canvas.onclick=e=>{
      const r=canvas.getBoundingClientRect();
      if (hit) hit(e.clientX-r.left,e.clientY-r.top); else toggle();
    };
    function key(e) {
      if (byId("reading").open || e.ctrlKey || e.metaKey || e.altKey ||
          e.target.matches("input,select,textarea") || (e.code==="Space" && e.target.matches("button,a"))) return;
      const act={ArrowLeft:()=>step(-1),ArrowRight:()=>step(1),Home:()=>seek(0),End:()=>seek(last),Space:toggle}[e.code];
      if (act) {e.preventDefault();act();}
    }
    const observer=new ResizeObserver(()=>{s.resize();paint();});
    observer.observe(canvas);
    window.addEventListener("keydown",key);
    const hold=()=>run(false);
    byId("reading").addEventListener("focusin",hold);
    // Populate the caption before sizing the first frame.
    jump(k);sync();s.resize();run(playing);
    return ()=>{
      if (stop) stop();
      observer.disconnect();
      canvas.onclick=null;
      window.removeEventListener("keydown",key);
      byId("reading").removeEventListener("focusin",hold);
    };
  }

  return { icon,button,gallery,mount };
})();
