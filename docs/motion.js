"use strict";
// All figures use CSS pixels, with solid marks for proposers and open marks for receivers.
const Motion = (() => {
  const style=getComputedStyle(document.documentElement);
  const css=key=>style.getPropertyValue("--"+key).trim();
  const ink=css("ink"), paper=css("paper"), red=css("accent");
  const gray=css("muted"), rule=css("line"), face=css("display");
  const mix=(a,b,t)=>a+(b-a)*t;
  const ease=t=>(t=clamp(t,0,1), t*t*(3-2*t));
  const name=(role,i)=>role+String(i).replace(/\d/g,d=>"₀₁₂₃₄₅₆₇₈₉"[d]);

  class Surface {
    constructor(canvas) {
      this.canvas=canvas;
      this.ctx=canvas.getContext("2d");
      this.resize();
    }
    resize() {
      const ratio=Math.min(2,window.devicePixelRatio||1);
      const {width:w,height:h}=this.canvas.getBoundingClientRect();
      this.w=w; this.h=h;
      this.canvas.width=Math.ceil(w*ratio); this.canvas.height=Math.ceil(h*ratio);
      this.ctx.setTransform(ratio,0,0,ratio,0,0);
      this.ctx.lineCap="round";
    }
    clear() { this.ctx.clearRect(0,0,this.w,this.h); }
    label(x,y,string,color=gray,size=15,align="center",italic=false) {
      const c=this.ctx;
      c.font=`${italic?"italic ":""}${size}px ${face}`;
      c.fillStyle=color; c.textAlign=align; c.textBaseline="middle"; c.fillText(string,x,y);
    }
    dot(x,y,r,color=ink,open=false) {
      if (r<=0) return;
      const c=this.ctx;
      c.beginPath(); c.arc(x,y,r,0,Math.PI*2);
      c.fillStyle=open?paper:color; c.fill();
      if (open) {
        c.lineWidth=Math.min(r*.55,1.6);
        c.strokeStyle=color;c.stroke();
      }
    }
    line(x1,y1,x2,y2,color=rule,width=1,alpha=1) {
      const c=this.ctx;
      c.beginPath(); c.moveTo(x1,y1); c.lineTo(x2,y2);
      c.strokeStyle=color; c.lineWidth=width; c.globalAlpha=alpha; c.stroke(); c.globalAlpha=1;
    }
    // An over- or under-brace grouping consecutive partners.
    brace(a,b,y,above=true) {
      const c=this.ctx, mid=(a+b)/2, d=Math.min(5,(b-a)/5), v=above?-d:d;
      c.beginPath();c.moveTo(a,y);
      c.quadraticCurveTo(a,y+v,a+d,y+v);c.lineTo(mid-d,y+v);
      c.quadraticCurveTo(mid,y+v,mid,y+2*v);
      c.quadraticCurveTo(mid,y+v,mid+d,y+v);c.lineTo(b-d,y+v);
      c.quadraticCurveTo(b,y+v,b,y);
      c.lineWidth=1;c.strokeStyle=gray;c.stroke();
    }
  }

  // A layer is one whole alternative. Edges from different layers are disjoint.
  const layerCache=new Map();
  function weave(s,n,d,focus,phase,mini=false,person=-1) {
    const cacheKey=n*100+d;
    if (!layerCache.has(cacheKey)) layerCache.set(cacheKey,Replay.layers(n,d));
    const {w,h,ctx:c}=s, layers=layerCache.get(cacheKey), split=d+2;
    const inset=mini?18:14, step=(w-2*inset)/n;
    const x=i=>inset+step*(i+.5), m=layers[focus];
    const ids=!mini && n<=24 && step>24 && h>170;
    const labelled=ids || person>=0;
    const top=Math.min(h*.32,labelled?74:mini?42:56);
    const bottom=h-Math.min(h*.23,mini?36:labelled?39:23);
    const r=Math.min(mini?3.8:5.2,step*.24);
    const lift=labelled?Math.min(30,top*.4):12;
    const divider=x(split)-step/2;
    const verbose=!mini && (split-.3)*step>138;
    for (const [i,count] of [[0,split],[split,n-split]]) {
      const a=x(i)-step*.35, b=x(i+count-1)+step*.35;
      if (b-a>12) s.brace(a,b,top-lift);
      if (b-a>10) s.label((a+b)/2,Math.max(9,top-lift-21),
        verbose?`${count} on each side`:count,ink,mini?15:16);
    }
    c.setLineDash([2,5]); s.line(divider,top-3,divider,bottom+3); c.setLineDash([]);
    // Draw the other alternatives in a single, light impression.
    if (person<0) {
      for (let k=0;k<d;k++) {
        if (k===focus) continue;
        c.beginPath();
        for (let i=0;i<n;i++) {
          c.moveTo(x(i),top);c.lineTo(x(layers[k][i]),bottom);
        }
        c.strokeStyle=gray; c.lineWidth=.85;
        c.globalAlpha=Math.min(.34,1.45/d); c.stroke(); c.globalAlpha=1;
      }
    }
    const trace=person<0?split:person;
    for (let i=0;i<n;i++) {
      if (i!==trace) s.line(x(i),top,x(m[i]),bottom,ink,n===100?1:mini?1.25:1.65,person<0 ? .9 : .2);
    }
    const a=x(trace), b=x(m[trace]);
    s.line(a,top,b,bottom,paper,mini?3:4.3);
    s.line(a,top,b,bottom,red,mini?1.8:2.3);
    if (phase>0 && phase<1) s.dot(mix(a,b,phase),mix(top,bottom,phase),mini?3:4.5,red);
    for (let i=0;i<n;i++) {
      const color=i===trace?red:person<0?ink:rule;
      for (const [j,y,role] of [[i,top,"P"],[m[i],bottom,"R"]]) {
        const receiver=role==="R";
        s.dot(x(j),y,r,color,receiver);
        if (ids || person===i) {
          s.label(clamp(x(j),16,w-16),y+(receiver?20:-16),name(role,j),color,step>35?18:14,"center",true);
        }
      }
    }
    if (!labelled) {
      s.label(6,top,"P",ink,15,"center",true);s.label(6,bottom,"R",ink,15,"center",true);
    }
    if (mini) s.label(w/2,bottom+23,`24 on each side, matching ${focus+1} of ${d}`,gray,15,"center",true);
  }

  // R1 is the comparison partner, not an intermediate assignment during the exchange.
  function twins(s,frame,t,mini=false) {
    const {w,h,ctx:c}=s;
    const vertical=!mini && w<620 && h>320;
    const bw=vertical?w:w/2, bh=vertical?h/2:h;
    const p=frame===1?ease(t):Number(frame>=2);
    if (vertical) s.line(8,bh,w-8,bh); else s.line(bw,10,bw,h-10);
    const small=bw<255, tight=mini || bh<205;
    const font=small?14:tight?16:Math.min(24,Math.round(bw/23+6));
    const radius=small?3.4:tight?4.2:5.5;
    for (let i=0;i<2;i++) {
      const ox=vertical?0:i*bw, oy=vertical?i*bh:0, mid=ox+bw*.5;
      const x=ox+Math.max(small?36:50,bw*.205), X=ox+bw-(x-ox);
      const y=oy+bh*.305, Y=oy+bh*.68, z=(y+Y)/2;
      const market=i?"B":"A", order=i?"R₁ ≻ R₀":"R₀ ≻ R₁";
      const head=oy+bh*.105;
      if (tight) {
        s.label(mid,head,`${small?market:"Market "+market}.   P₂ :  ${order}`,ink,font+1,"center",true);
      } else {
        s.label(mid,oy+bh*.077,"Market "+market,ink,font+4);
        s.label(mid,oy+bh*.18,"P₂ :  "+order,red,font,"center",true);
      }
      if (p>0) {
        s.line(x,y,X,Y,ink,tight?1.6:2.2,p);s.line(x,Y,X,y,ink,tight?1.25:1.7,p);
      }
      if (p<1) {
        s.line(x,y,X,y,ink,1.6,1-p);s.line(x,Y,X,Y,ink,1.6,1-p);
      }
      if (frame>=2) {
        c.setLineDash([5,4]);s.line(x,y,X,z,red,tight?1.5:2);c.setLineDash([]);
      }
      for (const [u,v,id] of [[x,y,"P₂"],[x,Y,"P₉₉"],[X,y,"R₃"],[X,Y,"R₀"],[X,z,"R₁"]]) {
        const color=v===z?(frame>=2?red:gray):ink;
        s.dot(u,v,radius,color,u===X);
        s.label(u+(u===x?-1:1)*(radius+5),v,id,color,font,u===x?"right":"left",true);
      }
      const msg=["2⁴⁹ alternatives","Admit P₂ and R₀","Compare R₁",i?"2⁴⁹ survive":"0 survive"][frame];
      s.label(mid,oy+Math.min(bh*.89,bh-font*.85),msg,frame===3?red:gray,font+(frame===3?3:0),"center",frame!==3);
    }
  }
const budgets=Array.from({length:44},(_,m)=>[Number(Bounds.gap(9,m)),Number(Bounds.gap(9,m,true))]);
  function bars(s,m,t,mini=false) {
    const {w,h,ctx:c}=s;
    const left=mini?24:32, right=w-(mini?10:15);
    const top=mini?24:32, base=h-(mini?27:35);
    const step=(right-left)/34, x=j=>left+(j-9.5)*step, y=v=>base-(base-top)*v/20;
    const width=Math.min(step*.79,35), size=mini?13:16;
    for (const v of [0,5,10,15,20]) {
      const level=y(v);
      s.line(left,level,right,level,v===0?ink:rule,.85,v ? .58 : 1);
      if (!mini || v%10===0) s.label(left-7,level,v,gray,size,"right");
    }
    s.line(left,top-4,left,base,ink,.9);

    // Clip a single set of engraved diagonals to the exact-budget bars.
    c.save();c.beginPath();
    for (let j=10;j<=43;j++) {
      const height=base-y(budgets[j][0]);
      c.rect(x(j)-width/2,base-height,width,height);
    }
    c.clip();
    c.beginPath();
    for (let i=left-h;i<right;i+=mini?4:6) {
      c.moveTo(i,base);c.lineTo(i+h,base-h);
    }
    c.strokeStyle=gray;c.lineWidth=.8;c.stroke();
    c.fillStyle=red;c.fillRect(x(m)-width/2,top,width,base-top);
    c.restore();
    for (let j=10;j<=43;j++) {
      const level=y(budgets[j][0]);
      const a=x(j)-width/2, b=x(j)+width/2;
      c.beginPath();c.moveTo(a,base);c.lineTo(a,level);c.lineTo(b,level);c.lineTo(b,base);
      c.strokeStyle=j===m?red:gray;c.lineWidth=.85;c.stroke();
      if (j===m || (j%5===0 && Math.abs(j-m)*step>size*1.65)) {
        s.label(x(j),base+(mini?16:20),j,j===m?red:gray,size);
      }
    }
    // The running maximum is defined at every displayed budget, including zeroes.
    c.beginPath();c.moveTo(left,y(budgets[10][1]));
    for (let j=10;j<=43;j++) {
      const level=y(budgets[j][1]);
      c.lineTo(x(j)-step/2,level);c.lineTo(x(j)+step/2,level);
    }
    c.setLineDash([5,4]);c.strokeStyle=red;c.lineWidth=1.8;c.stroke();c.setLineDash([]);
    const [v,cap]=budgets[m];
    if (cap>v) {
      s.line(x(m),y(v),x(m),y(cap),red,1);
      s.dot(x(m),y(cap),3.6,red,true);
    }
    const tag=clamp(x(m),15,w-14);
    c.fillStyle=paper;c.fillRect(tag-11,y(v)-size*1.48,22,size*1.14);
    s.label(tag,y(v)-size*.87,v,red,size+1);
    s.dot(x(m),y(v),3.5+.9*Math.sin(t*Math.PI),red);
  }

  function groups(s,m) {
    const {w,h}=s;
    if (m>41) {
      s.label(w/2,h/2,"No split supports a positive gap.",gray,17,"center",true);
      return;
    }
    const split=m<40?4:6, gap=Math.min((w-12)/10,42);
    const y=h*.25, x=i=>w/2+gap*(i-4+(i<split?-.36:.36));
    for (let i=0;i<9;i++) s.dot(x(i),y,Math.min(gap*.2,h*.1),i<split?ink:red);
    for (const [start,end] of [[0,split],[split,9]]) {
      const a=x(start), b=x(end-1);
      if (h>=52) s.brace(a-gap*.28,b+gap*.28,y+12,false);
      s.label((a+b)/2,Math.min(h-8,y+35),end-start,ink,16);
    }
  }

  // At h=2n only the diagonal and forward shift are allowed after the opening.
  // Show the resulting orders alongside the held proposals, best partner first.
  function chain(s,model,k,t,mini=false,showBlocks=false) {
    const {n,events,market}=model, {w,h,ctx:c}=s;
    const header=h>140?Math.min(40,h*.16):0, step=(h-header-8)/n;
    const y=i=>header+step*(i+.5);
    const size=Math.min(mini?16:22, Math.max(12,Math.min(Math.floor(w/23),step*.77)));
    const lists=step>12 && w>size*(n>10?23:21);
    const x=lists?Math.max(size*(n>10?7.1:6.2),w*.245):Math.max(38,w*.12), X=w-x;
    const radius=Math.min(step*.21,mini?3.1:5.6);
    const event=events[k-1], arr=event?event.held:market.before.assignment;
    if (header) {
      const headerSize=Math.min(size,header*.65);
      if (lists) {
        s.label(x-radius-7,header*.42,"Proposers",gray,headerSize,"right",true);
        s.label(X+radius+7,header*.42,"Receivers",gray,headerSize,"left",true);
      }
      const title=showBlocks?"Blocking pairs":k?"Held proposals":"Before opening";
      if (X-x>headerSize*7) s.label(w/2,header*.42,title,ink,headerSize);
      s.line(2,header*.86,w-2,header*.86);
    }
    for (let i=0;i<n;i++) s.line(x,y(i),X,y(i),rule,.9,.65);
    if (k===0) {
      c.setLineDash([6,4]);s.line(x,y(0),X,y(1),red,1.8);c.setLineDash([]);
    }
    if (showBlocks) {
      for (const [i,j] of market.after.blockers) s.line(x,y(i),X,y(j),red,1.1,n===12 ? .43 : .68);
    }
    if (event?.evicted>=0 && !showBlocks) {
      c.setLineDash([3,5]);
      s.line(x,y(event.evicted),X,y(event.r),red,1.3,1-.78*t);
      c.setLineDash([]);
    }
    for (let i=0;i<n;i++) {
      const j=arr[i];
      if (j<0) continue;
      const active=!showBlocks && i===event?.p;
      s.line(x,y(i),X,y(j),active?red:ink,active?2.2:mini?1.2:1.65);
      if (active && t<1) s.dot(mix(x,X,ease(t)),mix(y(i),y(j),ease(t)),radius,red);
    }
    const orders=k===0?model.ranks.before:model.ranks.after;
    for (let i=0;i<n;i++) {
      for (const role of ["P","R"]) {
        const proposer=role==="P", u=proposer?x:X;
        const active=!showBlocks && (proposer?event?.p:event?.r)===i;
        const held=proposer?arr[i]>=0:arr.includes(i);
        const color=active?red:held?ink:gray;
        s.dot(u,y(i),radius,held?color:rule,!proposer);
        let label=name(role,i);
        if (lists) {
          const partners=orders[role][i];
          label+=" :  "+partners.map(j=>name(proposer?"R":"P",j)).join(" ≻ ");
        }
        s.label(u+(proposer?-1:1)*(radius+7),y(i),label,color,size,proposer?"right":"left",true);
      }
    }
  }

  function grid(s,bits,selected,phase,mini=false) {
    const {w,h,ctx:c}=s;
    const cols=w/h<1.2?5:10, rows=50/cols;
    const dx=w/cols, dy=h/rows;
    const r=Math.min(4.6,dx*.066,dy*.095);
    const halfWidth=Math.min(dx*.315,dy*.46), halfHeight=Math.min(dy*.25,dx*.28);
    for (let i=0;i<50;i++) {
      const mid=dx*(i%cols+.5), y=dy*(Math.floor(i/cols)+.5);
      const x=mid-halfWidth, X=mid+halfWidth, a=y-halfHeight, b=y+halfHeight;
      const cross=bits[i], color=cross?red:ink, active=selected===i;
      if (active) {
        c.strokeStyle=red;c.lineWidth=1;
        c.strokeRect(mid-dx*.47,y-dy*.47,dx*.94,dy*.94);
      }
      for (let u=0;u<2;u++) {
        const start=u?b:a, dest=cross?(u?a:b):start;
        s.line(x,start,X,dest,color,mini?1.1:1.6);
        if (active && phase<1) s.dot(mix(x,X,phase),mix(start,dest,phase),r*.85,color);
        s.dot(x,start,r,color);s.dot(X,dest,r,color,true);
      }
    }
  }

  // Home previews use the same instances as the player. No external art.
  function preview(slug,s,time) {
    s.clear();
    const t=time/1000;
    if (slug==="frontier") {
      weave(s,24,6,Math.floor(t/1.7+3)%6,t/1.7%1,true);
    } else if (slug==="opening") {
      const u=(t+3.3)%6.8;
      const k=u<1?0:u<2?1:u<2.9?2:3;
      twins(s,k,u%1,true);
    } else if (slug==="budgets") {
      const u=t*1.1+4;
      bars(s,36+Math.floor(u)%8,u%1,true);
    } else if (slug==="cascade") {
      const u=t*1.6+4;
      chain(s,small,7+Math.floor(u)%9,u%1,true);
    } else {
      const v=t*2.5+12, current=Math.floor(v)%50;
      const bits=Array.from({length:50},(_,i)=>(i<=current)!==(Math.floor(v/50)%2===1));
      grid(s,bits,current,v%1,true);
    }
  }
  const small=Replay.cascade(8);
  return { Surface, preview, weave, twins, bars, groups, chain, grid, budgets };
})();
