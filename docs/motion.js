"use strict";
// Coordinates in CSS pixels. The same drawing primitives power previews and replays.
const Motion = (() => {
  const ink="#eef4ff", faint="#94a2b7", track="#273142", mint="#76f3ce";
  const blue="#69c7ff", violet="#ba9dff", orange="#ff946b", red="#ff766f";
  const colors=["#52c3ff","#75d7fb","#80e9de","#8ee7c4","#bec1ff",
    "#bb9bff","#dfa3e2","#ffa0b2","#ff9473","#ff744f"];
  const hue = (i,n) => colors[Math.round(9*i/Math.max(1,n-1))];
  const mix = (a,b,t) => a+(b-a)*t;
  const ease = t => (t=clamp(t,0,1), t*t*(3-2*t));
  const tau = 2*Math.PI;
  const at = (i,n) => (i+.5)/n;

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
    label(x,y,string,color=faint,size=12,align="center",mono=true) {
      const c=this.ctx;
      c.font=mono ? `${size}px ui-monospace, Menlo, monospace` : `500 ${size}px -apple-system, BlinkMacSystemFont, sans-serif`;
      c.fillStyle=color; c.textAlign=align; c.textBaseline="middle"; c.fillText(string,x,y);
    }
    dot(x,y,r,color,light=false,alpha=1) {
      if (r<=0) return;
      const c=this.ctx;
      c.globalAlpha=alpha;
      if (light) {
        const halo=c.createRadialGradient(x,y,0,x,y,r*4);
        halo.addColorStop(0,color+"90"); halo.addColorStop(.35,color+"35");halo.addColorStop(1,color+"00");
        c.fillStyle=halo; c.fillRect(x-4*r,y-4*r,8*r,8*r);
      }
      c.fillStyle=color; c.beginPath(); c.arc(x,y,r,0,tau); c.fill(); c.globalAlpha=1;
    }
    line(x1,y1,x2,y2,color=track,width=1,alpha=1) {
      const c=this.ctx;
      c.beginPath(); c.moveTo(x1,y1); c.lineTo(x2,y2);
      c.strokeStyle=color; c.lineWidth=width; c.globalAlpha=alpha; c.stroke(); c.globalAlpha=1;
    }
    // Smooth wires with zero slope at both terminals. Horizontal or vertical.
    wire(x,y,X,Y,color,width,alpha,phase=null,vertical=false) {
      const c=this.ctx;
      c.beginPath(); c.moveTo(x,y);
      if (vertical) c.bezierCurveTo(x,mix(y,Y,1/3),X,mix(y,Y,2/3),X,Y);
      else c.bezierCurveTo(mix(x,X,1/3),y,mix(x,X,2/3),Y,X,Y);
      c.lineWidth=width; c.strokeStyle=color; c.globalAlpha=alpha; c.stroke(); c.globalAlpha=1;
      if (phase === null) return;
      const px=mix(x,X,vertical?ease(phase):phase);
      const py=mix(y,Y,vertical?phase:ease(phase));
      this.dot(px,py,Math.min(3.4,width+1.1),color,true);
      this.dot(px,py,Math.min(1.65,width*.68),ink);
    }
  }

  // A layer is one whole alternative. Edges from different layers are disjoint.
  const layerCache=new Map();
  function weave(s,n,d,focus,phase,mini=false,person=-1) {
    const cacheKey=n*100+d;
    if (!layerCache.has(cacheKey)) layerCache.set(cacheKey,Replay.layers(n,d));
    const {w,h}=s, layers=layerCache.get(cacheKey), split=d+2;
    const top=mini?h*.22:Math.min(64,h*.22), bottom=mini?h*.78:h-Math.min(41,h*.17);
    const inset=mini?10:14, step=(w-2*inset)/n;
    const x=i=>inset+step*(i+.5);
    const r=Math.min(mini?4.1:7,step*.26);
    const ids=n<=24 && step>18;
    const m=layers[focus];
    const lift=mini ? 17 : (ids || person>=0) ? 32 : 16;
    const divider=x(split)-step/2;
    for (const [i,count] of [[0,split],[split,n-split]]) {
      const a=x(i)-step*.35, b=x(i+count-1)+step*.35;
      const color=i?orange:blue;
      s.line(a,top-lift,b,top-lift,color,1,.5);
      if (b-a>14) s.label((a+b)/2,Math.max(9,top-lift-12),mini ? count : b-a>105 ? `${count} per side` : count,color,mini?10:12);
    }
    s.ctx.setLineDash([2,5]);s.line(divider,top-5,divider,bottom+6,track,1);s.ctx.setLineDash([]);
    // Batch the dim layers to keep dense, hundred-person replays responsive.
    if (person<0) {
      const c=s.ctx;
      for (let k=0;k<d;k++) {
        if (k===focus) continue;
        c.beginPath();
        for (let i=0;i<n;i++) {
          const a=x(i), b=x(layers[k][i]);
          c.moveTo(a,top);
          c.bezierCurveTo(a,mix(top,bottom,1/3),b,mix(top,bottom,2/3),b,bottom);
        }
        c.strokeStyle=hue(k,d); c.lineWidth=mini?.85:1;
        c.globalAlpha=Math.max(.055,.32/Math.sqrt(d/4)); c.stroke(); c.globalAlpha=1;
      }
    }
    const strength=n===100?1.1:mini?1.65:2.2;
    for (let i=0;i<n;i++) {
      const bright=person<0 || i===person;
      const t=(phase+.8-.54*at(i,n)+.08*Math.sin(i*.75))%1;
      s.wire(x(i),top,x(m[i]),bottom,hue(i,n),strength,bright?.92:.13,bright?t:null,true);
    }
    for (let i=0;i<n;i++) {
      const color=hue(i,n), active=person<0 || i===person;
      for (const [j,y] of [[i,top],[m[i],bottom]]) {
        s.dot(x(j),y,r,active?color:track,active&&step>10);
        if ((!mini && ids && top>49) || person===i) {
          const proposer=y===top;
          s.label(x(j),proposer?y-18:y+20,(proposer?"P":"R")+j,person===i?ink:faint,step>30?11:9);
        }
      }
    }
    if (mini) s.label(w/2,bottom+22,`24 × 24    ·    MATCHING ${focus+1}   /   ${d}`,faint,10);
  }

  // Two simultaneously observed outcomes. R1 is a comparison, not an eligible edge.
  function twins(s,frame,t,mini=false) {
    const {w,h}=s;
    const vertical=!mini && w<620 && h>320;
    const bw=vertical?w:w/2, bh=vertical?h/2:h;
    const p=frame===1?ease(t):Number(frame>=2);
    const test=frame>=2;
    const show=frame>=3;
    const flow=(t*.9+.06)%1;
    if (vertical) s.line(8,bh,w-8,bh); else s.line(bw,12,bw,h-12);
    const compact=bw<260 || bh<190;
    const font=compact?10:12;
    for (let b=0;b<2;b++) {
      const ox=vertical?0:b*bw, oy=vertical?b*bh:0, mid=ox+bw*.5;
      const x=ox+bw*(compact?.18:.17), X=ox+bw*(compact?.82:.83);
      const y=oy+bh*.30, Y=oy+bh*.66, z=(y+Y)/2;
      const radius=compact?4.2:6.3;
      const color=b?mint:red;
      const signal=blue;
      s.label(mid,oy+bh*.105,`${b?"B":"A"}    ${b?"R1 › R0":"R0 › R1"}`,ink,font+1);
      for (const v of [y,Y]) s.line(x,v,X,v,track,1);
      if (test) {
        s.ctx.setLineDash([4,5]);
        s.wire(x,y,X,z,b?mint:red,1.7,show?.82:.46,null);
        s.ctx.setLineDash([]);
      }
      s.wire(x,y,X,mix(y,Y,p),signal,compact?1.6:2.3,.98,flow);
      s.wire(x,Y,X,mix(Y,y,p),violet,compact?1.35:1.8,.8,(flow+.53)%1);
      for (const [u,v,id,c] of [[x,y,"P2",signal],[x,Y,"P99",violet],
          [X,y,"R3",p>.5?violet:signal],[X,Y,"R0",p>.5?signal:violet],[X,z,"R1",test?color:track]]) {
        s.dot(u,v,radius,c,c!==track);
        s.label(u+(u===x?-1:1)*(radius+5),v,id,c===track?faint:ink,font,u===x?"right":"left");
      }
      if (show) {
        s.label(mid,oy+bh*.885,b?"2⁴⁹ survive":"0 survive",color,compact?14:mini?18:23,"center",false);
      } else {
        const msg=frame===0?"2⁴⁹ alternatives":frame===1?"Open P2 + R0":"Compare R1";
        s.label(mid,oy+bh*.885,msg,faint,font);
      }
    }
  }

  const budgets=Array.from({length:44},(_,m)=>[Number(Bounds.gap(9,m)),Number(Bounds.gap(9,m,true))]);
  function bars(s,m,t,mini=false) {
    const {w,h,ctx:c}=s;
    const left=mini?7:32, right=w-(mini?7:15);
    const top=mini?25:28, base=h-(mini?23:36);
    const step=(right-left)/34, x=j=>left+(j-9.5)*step, y=v=>base-(base-top)*v/20;
    const width=Math.min(step*.78,35);
    for (const v of [0,5,10,15,20]) {
      s.line(left,y(v),right,y(v),track,1,.7);
      if (!mini) s.label(left-10,y(v),v,faint,11,"right");
    }
    for (let j=10;j<=43;j++) {
      const value=budgets[j][0], height=base-y(value), color=hue(j-10,34);
      const fill=c.createLinearGradient(0,base,0,y(value)-1);
      fill.addColorStop(0,color+"1f");fill.addColorStop(1,color);
      c.fillStyle=fill;c.globalAlpha=j===m?1:j<m?.75:.2;
      c.fillRect(x(j)-width/2,base-height,width,height);
      c.globalAlpha=1;
      s.line(x(j)-width/2,y(value),x(j)+width/2,y(value),j===m?ink:color,2);
      if (j===m || (j%5===0 && Math.abs(j-m)>Math.ceil(22/step))) {
        s.label(x(j),base+(mini?12:18),j,j===m?ink:faint,mini?10:12);
      }
    }
    c.setLineDash([4,4]);
    for (let j=10;j<=43;j++) {
      if (j>10) s.line(x(j)-step/2,y(budgets[j-1][1]),x(j)-step/2,y(budgets[j][1]),mint,1.7);
      s.line(x(j)-step/2,y(budgets[j][1]),x(j)+step/2,y(budgets[j][1]),mint,1.7);
    }
    c.setLineDash([]);
    const [v,cap]=budgets[m];
    s.line(x(m),base,x(m),y(cap),ink,1,.7);
    if (cap>v) s.dot(x(m),y(cap),4,mint,true);
    s.dot(x(m),y(v),4+1.4*Math.sin(t*Math.PI),ink,true);
    s.label(x(m),y(v)-15,v,ink,mini?11:13);
  }

  function groups(s,m) {
    const {w,h}=s;
    if (m>41) {
      s.label(w/2,h/2,"No split supports a positive gap",faint,13,"center",false);
      return;
    }
    const split=m<40?4:6, gap=Math.min((w-12)/10,42);
    for (let i=0;i<9;i++) {
      const first=i<split;
      const x=w/2+gap*(i-4+(first?-.36:.36));
      const r=Math.min(gap*.24,7.4);
      s.dot(x,h*.43,r,first?blue:violet,true);
    }
    for (const [start,end,color] of [[0,split,blue],[split,9,violet]]) {
      const x=w/2+gap*((end+start-1)/2-4+(start?.36:-.36));
      s.label(x,h*.43+23,end-start,color,12);
    }
  }

  // The chain replays a fresh run. Ghost lines indicate the old assignment.
  function chain(s,model,k,t,mini=false,showBlocks=false) {
    const {n,events,market}=model, {w,h}=s;
    const compact=mini || w<530;
    const margin=compact?32:Math.min(128,w*.13);
    const step=(h-12)/n;
    const y=i=>6+step*(i+.5);
    const x=margin, X=w-margin;
    const radius=Math.min(step*.22,mini?3.4:7);
    const event=events[k-1];
    const arr=event?event.held:market.before.assignment;
    for (let i=0;i<n;i++) s.line(x,y(i),X,y(i),track,1);
    if (k===0) {
      s.ctx.setLineDash([6,4]);s.wire(x,y(0),X,y(1),orange,2,1,t);s.ctx.setLineDash([]);
    }
    const ended=k===events.length;
    if (ended && showBlocks) {
      for (const [i,j] of market.after.blockers) {
        s.wire(x,y(i),X,y(j),red,1,n===12?.2:.35);
      }
    }
    if (event?.evicted>=0 && !mini && !ended) {
      const oldY=y(event.evicted);
      s.ctx.setLineDash([3,6]);
      s.line(x,oldY,X,oldY,red,1,1-.78*t);
      s.ctx.setLineDash([]);
      s.label(x+radius+10,oldY-10,"RELEASED",orange,10,"left");
    }
    for (let i=0;i<n;i++) {
      const j=arr[i];
      if (j<0) continue;
      const active=i===event?.p;
      s.wire(x,y(i),X,y(j),hue(i,n),active?2.8:mini?1.3:1.8,active?1:.7,
        active?ease(t):mini?(t+i/n)%1:null);
    }
    for (let i=0;i<n;i++) {
      const p=arr.indexOf(i), color=hue(i,n), active=event?.p===i;
      for (const [u,v,id,c] of [[x,y(i),"P"+i,arr[i]<0?orange:color],
                                [X,y(i),"R"+i,p<0?track:hue(p,n)]]) {
        const lit=(u===x && active) || (u===X && event?.r===i);
        s.dot(u,v,radius,c,lit||c!==track&&mini);
        s.label(u+(u===x?-1:1)*(radius+6),v,id,ink,mini?9:12,u===x?"right":"left");
      }
    }
  }

  function grid(s,bits,selected,phase,mini=false) {
    const {w,h}=s;
    const cols=w/h<1.2?5:10, rows=50/cols;
    const dx=w/cols, dy=h/rows;
    const r=Math.min(4.7,dx*.06,dy*.112);
    for (let i=0;i<50;i++) {
      const mid=dx*(i%cols+.5), y=dy*(Math.floor(i/cols)+.5);
      const x=mid-.34*dx, X=mid+.34*dx, a=y-.25*dy, b=y+.25*dy;
      const cross=bits[i];
      const colors=cross?[mint,blue]:[violet,orange];
      const bright=selected===i;
      if (bright && !mini) {
        s.ctx.strokeStyle="#abc9d5";s.ctx.lineWidth=1;
        s.ctx.strokeRect(mid-dx*.48,y-dy*.48,dx*.96,dy*.96);
      }
      for (let u=0;u<2;u++) {
        const start=u?b:a, dest=cross?(u?a:b):start;
        const color=colors[u];
        s.wire(x,start,X,dest,color,mini?1:1.55,bright?1:.72,bright?phase:null);
        s.dot(x,start,r,color,bright);
        s.dot(X,dest,r,color,bright);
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
      const v=Math.floor(t*5+12);
      grid(s,Array.from({length:50},(_,i)=>((i+v+Math.floor(i/10)*3)%15)<7),v%50,t*5%1,true);
    }
  }
  const small={n:8,market:Engine.cascade(8,16,0),events:Replay.chain(8)};
  return { Surface, preview, weave, twins, bars, groups, chain, grid, budgets };
})();
