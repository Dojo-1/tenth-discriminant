"use strict";
function crossClock413(){
 const check=(v,m)=>{if(!v)throw Error(m)};
 function gcd(a,b){if(a<0n)a=-a;while(b)[a,b]=[b,a%b];return a}
 function Q(a,b=1n){a=BigInt(a);b=BigInt(b);if(b<0n){a=-a;b=-b}let g=gcd(a,b);return[a/g,b/g]}
 const add=(a,b)=>Q(a[0]*b[1]+b[0]*a[1],a[1]*b[1]),sub=(a,b)=>add(a,[-b[0],b[1]]),mul=(a,b)=>Q(a[0]*b[0],a[1]*b[1]),div=(a,b)=>Q(a[0]*b[1],a[1]*b[0]),lt=(a,b)=>a[0]*b[1]<b[0]*a[1],num=a=>Number((a[0]*10n**18n)/a[1])/1e18,str=a=>a.join("/");
 function atanInterval(q,N){let t=Q(0);for(let n=0;n<N;n++)t=add(t,Q(n%2?-1:1,BigInt(2*n+1)*BigInt(q)**BigInt(2*n+1)));let t1=add(t,Q(N%2?-1:1,BigInt(2*N+1)*BigInt(q)**BigInt(2*N+1)));return lt(t,t1)?[t,t1]:[t1,t]}
 let a=atanInterval(5,16),b=atanInterval(239,8),piLo=sub(mul(Q(16),a[0]),mul(Q(4),b[1])),piHi=sub(mul(Q(16),a[1]),mul(Q(4),b[0]));
 check(lt(Q(3),piLo)&&lt(piHi,Q(22,7)),"Machin pi guards");
 const zlo=div(mul(piLo,piLo),Q(6)),zhi=div(mul(piHi,piHi),Q(6));
 const limitLo=div(Q(3),mul(piHi,piHi)),limitHi=div(Q(3),mul(piLo,piLo));
 const rows=[];
 let lastWidth=null;
 for(const k of [4,8,12,16,20]){
  const X=Q(1,10n**BigInt(k)),Y=Q(1,10n**BigInt(k/2)),M=10n**BigInt(k/4);
  check(!lt(Q(1),mul(Q(M*M),X)),"finite rays inside norm scale");
  // log(10)<5/2 from Phase412 exponential guard. Monotonic x(log(1/x)+1).
  const debt=mul(div(X,Q(3)),add(Q(5*k,2),Q(1)));
  const nonrat=mul(Q(16,9),add(X,Y));
  check(lt(nonrat,Q(1)),"nonrational tail bound <1");
  const L=mul(Q(2),sub(mul(sub(zlo,Q(1,M)),sub(Q(1),debt)),mul(Q(M),X)));
  const U=add(mul(Q(2),zhi),add(mul(Q(8),Y),X));
  check(lt(Q(0),L)&&lt(U,Q(7,2)),"uniform upper and positive lower");
  let lo=div(Q(1),U),hi=div(Q(1),mul(sub(Q(1),div(X,Q(3))),L));
  if(lt(Q(1,3),hi))hi=Q(1,3);
  check(lt(Q(2,7),lo)&&lt(lo,limitLo)&&lt(limitHi,hi),"root bracket encloses asymptotic constant");
  const width=sub(hi,lo);if(lastWidth)check(lt(width,lastWidth),"contracting certified intervals");lastWidth=width;
  rows.push({k,X:str(X),M:String(M),lower:num(lo),upper:num(hi),width:num(width),lowerExact:str(lo),upperExact:str(hi)});
 }
 // A positive Hankel kernel at each scale alone does not impose
 // cross-scale consistency. Exact positive diagonal / negative minor.
 const incompatible=[[1n,2n],[2n,1n]];
 check(incompatible[0][0]>0n&&incompatible[1][1]>0n&&incompatible[0][0]*incompatible[1][1]-incompatible[0][1]**2n<0n,"cross-clock negative control");
 // Exact discrete symmetric positive measure: powers of rational exp(u)
 // evaluated on an integer clock grid, with two real class characters.
 // This only checks the algebraic Gram realization, not numerical theta.
 let tests=0,negative=0,seed=41320261206n;
 const rand=n=>{seed=(1664525n*seed+1013904223n)&0xffffffffn;return Number(seed%BigInt(n))};
 for(let trial=0;trial<100;trial++){
  let atoms=Array.from({length:6},()=>({r:BigInt(2+rand(7)),w:BigInt(1+rand(9)),class:rand(2)}));
  let basis=Array.from({length:6},(_,i)=>({clock:i%3,mode:i<3?0:1}));
  let K=basis.map(p=>basis.map(q=>atoms.reduce((s,t)=>add(s,mul(Q(t.w*((p.mode+q.mode)%2&&t.class?-1n:1n)),add(Q(t.r**BigInt(p.clock+q.clock)),Q(1,t.r**BigInt(p.clock+q.clock))))),Q(0))));
  for(let trial2=0;trial2<20;trial2++){
   let c=basis.map(()=>BigInt(rand(15)-7)),quad=Q(0);
   for(let i=0;i<c.length;i++)for(let j=0;j<c.length;j++)quad=add(quad,mul(Q(c[i]*c[j]),K[i][j]));
   let direct=Q(0);
   for(let t of atoms)for(let sign of [1,-1]){let value=Q(0);for(let i=0;i<c.length;i++){let p=basis[i],v=Q(c[i]*(p.mode&&t.class?-1n:1n));let power=Q(t.r**BigInt(p.clock));if(sign<0)power=div(Q(1),power);value=add(value,mul(v,power))}direct=add(direct,mul(Q(t.w),mul(value,value)))}
   check(quad[0]===direct[0]&&quad[1]===direct[1]&&quad[0]>=0n,"exact cross-clock Gram identity");tests++;
  }
 }
 return{scope:"exact rational constants for paper Epstein surrogate bracket; discrete positive-measure Gram controls only, no actual theta quadrature or real-zero exclusion",limit:[num(limitLo),num(limitHi)],rows,tests,negativeControl:"positive diagonal, determinant -3"};
}
console.log(JSON.stringify(crossClock413(),null,2));
