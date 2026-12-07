// Exact rational Phase429 guard instrument.
function runGuards429(){
 const gcd=(a,b)=>{if(a<0n)a=-a;while(b)[a,b]=[b,a%b];return a};
 const Q=(a,b=1n)=>{a=BigInt(a);b=BigInt(b);if(!b)throw Error("zero denominator");if(b<0n){a=-a;b=-b}const g=gcd(a,b);return[a/g,b/g]};
 const add=(a,b)=>Q(a[0]*b[1]+b[0]*a[1],a[1]*b[1]),neg=a=>[-a[0],a[1]],sub=(a,b)=>add(a,neg(b)),mul=(a,b)=>Q(a[0]*b[0],a[1]*b[1]),div=(a,b)=>Q(a[0]*b[1],a[1]*b[0]),lt=(a,b)=>a[0]*b[1]<b[0]*a[1],gt=(a,b)=>lt(b,a),S=a=>a[0]+"/"+a[1],num=a=>Number(a[0])/Number(a[1]);
 const one=Q(1),zero=Q(0),half=Q(1,2),piLo=Q(314159,100000),piHi=Q(22,7),M=16;
 let A=zero;
 for(let m=1;m<=M;m++)A=add(A,Q(1,m*m));
 // e^(7/10)>2, so log 2<7/10.
 let term=one,expo=one;for(let j=1;j<=4;j++){term=div(mul(term,Q(7,10)),Q(j));expo=add(expo,term)}
 if(!gt(expo,Q(2)))throw Error("log guard");
 function sqrtFloor(n){let a=1n,b=n+1n;while(b-a>1n){let m=(a+b)/2n;if(m*m<=n)a=m;else b=m}if(!(a*a<=n&&(a+1n)*(a+1n)>n))throw Error("sqrt");return a}
 function guard(c,Hmax,k){
  const Y=2n**BigInt(k),y=Q(Y),u=div(c,mul(Q(2),y)),D=mul(u,Q(Hmax)),ell=Q(7*k,10),E=mul(D,ell);
  if(!lt(D,half)||!lt(E,one))return null;
  const L=mul(mul(div(mul(c,piLo),Q(6)),sub(one,D)),sub(one,E));
  const B=div(mul(u,add(ell,div(one,sub(half,D)))),sub(one,E));
  const comp=sub(sub(L,one),B);
  const oldAllDebt=div(c,mul(mul(Q(2),Q(sqrtFloor(Y))),sub(half,D)));
  const all=sub(sub(L,one),oldAllDebt);
  let finite=null;
  if(!gt(div(mul(Q(M*M),piHi),y),one)){
   const inner=sub(mul(A,sub(one,add(E,D))),div(mul(Q(M),piHi),y));
   if(gt(inner,zero))finite=sub(mul(mul(div(c,piHi),sub(one,D)),inner),one);
  }
  return {D,E,L,B,oldAllDebt,comp,all,finite,d:(4n*Y*Y).toString()};
 }
 const arms=["finite","all","comp"],rows=[];
 for(const H of [1,10,100])for(const c of [Q(2),Q(39,20),Q(193,100),Q(191,100)]){
  let first={};for(const arm of arms){let prev=null;for(let k=4;k<=32;k++){
   let x=guard(c,H,k);let z=x?.[arm];
   if(z&&gt(z,zero)){first[arm]={k,d:x.d,margin:S(z),decimal:num(z),previous:prev};break}
   prev={k,d:x?.d??null,margin:z?S(z):null};
  }if(!first[arm])first[arm]=null}
  const x=guard(c,H,15),at={};for(const a of arms)at[a]=x?.[a]?{margin:S(x[a]),decimal:num(x[a]),pass:gt(x[a],zero)}:null;
  rows.push({Hmax:H,c:S(c),first,at2pow32:at});
 }
 // Check compensation never weakens the matched all-ray guard when its debt is smaller.
 let debtChecks=0,strict=0;
 for(const H of [1,10,100])for(const c of [Q(2),Q(39,20),Q(193,100),Q(191,100)])for(let k=4;k<=32;k++){
  const g=guard(c,H,k);if(!g)continue;
  if(lt(g.B,g.oldAllDebt)){if(!gt(g.comp,g.all))throw Error("debt identity");strict++}debtChecks++;
 }
 const x=guard(Q(2),100,15);
 if(!gt(x.comp,zero)||gt(x.finite,zero))throw Error("matched main control");
 return {scope:"Exact rational sufficient guards conditional on classical theta identity; no numerical zero or exclusion claim",log2Proof:S(expo),A16:S(A),rows,debtChecks,strictCompensationDebtChecks:strict,main:{c:"2/1",Hmax:100,dFloor:x.d,deltaUpper:S(x.D),logDebtUpper:S(x.E),positiveTermLower:S(x.L),compensatedDebtUpper:S(x.B),margin:S(x.comp),marginDecimal:num(x.comp),finiteMargin:S(x.finite),allRayMargin:S(x.all)}};
}
console.log(JSON.stringify(runGuards429(),null,2));
