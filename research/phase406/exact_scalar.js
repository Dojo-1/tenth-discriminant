"use strict";
// Executed exact rational scalar certificate, conditional on source bridges.
function scalar256(){
 function gcd(a,b){a=a<0n?-a:a;b=b<0n?-b:b;while(b)[a,b]=[b,a%b];return a}
 function Q(a,b=1n){a=BigInt(a);b=BigInt(b);if(!b)throw Error("zero denominator");if(b<0n){a=-a;b=-b}const g=gcd(a,b);return [a/g,b/g]}
 const add=(a,b)=>Q(a[0]*b[1]+b[0]*a[1],a[1]*b[1]),sub=(a,b)=>add(a,[-b[0],b[1]]),mul=(a,b)=>Q(a[0]*b[0],a[1]*b[1]),div=(a,b)=>Q(a[0]*b[1],a[1]*b[0]),pow=(a,n)=>Q(a[0]**BigInt(n),a[1]**BigInt(n)),lt=(a,b)=>a[0]*b[1]<b[0]*a[1],num=a=>Number(a[0])/Number(a[1]),str=a=>a.join("/");
 function check(ok,m){if(!ok)throw Error(m)}
 function logUnit(x,N=24){const z=div(sub(x,Q(1)),add(x,Q(1)));let lo=Q(0);for(let k=0;k<N;k++)lo=add(lo,div(mul(Q(2),pow(z,2*k+1)),Q(2*k+1)));const rem=div(mul(Q(2),pow(z,2*N+1)),mul(Q(2*N+1),sub(Q(1),pow(z,2))));return [lo,add(lo,rem)]}
 function logBounds(x){let k=0;while(!lt(x,Q(2))){x=div(x,Q(2));k++}check(!lt(x,Q(1)),"positive log range");const a=logUnit(x),b=logUnit(Q(2));return [add(a[0],mul(Q(k),b[0])),add(a[1],mul(Q(k),b[1]))]}
 function logLo(x){const l=logBounds(Q(x))[0];return Q(l[0]*1000000n/l[1],1000000)}
 const a=Q(405001,1000000),rho=Q(81,200),t=256n,D=t**4n,R=D/4n,S=D/100n,k=Q(63999,1000);
 const delta=Q(1n+t*t,2n*t**3n),cap=add(add(mul(Q(22,7),pow(a,2)),div(mul(Q(2),a),Q(t))),add(div(mul(Q(2),a),Q(t**3n)),Q(1,D)));
 check(lt(delta,Q(1954,1000000)),"cell debt");
 const area=mul(Q(157,50),pow(sub(rho,Q(1954,1000000)),2));check(lt(Q(51,100),area),"strict count");
 const capRatio=div(sub(Q(1,100),Q(99,100n*D)),Q(519,1000));
 check(lt(cap,Q(519,1000)),"count majorant");check(lt(Q(1,52),capRatio),"slot ratio");
 check(R>=100000000n&&S>=500000n&&t**3n>=1000000n,"dimension guards");
 check(lt(Q(3),mul(sub(Q(t),mul(Q(4),k)),Q(t**3n))),"uniform floor radius guard");
 check(lt(div(a,k),Q(633,100000)),"radius ratio");
 check(lt(Q(4),mul(div(k,Q(1000000)),Q(t*t))),"log/R guard");
 check(lt(mul(Q(2,25),add(Q(633,100000),Q(1,1000000))),Q(51,100000)),"endpoint");
 check(lt(Q(16895455,625000n*D),Q(1,100000))&&lt(Q(42,R),Q(1,1000000)),"row debts");
 check(lt(Q(90386,100000),logBounds(div(Q(1),a))[0]),"log radius");
 const U=Q(106958,100000),upperConstant=add(mul(Q(24,25),Q(90386,100000)),Q(201883,1000000));check(lt(U,upperConstant),"upper");
 function rowGap(logt){return add(add(add(mul(Q(199997,1000000),mul(Q(4),logt)),Q(-57103,10000)),U),add(add(Q(693147,4000000),Q(4659,625000)),add(Q(6931,1000000),sub(Q(873747,250000000),Q(11,1000000)))))}
 const ps=[2,3,5,7,11,13,17,19,23,29,31,37,41];let gain=Q(0),odd=Q(0),unfolded=Q(0);const detail=[];
 for(const p of ps){const lb=logLo(p);let q=Q(0);for(let j=2;j<=6;j++)q=add(q,Q(1,BigInt(p)**BigInt(j)));check(!lt(Q(1,2),q),"uniform five-floor debt");const factor=sub(div(q,Q(52)),Q(11,100000000));check(lt(Q(0),factor),"positive factor");const v=mul(factor,lb);gain=add(gain,v);if(p!==2)odd=add(odd,v);unfolded=add(unfolded,mul(sub(div(q,Q(104)),Q(11,100000000)),lb));detail.push({p,logLower:str(lb),gain:num(v)})}
 const old=rowGap(logLo(256)),gap=add(old,gain),gap255=add(rowGap(logLo(255)),gain);
 check(lt(Q(0),gap),"positive candidate");check(lt(add(old,odd),Q(0)),"without binary column gain");check(lt(add(old,unfolded),Q(0)),"without fold");check(lt(gap255,Q(0)),"255 negative lower certificate");
 let floorChecks=0;for(const p of ps)for(const C of [1,2,5,17])for(let n=1;n<=64;n++){let q=Q(0);for(let j=2;j<=6;j++)q=add(q,Q(1,BigInt(p)**BigInt(j)));let I=0n;for(let i=0;i<n;i++)for(let j=2;j<=6;j++)I+=BigInt(Math.floor(i/(C*p**j)));let rhs=sub(mul(q,Q(BigInt(n)*(BigInt(n)-1n),2n*BigInt(C))),Q(5*n));check(!lt(Q(I),rhs),"five-floor injection bound");floorChecks++}
 return {scope:"conditional scalar; not a Lean theorem or actual-field return",D:String(D),area:str(area),areaDec:num(area),capDec:num(cap),upperConstant:str(upperConstant),old:str(old),oldDecimal:num(old),gain:str(gain),gainDecimal:num(gain),binaryGain:num(sub(gain,odd)),gap:str(gap),gapDecimal:num(gap),negative255:num(gap255),negativeOddOnly:num(add(old,odd)),negativeUnfolded:num(add(old,unfolded)),floorChecks,detail};
}
console.log(JSON.stringify(scalar256(),null,2));
