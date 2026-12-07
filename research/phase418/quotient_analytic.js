"use strict";
function makeDirected418(){
 // All accepted lower bounds use fixed-point directed integer arithmetic.
 const P=10n**14n, S=7, E=1, N=64, Hs=[1,2,5,10,20,50,100];
 const check=(v,m)=>{if(!v)throw Error(m)};
 const max=(a,b)=>a>b?a:b,min=(a,b)=>a<b?a:b;
 function fd(a,b){check(b>0n,"denominator");return a>=0n?a/b:-((-a+b-1n)/b)}
 function cd(a,b){return -fd(-a,b)}
 function ml(a,b){return fd(a*b,P)}function mh(a,b){return cd(a*b,P)}
 function isqrt(x){check(x>=0n,"sqrt");if(x<2n)return x;let a=1n<<BigInt(Math.ceil(x.toString(2).length/2));while(true){let b=(a+x/a)/2n;if(b>=a)return a;a=b}}
 const pc=new Map();
 function power(n,d,k){n=BigInt(n);d=BigInt(d);check(n>0n&&d>0n,"positive power");if(k===0)return [P,P];if(k<0){[n,d]=[d,n];k=-k}
 let key=[n,d,k].join("/");if(pc.has(key))return pc.get(key);
 let q=16;while(k%2===0&&q%2===0){k/=2;q/=2}
 let a=n**BigInt(k)*P**BigInt(q),b=d**BigInt(k),z=a/b;
 for(let t=q;t>1;t/=2)z=isqrt(z);
 check(z**BigInt(q)*b<=a&&(z+1n)**BigInt(q)*b>a,"power bracket");
 let v=[z,z+1n];pc.set(key,v);return v;
 }
 const gcdn=(a,b)=>{a=Math.abs(a);b=Math.abs(b);while(b)[a,b]=[b,a%b];return a};
 const mod=(a,p)=>((a%p)+p)%p;
 const fcache=new Map();
 function factors(n){if(fcache.has(n))return fcache.get(n);let m=n,out=[];for(let p=2;p*p<=m;p++){let k=0;while(m%p===0){k++;m/=p}if(k)out.push([p,k])}if(m>1)out.push([m,1]);fcache.set(n,out);return out}
 const squarefree=n=>factors(n).every(([p,k])=>k===1);
 function fundamental(D){return D!==0&&D!==1&&((mod(D,4)===1&&squarefree(Math.abs(D)))||(D%4===0&&[2,3].includes(mod(D/4,4))&&squarefree(Math.abs(D/4))))}
 function primeChi(D,p){if(p===2)return D%2===0?0:[1,7].includes(mod(D,8))?1:-1;let a=mod(D,p);if(!a)return 0;let b=1,e=(p-1)/2;while(e){if(e%2)b=b*a%p;a=a*a%p;e=Math.floor(e/2)}return b===1?1:-1}
 function chi(D,n){return factors(n).reduce((a,[p,k])=>a*primeChi(D,p)**k,1)}
 function formCount(d){let h=0;for(let a=1;3*a*a<=d;a++)for(let b=-a;b<=a;b++){let c=(b*b+d)/(4*a);if(Number.isInteger(c)&&a<=c&&gcdn(gcdn(a,b),c)===1&&!((Math.abs(b)===a||a===c)&&b<0))h++}return h}
 function genus(d){let D=-d,blocks=factors(d).filter(([p])=>p!==2).map(([p])=>p%4===1?p:-p);let ev=D/blocks.reduce((a,b)=>a*b,1);check([1,-4,8,-8].includes(ev),"prime discriminant block");if(ev!==1)blocks.push(ev);
 let fs=[];for(let mask=1;mask<(1<<blocks.length)-1;mask++){let u=blocks.reduce((a,b,j)=>mask&(1<<j)?a*b:a,1);if(u>1)fs.push([u,D/u])}
 const g=1<<Math.max(0,blocks.length-1);check(fs.length===g-1,"genus factor count");
 let sigs=[];for(let mask=0;mask<g;mask++){let bits=blocks.slice(0,-1).map((_,j)=>mask&(1<<j)?-1:1);bits.push(bits.reduce((a,b)=>a*b,1));sigs.push(fs.map(([u])=>blocks.reduce((a,b,j)=>u%Math.abs(b)===0?a*bits[j]:a,1)))}
 const key=v=>v.join(",");
 return {g,fs,sigs};
 }
 const Mlist=[1,4,16,64],raySum=new Map();
 for(const M of Mlist){let sum=0n;for(let m=1;m<=M;m++)sum+=power(m,1,-28)[0];raySum.set(M,sum)}
 let zeta=0n;for(let n=1;n<=128;n++)zeta+=power(n,1,-28)[0];zeta+=fd(4n*power(129,1,-12)[0],3n);
 const normPow=Array.from({length:N+1},(_,n)=>n?power(n,1,-14)[0]:0n);
 const normSqrt=Array.from({length:N+1},(_,n)=>n?power(n,1,-8)[1]:0n);
 const grids=[];for(let k=0;k<=18;k++){let den=2n**BigInt(k);grids.push({k,Ts:power(1,den,14)[1],Te:power(den,1,2)[1],Tr:power(1,den,6)[1]})}


 function prepare(d){
 const G=genus(d),pref=cd(22n*power(d,1,-7)[1],7n),nullCost=cd(64n*pref,7n),root=power(d,4,4)[1],isq=power(d,1,-8)[1];
 // Phase404-matched single-class lower: its finite optimized and full-ray estimates.
 const single=normPow.map((ray,n)=>{if(!n)return -nullCost;let best=-nullCost;
 for(const M of Mlist)best=max(best,ml(ray,raySum.get(M))-mh(nullCost,power(1+2*M,1,2)[1]));
 const a=cd(176n*isq,7n),b=power(BigInt(d)*100000n,4n*314159n*BigInt(n),2)[1],c=cd(4n*P,3n)+cd(2n*BigInt(n)*isq,7n);
 return max(best,ml(ray,zeta)-mh(mh(a,b),c));
 });
 return {...G,nullCost,weights:single.map(x=>x+nullCost)};
 }

 const lcache=new Map();
 function lInterval(D,N0=512){
 if(lcache.has(D))return lcache.get(D);let q=Math.abs(D),period=Array.from({length:q},(_,i)=>chi(D,i+1)),A=0,mu=0;
 for(const v of period){mu+=A;A+=v}check(A===0,"nonprincipal period");
 let B=0,C=0;A=0;for(const v of period){B+=q*A-mu;C=Math.max(C,Math.abs(B));A+=v}check(B===0,"centered periodic primitive");
 let N=q*Math.ceil(N0/q),lo=0n,hi=0n;for(let n=1;n<=N;n++){let c=period[(n-1)%q];if(c){let [a,b]=power(n,1,-14);if(c===1){lo+=a;hi+=b}else{lo-=b;hi-=a}}}
 let [a,b]=power(N,1,-14);let tl=fd(BigInt(mu)*(mu>=0?a:b),BigInt(q)),tu=cd(BigInt(mu)*(mu>=0?b:a),BigInt(q));
 let err=cd(7n*BigInt(C)*power(N,1,-30)[1],8n*BigInt(q));
 let v=[lo+tl-err,hi+tu+err];lcache.set(D,v);return v;
 }
 function times([a,b],[c,d]){let v=[a*c,a*d,b*c,b*d];return [fd(v.reduce(min),P),cd(v.reduce(max),P)]}
 function envelope(G,ell,moments){
 const base=ell.reduce((a,b)=>a+b,0n);
 const residual=moments.map(([lo,hi],j)=>{let shift=ell.reduce((a,b,k)=>a+b*BigInt(G.sigs[k][j]),0n);return [lo-shift,hi-shift]});
 let single=0n;for(const [lo,hi] of residual)single=max(single,max(lo,-hi));
 let joint=single;for(const row of G.sigs){let v=row.reduce((a,c,j)=>a+(c===1?-residual[j][1]:residual[j][0]),0n);joint=max(joint,v)}
 return [base,base+joint];
 }
 // Independent direct eta/Dirichlet global interval for bounded actual-field controls.
 let etaLo=0n,etaHi=0n;for(let n=1;n<=2048;n++){let [a,b]=power(n,1,-14);if(n%2){etaLo+=a;etaHi+=b}else{etaLo-=b;etaHi-=a}}etaHi+=power(2049,1,-14)[1];
 let [p2lo,p2hi]=power(2,1,2);check(p2lo>P,"eta denominator");
 const zetaS=[fd(-etaHi*P,p2lo-P),cd(-etaLo*P,p2hi-P)];

 return {P,prepare,interval:d=>times(zetaS,lInterval(-d)),moments:G=>G.fs.map(([u,v])=>times(lInterval(u),lInterval(v))),envelope};
}
function quotientAnalytic418(){
 const check=(v,m)=>{if(!v)throw Error(m)};
 const abs=a=>a<0n?-a:a;
 function gcd(a,b){a=abs(a);b=abs(b);while(b)[a,b]=[b,a%b];return a}
 const mod=(a,b)=>((a%b)+b)%b;
 function egcd(a,b){if(b===0n)return[abs(a),a<0n?-1n:1n,0n];let[g,s,t]=egcd(b,a%b);return[g,t,s-(a/b)*t]}
 function ngcd(a,b){a=Math.abs(a);b=Math.abs(b);while(b)[a,b]=[b,a%b];return a}
 function factors(n){let out=[];for(let p=2;p*p<=n;p++){let k=0;while(n%p===0){n/=p;k++}if(k)out.push([p,k])}if(n>1)out.push([n,1]);return out}
 const sf=n=>factors(n).every(([p,k])=>k===1);
 const fundamental=d=>d%4===3&&sf(d)||d%4===0&&[1,2].includes(d/4%4)&&sf(d/4);
 const md=(a,b)=>((a%b)+b)%b;
 function chi(D,p){if(p===2)return D%2===0?0:[1,7].includes(md(D,8))?1:-1;let a=md(D,p);if(!a)return 0;let b=1,e=(p-1)/2;while(e){if(e%2)b=b*a%p;a=a*a%p;e=Math.floor(e/2)}return b===1?1:-1}
 function reduced(a,b,c){while(true){let k=Math.floor((a-b)/(2*a));c+=k*b+k*k*a;b+=2*k*a;if(a>c){[a,b,c]=[c,-b,a];continue}if(a===c&&b<0)b=-b;return[a,b,c].join(",")}}
 function rootLabel(d,n,r){let e=d%2,b=md(2*r-e+n-1,2*n)-n+1,c=(b*b+d)/(4*n);check(Number.isInteger(c)&&ngcd(ngcd(n,b),c)===1,"primitive root label");return reduced(n,b,c)}
 function forms(d){let e=d%2,out=[];for(let a=1;3*a*a<=d;a++)for(let b=-a;b<=a;b++){let c=(b*b+d)/(4*a);if(Number.isInteger(c)&&a<=c&&ngcd(ngcd(a,b),c)===1&&!((Math.abs(b)===a||a===c)&&b<0))out.push({n:a,r:md((e+b)/2,a),label:[a,b,c].join(",")})}return out}
 let products=0;
 function productClass(d,I,J){
  let e=BigInt(d%2),c=(BigInt(d)+e)/4n,n=BigInt(I.n),m=BigInt(J.n),r=BigInt(I.r),s=BigInt(J.r);
  let V=[[n*m,0n],[-n*s,n],[-m*r,m],[r*s-c,e-r-s]],idx=0n;
  for(let i=0;i<4;i++)for(let j=0;j<i;j++)idx=gcd(idx,V[i][0]*V[j][1]-V[i][1]*V[j][0]);
  check(idx===n*m,"ideal product index");
  let x=0n,y=0n;
  for(let [a,b] of V){if(b===0n)continue;let [g,u,v]=egcd(y,b);x=u*x+v*a;y=g}
  check(y>0n&&idx%y===0n,"HNF vertical");
  let a=idx/y,b=mod(x,a),q=gcd(gcd(a,b),y);
  check(y/q===1n,"primitive quadratic ideal vertical content");
  let nn=a/q,rr=mod(-b/q,nn);
  check(nn*q*q===idx,"rational content norm");
  products++;
  return rootLabel(d,Number(nn),Number(rr));
 }

 const LIMIT=5000,PRIMES=[2,3,5,7,11,13,17,19],CAP=16,STEPS=8,HS=[1,2,5,10,20,50,100];
 function rep(d,label){let [a,b,c]=label.split(",").map(Number);return{n:a,r:md((d%2+b)/2,a),label}}
 function principal(d){return rootLabel(d,1,0)}
 function rootPrime(d,p){let e=d%2,c=(d+e)/4;for(let r=0;r<p;r++)if(md(r*r-e*r+c,p)===0)return{n:p,r};throw Error("split root absent")}
 function lcm(a,b){return a/ngcd(a,b)*b}
 function rounded(lower,divisor){return Math.ceil(lower/divisor)*divisor}
 // Local form reduction only. No global class labels or class count in
 // the construction of any certificate. Both baselines receive identical
 // squared generators and the same number of local class products.
 function relative(d,gens,id){
  let subgroup=new Set([id]),lower=1,divisor=1,closedExtensions=0,exactOrders=0,overCap=0,unclosed=0,relations=[];
  let t0=products;
  for(let {p,label} of gens){
   if(subgroup.has(label))continue;
   let path=[id],cur=id,r=0;
   for(let j=1;j<=STEPS;j++){
    cur=productClass(d,rep(d,cur),rep(d,label));
    if(subgroup.has(cur)){r=j;break}
    path.push(cur);
   }
   if(!r){
    lower=Math.max(lower,subgroup.size*(STEPS+1));unclosed++;
    relations.push({p,base:subgroup.size,relativeLower:STEPS+1});
    continue;
   }
   exactOrders++;
   let size=subgroup.size*r;
   divisor=lcm(divisor,size);lower=Math.max(lower,size);
   relations.push({p,base:subgroup.size,relativeOrder:r,index:size,relation:cur});
   if(size>CAP){overCap++;continue}
   let next=new Set(subgroup);
   for(let j=1;j<path.length;j++)for(let v of subgroup){
    let u=productClass(d,rep(d,v),rep(d,path[j]));
    check(!next.has(u),"distinct cosets");next.add(u);
   }
   check(next.size===size,"exact subgroup extension");
   subgroup=next;closedExtensions++;
  }
  return{lower,divisor,bound:rounded(lower,divisor),products:products-t0,closedExtensions,exactOrders,overCap,unclosed,relations,labels:[...subgroup]};
 }

 const NORM_CAPS=[8,16,32],analytic=makeDirected418();
 function sample(d,N){
  const seen=new Set(),eps=d%2;
  for(let n=1;n<=N;n++)for(let b=-n+1;b<=n;b++){
   let c=(b*b+d)/(4*n);
   if(Number.isInteger(c)&&ngcd(ngcd(n,b),c)===1)seen.add(rootLabel(d,n,md((eps+b)/2,n)));
  }
  return [...seen].sort((a,b)=>rep(d,a).n-rep(d,b).n||a.localeCompare(b));
 }
 function genusKey(d){
  let blocks=factors(d).filter(([p])=>p!==2).map(([p])=>p%4===1?p:-p),ev=-d/blocks.reduce((a,b)=>a*b,1);
  check([1,-4,8,-8].includes(ev),"discriminant block");if(ev!==1)blocks.push(ev);
  const fs=[];for(let mask=1;mask<(1<<blocks.length)-1;mask++){let u=blocks.reduce((a,b,j)=>mask&(1<<j)?a*b:a,1);if(u>1)fs.push([u,-d/u])}
  check(fs.length===2**(blocks.length-1)-1,"genus mode count");
  const cache=new Map();
  return label=>{if(cache.has(label))return cache.get(label);
   let n=rep(d,label).n,key=fs.map(([u,v])=>factors(n).reduce((a,[p,k])=>{let ch=chi(-d,p);check(ch>=0,"primitive representative inert");let s=(chi(u,p)+chi(v,p))/(1+ch);check(Math.abs(s)===1,"genus value");return a*s**k},1)).join(",");
   cache.set(label,key);return key}
 }
 function capacity(labels,key,g,R){
  const counts=new Map();
  for(let x of labels){let k=key(x);counts.set(k,(counts.get(k)||0)+1)}
  const lower=Math.max(R.lower,...counts.values(),1);
  return g*rounded(lower,R.divisor);
 }
 function complete(d,seeds,B,id,key){
  let seen=new Set(),cosets=[],t0=products;
  for(let a of seeds){
   if(seen.has(a))continue;
   let C=[];
   for(let b of B){
    let u=b===id?a:a===id?b:productClass(d,rep(d,a),rep(d,b));
    check(!seen.has(u),"distinct cosets");check(key(u)===key(a),"principal genus subgroup preserves genus");
    seen.add(u);C.push(u);
   }
   check(C.length===B.length,"coset size");cosets.push(C);
  }
  return{seen,cosets,work:products-t0};
 }
 // Matched direct expansion over the SAME certified subgroup, retaining
 // all witnessed new classes; no hidden full class list.
 function skipClosedCosets(d,seeds,B,id){
  let marked=new Set(),work=products;
  for(let a of seeds){
   if(marked.has(a))continue;
   for(let b of B){let u=a===id?b:b===id?a:productClass(d,rep(d,b),rep(d,a));marked.add(u)}
  }
  return {seen:marked,work:products-work};
 }
 function direct(d,seeds,B,id,budget){
  let seen=new Set([...seeds,...B]),queue=[...seen],t0=products;
  outer:for(let i=0;i<queue.length;i++)for(let b of B){
   if(b===id||queue[i]===id)continue;
   if(products-t0>=budget)break outer;
   let u=productClass(d,rep(d,queue[i]),rep(d,b));
   if(!seen.has(u)){seen.add(u);queue.push(u)}
  }
  return{seen,work:products-t0};
 }
 let L=1n;for(let n=1n;n<=42n;n++)L=L*n/gcd(L,n);
 function mass(labels,d){let out=0n;for(let x of labels){let n=BigInt(rep(d,x).n);check(L%n===0n,"common weight denominator");out+=L/n}return out}
 const decimal=x=>Number(x)/Number(L);
 const counts={fields:0,setupProducts:0,subgroupClosureProducts:0,subgroupClosureChecks:0,tests:0,cosets:0,projectorVarianceChecks:0,nonzeroComplement:0,genusChecks:0,oracleLabels:0,capacityChecks:0,directProducts:0,quotientProducts:0};
 let optimizedChecks=0,optimizedProducts=0,minGap=null,analyticBest=null,positiveCases=[];
 let analyticCounts=NORM_CAPS.map(N=>({N,envelopes:0,validChecks:0,strictGain:0,rawGain:0,positive:0,full64Dominates:0,fieldsWithGain:0}));
 function analyticBound(G,labels,key,d,H,mom){
  let ell=G.sigs.map(()=>-BigInt(Math.floor(H/G.g))*G.nullCost);
  const indices=new Map(G.sigs.map((s,i)=>[s.join(","),i]));
  for(let x of labels){
   let i=indices.get(key(x)),n=rep(d,x).n;
   check(i!==undefined&&G.weights[n]>=0n,"actual genus and nonnegative directed ray weight");
   ell[i]+=G.weights[n];
  }
  return analytic.envelope(G,ell,mom);
 }
 let strata=NORM_CAPS.map(N=>({N,fields:0,arithmeticGain:0,relativeGain:0,directWins:0,quotientWins:0,massGainOverDirect:0,extraClassesOverDirect:0,baseExact:0,directExact:0,quotientExact:0,nontrivialSubgroups:0,best:null}));
 let examples=[];
 for(let d=5;d<=LIMIT;d++){
  if(!fundamental(d))continue;counts.fields++;
  const g=2**(factors(d).length-1),id=principal(d),key=genusKey(d),gens=[],t0=products;
  for(let p of PRIMES)if(chi(-d,p)===1){let P=rootPrime(d,p);gens.push({p,label:productClass(d,P,P)})}
  const R=relative(d,gens,id),B=R.labels;counts.setupProducts+=products-t0;
  // Validate materialized B is genuinely closed; counted separately
  // as audit work and never used to discover any sample classes.
  const bset=new Set(B),v0=products;
  for(let a of B)for(let b of B){check(bset.has(productClass(d,rep(d,a),rep(d,b))),"actual subgroup closure");counts.subgroupClosureChecks++}
  counts.subgroupClosureProducts+=products-v0;
  check(B.every(b=>key(b)===key(id)),"B lies in principal genus");
  let pending=[];
  for(let z of strata){
   let seeds=sample(d,z.N),base=new Set([...seeds,...B]),Q=complete(d,seeds,B,id,key),D=direct(d,seeds,B,id,Q.work);
   let O=skipClosedCosets(d,seeds,B,id);
   check(O.work===Q.work&&O.seen.size===Q.seen.size&&[...O.seen].every(x=>Q.seen.has(x)),"optimized classical coset saturation equivalent");
   optimizedChecks++;optimizedProducts+=O.work;
   check(D.work<=Q.work,"matched operation budget");
   check([...D.seen].every(x=>Q.seen.has(x)),"direct expansion contained in exact coset union");
   let baseCap=capacity(base,key,g,R),qCap=capacity(Q.seen,key,g,R),dCap=capacity(D.seen,key,g,R);
   let qMass=mass(Q.seen,d),dMass=mass(D.seen,d);
   check(qMass>=dMass&&qCap>=dCap&&dCap>=baseCap,"monotone occupation");
   counts.tests++;counts.cosets+=Q.cosets.length;counts.quotientProducts+=Q.work;counts.directProducts+=D.work;
   for(let C of Q.cosets){
    let ws=C.map(x=>L/BigInt(rep(d,x).n)),sum=ws.reduce((a,b)=>a+b,0n);
    let variance=BigInt(B.length)*ws.reduce((a,b)=>a+b*b,0n)-sum*sum,directVar=0n;
    for(let i=0;i<ws.length;i++)for(let j=0;j<i;j++)directVar+=(ws[i]-ws[j])**2n;
    check(variance===directVar&&variance>=0n,"exact quotient/complement variance");counts.projectorVarianceChecks++;
    if(variance>0n)counts.nonzeroComplement++;
    for(let x of C){check(key(x)===key(C[0]),"genus constant on coset");counts.genusChecks++}
   }
   pending.push({z,base,Q,D,baseCap,qCap,dCap,qMass,dMass});
  }
  // Full reference forms after all certificates. Used only for validation.
  const F=forms(d),h=F.length,oracle=new Set(F.map(x=>x.label));
  check(h%g===0&&(h/g)%R.divisor===0,"divisor valid");
  const G=analytic.prepare(d),mom=analytic.moments(G),global=analytic.interval(d);
  check(G.g===g,"analytic genus");
  // For d<=5000 the norm-64 reference sees all reduced classes.
  // Used only as a full-information comparison, not solver input.
  check(F.every(x=>x.n<=64),"norm-64 full-class reference");
  for(let {z,base,Q,D,baseCap,qCap,dCap} of pending){
   let C=analyticCounts.find(c=>c.N===z.N),gainField=false;
   for(let H of new Set([...HS,h])){
    if(H<qCap)continue;
    const [db,denv]=analyticBound(G,D.seen,key,d,H,mom),[qb,qenv]=analyticBound(G,Q.seen,key,d,H,mom),[fb,fenv]=analyticBound(G,oracle,key,d,H,mom);
    check(qb>=db&&qenv>=denv,"coupled one-ray monotonicity");
    check(fb>=qb&&fenv>=qenv,"full norm-64 reference dominates");
    C.full64Dominates++;C.envelopes++;
    if(qb>db)C.rawGain++;
    if(qenv>denv){C.strictGain++;gainField=true;let v={N:z.N,d,H,h,g,work:Q.work,direct:Number(denv)/Number(analytic.P),quotient:Number(qenv)/Number(analytic.P),gain:String(qenv-denv),gainDecimal:Number(qenv-denv)/Number(analytic.P)};if(!analyticBest||BigInt(v.gain)>BigInt(analyticBest.gain))analyticBest=v}
    if(qenv>0n){C.positive++;positiveCases.push({N:z.N,d,H,h,g,validHypothesis:h<=H,direct:Number(denv)/Number(analytic.P),quotient:Number(qenv)/Number(analytic.P),full:Number(fenv)/Number(analytic.P),global:[Number(global[0])/Number(analytic.P),Number(global[1])/Number(analytic.P)],newPositive:denv<=0n,capacity:qCap});}
    if(h<=H){
     check(qenv<=global[0]&&denv<=global[0]&&fenv<=global[0],"independent actual-field interval");
     C.validChecks++;let gap=global[0]-qenv;if(minGap===null||gap<minGap)minGap=gap;
    }
   }if(gainField)C.fieldsWithGain++;
  }
  for(let {z,base,Q,D,baseCap,qCap,dCap,qMass,dMass} of pending){
   for(let A of [base,Q.seen,D.seen])for(let x of A){check(oracle.has(x),"actual class reference");counts.oracleLabels++}
   for(let H of [baseCap,qCap,dCap]){check(H<=h,"class-number lower bound");counts.capacityChecks++}
   z.fields++;if(B.length>1)z.nontrivialSubgroups++;
   if(qCap>baseCap)z.arithmeticGain++;if(qCap>g*R.bound)z.relativeGain++;
   if(qCap>dCap)z.quotientWins++;if(dCap>qCap)z.directWins++;
   if(qMass>dMass)z.massGainOverDirect++;
   if(Q.seen.size>D.seen.size)z.extraClassesOverDirect++;
   if(baseCap===h)z.baseExact++;if(dCap===h)z.directExact++;if(qCap===h)z.quotientExact++;
   let e={d,h,g,B:B.length,base:baseCap,direct:dCap,quotient:qCap,work:Q.work,directWork:D.work,classes:[base.size,D.seen.size,Q.seen.size],massGain:decimal(qMass-dMass)};
   if(!z.best||qCap-dCap>z.best.quotient-z.best.direct)z.best=e;
   if(qCap>dCap&&examples.length<8)examples.push({N:z.N,...e});
  }
 }
 return{scope:"actual subgroup orbit completion; matched local product counts after shared setup, exact rational occupation mass and conditional class bound; full reduced forms only for validation; no new analytic zero exclusion or Lean proof",LIMIT,PRIMES,CAP,STEPS,NORM_CAPS,counts,strata,examples,products,optimizedChecks,optimizedProducts,analyticCounts,analyticBest,positiveCases,minActualIntervalGap:Number(minGap)/Number(analytic.P)};
}
console.log(JSON.stringify(quotientAnalytic418(),null,2));
