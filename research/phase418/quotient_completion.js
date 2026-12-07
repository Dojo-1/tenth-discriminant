"use strict";
function quotientCompletion418(){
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

 const NORM_CAPS=[8,16,32];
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
 return{scope:"actual subgroup orbit completion; matched local product counts after shared setup, exact rational occupation mass and conditional class bound; full reduced forms only for validation; no new analytic zero exclusion or Lean proof",LIMIT,PRIMES,CAP,STEPS,NORM_CAPS,counts,strata,examples,products};
}
console.log(JSON.stringify(quotientCompletion418(),null,2));
