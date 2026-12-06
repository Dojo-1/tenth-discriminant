"use strict";
function sampledClassMellin411(){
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
 let buckets=new Map(sigs.map(s=>[key(s),[]]));check(buckets.size===g,"distinct genus signatures");
 for(let n=1;n<=N;n++){let mult=1,sign=fs.map(()=>1);for(const [p,k] of factors(n)){let ch=primeChi(D,p);if(ch<0||(ch===0&&k>1)){mult=0;break}mult*=1+ch;for(let j=0;j<fs.length;j++){let [u,v]=fs[j],sg=(primeChi(u,p)+primeChi(v,p))/(1+ch);check(Math.abs(sg)===1,"prime genus sign");sign[j]*=sg**k}}
 if(mult){let row=buckets.get(key(sign));check(row!==undefined,"genus bucket");row.push([n,mult])}}
 const lists=sigs.map(s=>buckets.get(key(s)));
 // Each bucket's prefix of primitive norms has distinct classes under strict short product.
 const prefixes=lists.map(list=>{let ns=list.flatMap(([n,k])=>Array(k).fill(n)),i=Math.min(1,ns.length);while(i<ns.length&&4*ns[i-1]*ns[i]<d)i++;return ns.slice(0,i)});
 let capacity=g*Math.max(1,...prefixes.map(x=>x.length));for(const [p,k] of factors(1)){} // no class oracle
 for(let p=2;p<=N;p++)if(factors(p).length===1&&factors(p)[0][0]===p&&primeChi(D,p)===1){let e=fs.every(([u,v])=>primeChi(u,p)===1)?1:2,r=0,a=1;while(4*a<d){a*=p;r++}capacity=Math.max(capacity,g*Math.ceil(r/e))}
 return {g,fs,sigs,lists,prefixes,capacity};
 }
 const Mlist=[1,4,16,64],raySum=new Map();
 for(const M of Mlist){let sum=0n;for(let m=1;m<=M;m++)sum+=power(m,1,-28)[0];raySum.set(M,sum)}
 let zeta=0n;for(let n=1;n<=128;n++)zeta+=power(n,1,-28)[0];zeta+=fd(4n*power(129,1,-12)[0],3n);
 const normPow=Array.from({length:N+1},(_,n)=>n?power(n,1,-14)[0]:0n);
 const normSqrt=Array.from({length:N+1},(_,n)=>n?power(n,1,-8)[1]:0n);
 const grids=[];for(let k=0;k<=18;k++){let den=2n**BigInt(k);grids.push({k,Ts:power(1,den,14)[1],Te:power(den,1,2)[1],Tr:power(1,den,6)[1]})}

 // Norm obstruction, matched on exactly the old primitive norm domain.
 function represented(d,m){
  for(let y=1;y*y*d<=4*m;y++){
   let t=4*m-d*y*y,x=Math.floor(Math.sqrt(t));
   while((x+1)*(x+1)<=t)x++;while(x*x>t)x--;
   if(x*x===t&&mod(x-d*y,2)===0)return true;
  }
  return false;
 }
 check(represented(20,5)&&represented(20,6)&&!represented(20,7),"boundary and above-bound controls");
 let visitsTotal=0,searches=0,capped=0,selectionChecks=0;
 function clique(d,list,base,weights){
  let nodes=list.map(([n,k])=>({n,k:represented(d,n*n)?1:k}));
  let edge=nodes.map((a,i)=>nodes.map((b,j)=>i!==j&&!represented(d,a.n*b.n)));
  let value=ns=>ns.reduce((s,n)=>s+weights[n],0n);
  let best=base.slice(),score=value(best),count=best.length,visits=0,truncated=false;
  let w=i=>weights[nodes[i].n]*BigInt(nodes[i].k);
  function improve(s,c){return s>score||(s===score&&c>count)}
  function update(sel,s,c){if(improve(s,c)){score=s;count=c;best=sel.flatMap(i=>Array(nodes[i].k).fill(nodes[i].n)).sort((a,b)=>a-b)}}
  function upper(V){
   let cols=[];
   for(let i of V){
    let k=cols.findIndex(c=>c.v.every(j=>!edge[i][j]));
    if(k<0)cols.push({v:[i],w:w(i),c:nodes[i].k});
    else{let c=cols[k];c.v.push(i);c.w=max(c.w,w(i));c.c=Math.max(c.c,nodes[i].k)}
   }
   return[cols.reduce((s,c)=>s+c.w,0n),cols.reduce((s,c)=>s+c.c,0)];
  }
  let order=nodes.map((_,i)=>i).sort((a,b)=>w(a)>w(b)?-1:w(a)<w(b)?1:nodes[a].n-nodes[b].n);
  for(let o=0;o<Math.min(8,order.length);o++){
   let sel=[],s=0n,c=0;for(let i of order.slice(o).concat(order.slice(0,o)))if(sel.every(j=>edge[i][j])){sel.push(i);s+=w(i);c+=nodes[i].k}update(sel,s,c);
  }
  function dfs(V,sel,s,c){
   if(visits>=4000){truncated=true;return}visits++;update(sel,s,c);if(!V.length)return;
   let[u,v]=upper(V);if(!improve(s+u,c+v))return;
   let i=V[0],R=V.slice(1);dfs(R.filter(j=>edge[i][j]),sel.concat(i),s+w(i),c+nodes[i].k);dfs(R,sel,s,c);
  }
  dfs(order,[],0n,0);visitsTotal+=visits;searches++;if(truncated)capped++;
  check(score>=value(base),"baseline retained");
  for(let i=0;i<best.length;i++)for(let j=0;j<i;j++)check(!represented(d,best[i]*best[j]),"witnessed clique");
  return{ns:best,score,count,exact:!truncated};
 }
 function reduceForm(a,b,c){while(true){let k=Math.floor((a-b)/(2*a));c+=k*b+k*k*a;b+=2*k*a;if(a>c){[a,b,c]=[c,-b,a];continue}if(a===c&&b<0)b=-b;return[a,b,c].join(",")}}
 function rootClasses(d,n){let out=[];for(let b=-n+1;b<=n;b++){let c=(b*b+d)/(4*n);if(Number.isInteger(c)&&gcdn(gcdn(n,b),c)===1)out.push(reduceForm(n,b,c))}return out}
 function verifySelection(d,ns){let groups=new Map(),used=[];for(let n of ns)groups.set(n,(groups.get(n)||0)+1);for(let[n,k]of groups){let ref=rootClasses(d,n);check(ref.length>=k,"primitive multiplicity");used.push(...ref.slice(0,k))}check(new Set(used).size===used.length,"independent class collision");selectionChecks++}


 // Exact membership in I*conj(J), using the index-n*m product lattice.
 // All integer coordinates below are bounded on d<=1000 and n,m<=64.
 let idealPairs=0,normCandidates=0,latticeChecks=0,oraclePairs=0,partitionChecks=0,representedButDifferent=0,equalPairs=0;
 const det2=(u,v)=>u[0]*v[1]-u[1]*v[0];
 function rootIdeals(d,n){
  const eps=mod(d,2),out=[];
  for(let b=-n+1;b<=n;b++){
   let c=(b*b+d)/(4*n);
   if(Number.isInteger(c)&&gcdn(gcdn(n,b),c)===1){
    const r=(eps+b)/2;check(Number.isInteger(r),"integral root");
    let r0=mod(r,n),c0=(eps*eps+d)/4;
    check(mod(r0*r0-eps*r0+c0,n)===0,"root identity");
    out.push({n,r:r0,b,c});
   }
  }
  check(new Set(out.map(x=>x.r)).size===out.length,"unique ideal root");
  return out;
 }
 function alphaNorms(d,m,cache){
  if(cache.has(m))return cache.get(m);
  const eps=mod(d,2),out=[];
  for(let y=1;y*y*d<=4*m;y++){
   let t=4*m-d*y*y,x=Math.floor(Math.sqrt(t));
   while((x+1)*(x+1)<=t)x++;while(x*x>t)x--;
   if(x*x!==t||mod(x-eps*y,2)!==0)continue;
   for(let v of [y,-y]){
    const a=(x-eps*v)/2,c0=(eps*eps+d)/4;
    check(Number.isInteger(a)&&a*a+eps*a*v+c0*v*v===m,"exact norm candidate");
    out.push([a,v]);
   }
  }
  cache.set(m,out);return out;
 }
 function sameSampleClass(d,I,J,cache){
  const n=I.n,m=J.n,k=n*m,eps=mod(d,2),c=(eps*eps+d)/4;
  if(n===m&&I.r===J.r)return true;
  let cand=alphaNorms(d,k,cache);idealPairs++;
  if(!cand.length)return false;
  const r=I.r,s=mod(eps-J.r,m);
  const gens=[[k,0],[-n*s,n],[-m*r,m],[r*s-c,eps-r-s]];
  let index=0;
  for(let i=0;i<gens.length;i++)for(let j=0;j<i;j++)index=gcdn(index,det2(gens[i],gens[j]));
  check(index===k,"actual product lattice index");
  for(let alpha of cand){
   normCandidates++;latticeChecks++;
   if(gens.every(v=>det2(v,alpha)%k===0)){equalPairs++;return true}
  }
  representedButDifferent++;return false;
 }
 function partitionSample(d,list,cache){
  const nodes=[];
  for(const [n,k] of list){let I=rootIdeals(d,n);check(I.length===k,"primitive norm multiplicity");nodes.push(...I)}
  const parent=nodes.map((_,i)=>i);
  function root(i){while(parent[i]!==i){parent[i]=parent[parent[i]];i=parent[i]}return i}
  function union(i,j){let a=root(i),b=root(j);if(a!==b)parent[b]=a}
  // The verifier stores its independent form labels outside the relation.
  const oracle=nodes.map(I=>reduceForm(I.n,I.b,I.c)),pairs=[];
  for(let i=0;i<nodes.length;i++)for(let j=0;j<i;j++){
   let same=sameSampleClass(d,nodes[i],nodes[j],cache);
   check(same===(oracle[i]===oracle[j]),"principal lattice versus reduced class");
   oraclePairs++;pairs.push([i,j,same]);if(same)union(i,j)
  }
  for(const[i,j,same]of pairs)check(same===(root(i)===root(j)),"equivalence transitivity");
  let groups=new Map();
  for(let i=0;i<nodes.length;i++){let k=root(i);if(!groups.has(k))groups.set(k,[]);groups.get(k).push(nodes[i].n)}
  const classes=[...groups.values()];check(classes.length===new Set(oracle).size,"sampled class partition");partitionChecks++;
  return classes;
 }

 function prepare(d){
 const G=genus(d),pref=cd(22n*power(d,1,-7)[1],7n),nullCost=cd(64n*pref,7n),root=power(d,4,4)[1],isq=power(d,1,-8)[1];
 // Phase404-matched single-class lower: its finite optimized and full-ray estimates.
 const single=normPow.map((ray,n)=>{if(!n)return -nullCost;let best=-nullCost;
 for(const M of Mlist)best=max(best,ml(ray,raySum.get(M))-mh(nullCost,power(1+2*M,1,2)[1]));
 const a=cd(176n*isq,7n),b=power(BigInt(d)*100000n,4n*314159n*BigInt(n),2)[1],c=cd(4n*P,3n)+cd(2n*BigInt(n)*isq,7n);
 return max(best,ml(ray,zeta)-mh(mh(a,b),c));
 });
 // For each T, choose zero, a finite segment, or a full ray independently
 // for every primitive ideal. Its class need not be known.
 const schedules=grids.map(({k,Ts,Te,Tr})=>{
 const base=mh(pref,cd(8n*Ts,7n)+8n*Te);
 const fullCoef=mh(mh(pref,root),cd(8n*Tr,3n));
 const costs=Mlist.map(M=>mh(pref,cd(16n*BigInt(M)*Ts,7n)));
 const gains=normPow.map((ray,n)=>{if(!n)return 0n;let best=0n;for(let j=0;j<Mlist.length;j++)best=max(best,ml(ray,raySum.get(Mlist[j]))-costs[j]);best=max(best,ml(ray,zeta)-mh(fullCoef,normSqrt[n]));return best});
 const bucket=G.lists.map(list=>list.reduce((a,[n,k])=>a+BigInt(k)*gains[n],0n));
 return {k,base,bucket,gains};
 });
 const weights=single.map(x=>x+nullCost),ones=weights.map(()=>1n);
 check(weights.every(x=>x>=0n),"nonnegative ray gain");
 const graph=G.lists.map((list,j)=>clique(d,list,G.prefixes[j],weights));
 const countGraph=G.lists.map((list,j)=>clique(d,list,G.prefixes[j],ones));
 for(let x of [...graph,...countGraph])verifySelection(d,x.ns);
 const graphCapacity=Math.max(G.capacity,G.g*Math.max(1,...graph.map(x=>x.count),...countGraph.map(x=>x.count)));
 const cache=new Map(),sample=G.lists.map(list=>partitionSample(d,list,cache));
 const exactCapacity=Math.max(graphCapacity,G.g*Math.max(1,...sample.map(x=>x.length)));
 const oneRay=sample.map(classes=>classes.map(ns=>ns.reduce((b,n)=>max(b,single[n]),-nullCost)));
 const allRays=sample.map((classes,j)=>classes.map((ns,i)=>schedules.reduce((b,t)=>max(b,ns.reduce((s,n)=>s+t.gains[n],-t.base)),oneRay[j][i])));
 check(sample.every((classes,j)=>classes.length>=graph[j].count&&classes.length>=countGraph[j].count),"sample partition dominates graph capacity");
 return {...G,pref,nullCost,single,schedules,weights,graph,countGraph,graphCapacity,sample,exactCapacity,oneRay,allRays};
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
 const counts={fields:0,oldPacking:0,graphPacking:0,exactPacking:0,envelopes:0,valid:0,capacityGain:0,oneRayGain:0,multiRayGain:0,totalGain:0,positive:0,globalIntervalChecks:0,fieldsWithGain:0};
 let best=null,bestMulti=null,minGap=null,fieldsWithPartitionGain=0,fieldsWithRayClockGain=0;
 function receipt(x){return x?{...x,gain:String(x.gain),old:String(x.old),bound:String(x.bound),gainDecimal:Number(x.gain)/Number(P),oldDecimal:Number(x.old)/Number(P),boundDecimal:Number(x.bound)/Number(P)}:null}
 for(let d=5;d<=1000;d++){if(!fundamental(-d))continue;
 const G=prepare(d),h=formCount(d),mom=G.fs.map(([u,v])=>times(lInterval(u),lInterval(v)));
 check(h%G.g===0&&h>=G.exactCapacity&&G.exactCapacity>=G.graphCapacity&&G.graphCapacity>=G.capacity,"independent capacity validation");
 counts.fields++;if(G.exactCapacity>G.graphCapacity)counts.capacityGain++;
 const global=times(zetaS,lInterval(-d));let fieldGain=false,partitionGain=false,clockGain=false;
 for(const H of new Set([...Hs,h])){
 if(H<G.capacity){counts.oldPacking++;check(h>H,"old packing contradiction");continue}
 if(H<G.graphCapacity){counts.graphPacking++;check(h>H,"graph packing contradiction");continue}
 if(H<G.exactCapacity){counts.exactPacking++;check(h>H,"exact sampled packing contradiction");continue}
 let m=BigInt(Math.floor(H/G.g));check(m>=1n,"class bound");
 const baseline=G.prefixes.map(ns=>-m*G.nullCost+ns.reduce((a,n)=>a+G.weights[n],0n));
 const multi=G.lists.map((_,j)=>G.schedules.reduce((b,c)=>max(b,c.bucket[j]-m*c.base),-m*G.nullCost));
 const graph=G.graph.map(x=>-m*G.nullCost+x.score);
 const oldMixed=baseline.map((x,j)=>max(x,max(multi[j],graph[j])));
 const one=G.oneRay.map(v=>-m*G.nullCost+v.reduce((a,b)=>a+b+G.nullCost,0n));
 const full=G.allRays.map(v=>-m*G.nullCost+v.reduce((a,b)=>a+b+G.nullCost,0n));
 check(one.every((x,j)=>x>=graph[j]),"actual distinct sampled class one-ray dominance");
 check(full.every((x,j)=>x>=one[j]),"multiray class clock dominance");
 const mixedOne=oldMixed.map((x,j)=>max(x,one[j])),mixedFull=mixedOne.map((x,j)=>max(x,full[j]));
 const [,old]=envelope(G,oldMixed,mom),[,oneBound]=envelope(G,mixedOne,mom),[,bound]=envelope(G,mixedFull,mom);
 check(bound>=oneBound&&oneBound>=old,"matched spectral monotonicity");
 counts.envelopes++;
 if(oneBound>old){counts.oneRayGain++;partitionGain=true}
 if(bound>oneBound){counts.multiRayGain++;clockGain=true}
 if(bound>old){counts.totalGain++;fieldGain=true}
 if(bound>0n)counts.positive++;
 const v={d,H,h,g:G.g,gain:bound-old,old,bound,sampleCounts:G.sample.map(x=>x.length),norms:G.sample};
 if(best===null||v.gain>best.gain)best=v;
 const v2={...v,gain:bound-oneBound,old:oneBound};
 if(bestMulti===null||v2.gain>bestMulti.gain)bestMulti=v2;
 if(h<=H){counts.valid++;check(bound<=global[0],"independent actual-field interval");counts.globalIntervalChecks++;let gap=global[0]-bound;if(minGap===null||gap<minGap)minGap=gap;}
 }if(fieldGain)counts.fieldsWithGain++;if(partitionGain)fieldsWithPartitionGain++;if(clockGain)fieldsWithRayClockGain++;
 }
 return{scope:"exact sampled ideal-class equivalence via principal norm and product-lattice membership; reduced forms used only in independent validation; directed analytic intervals; no global class-group enumeration in certificate; classical ideal/genus/analytic bridges external",fixedPointScale:String(P),normCap:N,counts,searches,capped,visitsTotal,selectionChecks,idealPairs,normCandidates,latticeChecks,oraclePairs,partitionChecks,representedButDifferent,equalPairs,fieldsWithPartitionGain,fieldsWithRayClockGain,best:receipt(best),bestMulti:receipt(bestMulti),minActualIntervalGap:Number(minGap)/Number(P)};
}
console.log(JSON.stringify(sampledClassMellin411(),null,2));
