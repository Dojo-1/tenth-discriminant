"use strict";
function relativeOrders417(){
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

 const LIMIT=5000,PRIMES=[2,3,5,7,11,13,17,19],CAP=64,STEPS=16,HS=[1,2,5,10,20,50,100];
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
 function individual(d,gens,id,budget){
  let t0=products,walks=gens.map(({p,label})=>({p,gen:label,cur:id,length:1,done:label===id}));
  let divisor=1,lower=1,known=0;
  while(products-t0<budget&&walks.some(w=>!w.done)){
   for(let w of walks){
    if(w.done||products-t0>=budget)continue;
    w.cur=productClass(d,rep(d,w.cur),rep(d,w.gen));
    if(w.cur===id){w.done=true;divisor=lcm(divisor,w.length);known++}
    else{w.length++;lower=Math.max(lower,w.length)}
   }
  }
  return{lower,divisor,bound:rounded(lower,divisor),products:products-t0,known};
 }
 function bfs(d,gens,id,budget){
  let t0=products,seen=new Set([id]),queue=[id],complete=true;
  const active=gens.filter(g=>g.label!==id);
  outer:for(let i=0;i<queue.length;i++)for(let g of active){
   if(products-t0>=budget){complete=false;break outer}
   let u=productClass(d,rep(d,queue[i]),rep(d,g.label));
   if(!seen.has(u)){seen.add(u);queue.push(u)}
  }
  return{lower:seen.size,divisor:complete?seen.size:1,bound:seen.size,complete,products:products-t0,labels:queue};
 }
 // An independent small norm generator test on a primitive p^j ideal:
 // alpha belongs to (p^j,theta-r) iff its coordinates evaluate to 0.
 // Check raw prime-power relations to principal class without using
 // the reduction algorithm in this verifier.
 function directPrincipal(d,n,r){
  let eps=d%2,c=(d+eps)/4;
  for(let y=1;y*y*d<=4*n;y++){
   let z=4*n-d*y*y,x=Math.floor(Math.sqrt(z));
   while((x+1)*(x+1)<=z)x++;while(x*x>z)x--;
   if(x*x!==z||md(x-eps*y,2)!==0)continue;
   for(let v of [y,-y]){let a=(x-eps*v)/2;check(a*a+eps*a*v+c*v*v===n,"independent generator norm");if(md(a+v*r,n)===0)return true}
  }
  return false;
 }
 let counts={fields:0,noNontrivialGenerators:0,generatorProducts:0,relativeProducts:0,individualProducts:0,bfsProducts:0,exactRelativeOrders:0,closedExtensions:0,overCap:0,unclosed:0,relativeBeatsIndividual:0,individualBeatsRelative:0,relativeBeatsBfs:0,bfsBeatsRelative:0,relativeBeatsBoth:0,combinedBeatsBoth:0,relativeExact:0,individualExact:0,bfsExact:0,combinedExact:0,divisibilityChecks:0,boundChecks:0,independentPrincipalChecks:0,independentPrincipalHits:0};
 let exclusions=Object.fromEntries(HS.map(H=>[H,{individual:0,bfs:0,relative:0,combined:0,relativeOnly:0}]));
 let best=null,examples=[],bands={};
 for(let d=5;d<=LIMIT;d++){
  if(!fundamental(d))continue;counts.fields++;
  let g=2**(factors(d).length-1),id=principal(d),gens=[],p0=products;
  for(let p of PRIMES)if(chi(-d,p)===1){
   let P=rootPrime(d,p),label=productClass(d,P,P);gens.push({p,label});
   // Independent direct principal check on the primitive square and
   // higher powers with norm <=4096; Hensel lift uses selected root.
   let n=p,r=P.r,j=1,cur=rootLabel(d,n,r),e=d%2,c=(d+e)/4;
   while(n<=4096){
    let hit=directPrincipal(d,n,r);check(hit===(cur===id),"direct norm generator vs local reduction");counts.independentPrincipalChecks++;if(hit)counts.independentPrincipalHits++;
    if(n*p>4096)break;
    let r2=-1;for(let t=0;t<p;t++){let u=r+t*n;if(md(u*u-e*u+c,n*p)===0){check(r2===-1,"unique split lift");r2=u}}
    check(r2>=0,"split lift");r=r2;n*=p;j++;cur=rootLabel(d,n,r);
   }
  }
  counts.generatorProducts+=products-p0;
  if(gens.every(x=>x.label===id))counts.noNontrivialGenerators++;
  const R=relative(d,gens,id),A=individual(d,gens,id,R.products),B=bfs(d,gens,id,R.products);
  check(A.products<=R.products&&B.products<=R.products,"matched local product budget");
  const C={lower:Math.max(R.lower,A.lower,B.lower),divisor:lcm(lcm(R.divisor,A.divisor),B.divisor)};C.bound=rounded(C.lower,C.divisor);
  // Only here obtain the complete independent reference class count
  // and validate the claimed cardinalities and divisibility. This uses
  // classical reduction, not independent human authorship.
  const F=forms(d),h=F.length,k=h/g,labels=new Set(F.map(x=>x.label));
  check(Number.isInteger(k),"genus order");
  for(let T of [R,A,B,C]){check(k%T.divisor===0,"certified subgroup order divisor");counts.divisibilityChecks++;check(T.bound<=k,"certified class bound");counts.boundChecks++}
  for(let T of [R,B])check(T.labels.every(x=>labels.has(x)),"all observed classes actual");
  counts.relativeProducts+=R.products;counts.individualProducts+=A.products;counts.bfsProducts+=B.products;
  counts.exactRelativeOrders+=R.exactOrders;counts.closedExtensions+=R.closedExtensions;counts.overCap+=R.overCap;counts.unclosed+=R.unclosed;
  if(R.bound>A.bound)counts.relativeBeatsIndividual++;if(A.bound>R.bound)counts.individualBeatsRelative++;
  if(R.bound>B.bound)counts.relativeBeatsBfs++;if(B.bound>R.bound)counts.bfsBeatsRelative++;
  if(R.bound>Math.max(A.bound,B.bound))counts.relativeBeatsBoth++;
  if(C.bound>Math.max(A.bound,B.bound))counts.combinedBeatsBoth++;
  if(R.bound===k)counts.relativeExact++;if(A.bound===k)counts.individualExact++;if(B.bound===k)counts.bfsExact++;if(C.bound===k)counts.combinedExact++;
  for(let H of HS){let z=exclusions[H];if(g*A.bound>H)z.individual++;if(g*B.bound>H)z.bfs++;if(g*R.bound>H)z.relative++;if(g*C.bound>H)z.combined++;if(g*R.bound>H&&g*Math.max(A.bound,B.bound)<=H)z.relativeOnly++}
  let gain=g*(R.bound-Math.max(A.bound,B.bound));
  if(gain>0){let e={d,g,h,gain,relative:g*R.bound,individual:g*A.bound,bfs:g*B.bound,combined:g*C.bound,budget:R.products,individualWork:A.products,bfsWork:B.products,relations:R.relations};if(!best||gain>best.gain)best=e;if(examples.length<5)examples.push(e)}
  let band=d<=1000?"5..1000":d<=2500?"1001..2500":"2501..5000";
  if(!bands[band])bands[band]={fields:0,relativeGain:0,combinedGain:0};
  bands[band].fields++;if(gain>0)bands[band].relativeGain++;if(C.bound>Math.max(A.bound,B.bound))bands[band].combinedGain++;
 }
 return{scope:"bounded exact local ideal-product reduction, square generators in principal genus, relative order and Lagrange divisibility; full reduced-form enumeration only for validation; not Lean proof or new h=1 endpoint",LIMIT,PRIMES,CAP,STEPS,counts,bands,exclusions,best,examples,products};
}
console.log(JSON.stringify(relativeOrders417(),null,2));
