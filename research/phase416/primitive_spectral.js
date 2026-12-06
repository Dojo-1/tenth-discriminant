"use strict";
function primitiveSpectral416(){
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
 function shells(d,p,maxK){
  let e=d%2,c=(d+e)/4,roots=[[{n:1,r:0}]],lift=[0],prev=1;
  for(let k=1;k<=maxK;k++){let n=prev*p,next=[];
   for(let r of lift)for(let t=0;t<p;t++){let u=r+t*prev;if(md(u*u-e*u+c,n)===0)next.push(u)}
   roots.push(next.filter(r=>{let b=2*r-e,cc=(b*b+d)/(4*n);return Number.isInteger(cc)&&ngcd(ngcd(n,b),cc)===1}).map(r=>({n,r})));
   lift=next;prev=n;
  }
  return {primitive:roots,total:roots.map((_,k)=>{let a=[];for(let u=0;2*u<=k;u++)a.push(...roots[k-2*u]);return a})};
 }
 function matrix(F,labels,d,S){let h=F.length,A=Array.from({length:h},()=>Array(h).fill(0));
  for(let j=0;j<h;j++)for(let P of S){let label=productClass(d,F[j],P),i=labels.get(label);check(i!==undefined,"actual class product label");A[i][j]++}
  return A
 }
 const mul=(A,B)=>A.map(row=>B[0].map((_,j)=>row.reduce((s,x,k)=>s+x*B[k][j],0)));
 const eq=(A,B)=>A.every((row,i)=>row.every((v,j)=>v===B[i][j]));
 const tr=A=>A[0].map((_,j)=>A.map(r=>r[j]));
 const sub=(A,B,k)=>A.map((row,i)=>row.map((v,j)=>v-k*B[i][j]));
 const add=(A,B)=>sub(A,B,-1),scale=(A,k)=>A.map(r=>r.map(x=>k*x)),zero=A=>scale(A,0);
 const primes=[2,3,5,7,11],counts={fields:0,classRepresentatives:0,primeFields:0,split:0,inert:0,ramified:0,primitiveMatrices:0,primitiveEntries:0,squareInversion:0,squareReconstruction:0,splitChebyshev:0,orientedPowerChecks:0,skewSquareChecks:0,orientedPairGluings:0,nonzeroSkew:0,nonzeroMixedSkew:0,orientationReversalChecks:0,genusEigenvectors:0,gaugeChecks:0,nonzeroWeightCommutators:0,commutatorTransportChecks:0,oneClassFields:0};
 let example=null;
 for(let d=5;d<=1000;d++){if(!fundamental(d))continue;
  const F=forms(d),h=F.length,labels=new Map(F.map((x,i)=>[x.label,i]));
  check(h===labels.size,"unique reduced forms");
  counts.fields++;counts.classRepresentatives+=h;
  let blocks=factors(d).filter(([p])=>p!==2).map(([p])=>p%4===1?p:-p),ev=-d/blocks.reduce((a,b)=>a*b,1);
  check([1,-4,8,-8].includes(ev),"prime discriminant factor");if(ev!==1)blocks.push(ev);
  const factorPairs=[];for(let mask=1;mask<(1<<blocks.length)-1;mask++){let u=blocks.reduce((v,b,i)=>mask&(1<<i)?v*b:v,1);if(u>1)factorPairs.push([u,-d/u])}
  const genusVectors=factorPairs.map(([u,v])=>F.map(I=>factors(I.n).reduce((a,[p,k])=>{let ch=chi(-d,p);check(ch>=0,"primitive representative inert");let val=(chi(u,p)+chi(v,p))/(1+ch);check(Math.abs(val)===1,"genus value");return a*val**k},1)));
  const g=1<<Math.max(0,blocks.length-1),buckets=new Map();
  check(genusVectors.length===g-1,"genus character count");
  for(let i=0;i<h;i++){let key=genusVectors.map(v=>v[i]).join(",");buckets.set(key,(buckets.get(key)||0)+1)}
  check(buckets.size===g&&[...buckets.values()].every(v=>v*g===h),"genus equal fibres");
  if(h===1)counts.oneClassFields++;
  let oriented=[];
  const W=F.map((x,i)=>F.map((_,j)=>i===j?x.n:0));
  for(let p of primes){
   let ch=chi(-d,p),S=shells(d,p,4);
   counts.primeFields++;counts[ch===1?"split":ch===0?"ramified":"inert"]++;
   const M=S.total.map(s=>matrix(F,labels,d,s)),P=S.primitive.map(s=>matrix(F,labels,d,s)),I=M[0],Z=zero(I);
   check(I.every((r,i)=>r.every((v,j)=>v===(i===j?1:0))),"identity norm one");
   for(let k=0;k<=4;k++){
    let expect=k===0?1:ch===1?2:ch===0&&k===1?1:0;
    check(S.primitive[k].length===expect,"primitive local shell multiplicity");
    check(eq(P[k],tr(P[k])),"primitive symmetric");
    counts.primitiveMatrices++;counts.primitiveEntries+=h*h;
    let recon=Z;for(let j=k;j>=0;j-=2)recon=add(recon,P[j]);
    check(eq(recon,M[k]),"square reconstruction");counts.squareReconstruction++;
    if(k>=2){check(eq(P[k],sub(M[k],M[k-2],1)),"operator square Mobius");counts.squareInversion++}
    else check(eq(P[k],M[k]),"low power identity");
    if(ch===-1&&k>0)check(eq(P[k],Z),"inert primitive annihilation");
    if(ch===0&&k>=2)check(eq(P[k],Z),"ramified higher primitive annihilation");
    for(let j=0;j<genusVectors.length;j++){
      const v=genusVectors[j],u=factorPairs[j],a=chi(u[0],p),b=chi(u[1],p);
      let eig=0;for(let t=0;t<=k;t++)eig+=a**t*b**(k-t);
      if(k>=2)for(let t=0;t<=k-2;t++)eig-=a**t*b**(k-2-t);
      check(P[k].every((r,i)=>r.reduce((s,x,j)=>s+x*v[j],0)===eig*v[i]),"primitive genus character eigenvalue");
      counts.genusEigenvectors++;
    }
   }
   if(ch===1){
    const U=matrix(F,labels,d,[S.primitive[1][0]]),V=matrix(F,labels,d,[S.primitive[1][1]]),H=P[1],J=sub(U,V,1);
    check(eq(U,tr(V))&&eq(mul(U,V),I)&&eq(H,add(U,V)),"oriented inverses");
    check(eq(mul(J,J),sub(mul(H,H),I,4)),"skew square identity");counts.skewSquareChecks++;
    if(!eq(J,Z))counts.nonzeroSkew++;
    if(h===1)check(eq(J,Z),"class one directional collapse");
    let Uk=I,Vk=I;for(let k=1;k<=4;k++){
      Uk=mul(Uk,U);Vk=mul(Vk,V);
      check(eq(P[k],add(Uk,Vk)),"primitive oriented powers");counts.orientedPowerChecks++;
      if(k>=2){const prev=k===2?scale(I,2):P[k-2];check(eq(P[k],sub(mul(H,P[k-1]),prev,1)),"Chebyshev recurrence");counts.splitChebyshev++}
    }
    const comm=sub(mul(J,W),mul(W,J),1);
    check(comm.every((r,i)=>r.every((x,j)=>x===J[i][j]*(F[j].n-F[i].n))),"typed local weight commutator");
    if(!eq(comm,Z))counts.nonzeroWeightCommutators++;
    // Two independently selected orientations define a path product.
    for(const o of oriented){
      const cross=add(mul(U,o.U),mul(V,o.V)),anti=add(mul(U,o.V),mul(V,o.U));
      check(eq(scale(cross,2),add(mul(H,o.H),mul(J,o.J))),"oriented pair gluing");
      check(eq(add(cross,anti),mul(H,o.H)),"unoriented marginal");
      check(eq(sub(cross,anti,1),mul(J,o.J)),"mixed skew section");
      counts.orientedPairGluings++;
      if(!eq(cross,anti)){
       counts.nonzeroMixedSkew++;
       if(!example)example={d,p,q:o.p,h,crossPrincipal:cross[0],antiPrincipal:anti[0],orientedRoots:[S.primitive[1][0].r,o.r]};
      }
      check(eq(scale(anti,2),sub(mul(H,o.H),mul(J,o.J),1)),"one orientation reversal");
      counts.orientationReversalChecks++;
    }
    oriented.push({U,V,H,J,p,r:S.primitive[1][0].r});
    const perm=Array.from({length:h},(_,i)=>(h-1-i+(p%h))%h),rel=A=>perm.map(i=>perm.map(j=>A[i][j]));
    const Fp=perm.map(i=>F[i]),Lp=new Map(Fp.map((x,i)=>[x.label,i]));
    const Up=matrix(Fp,Lp,d,[S.primitive[1][0]]),Vp=matrix(Fp,Lp,d,[S.primitive[1][1]]);
    check(eq(rel(J),sub(Up,Vp,1)),"skew frame covariance");
    counts.gaugeChecks++;
    check(eq(rel(comm),sub(mul(rel(J),rel(W)),mul(rel(W),rel(J)),1)),"commutator gauge covariance");
    counts.commutatorTransportChecks++;
   }
  }
 }
 return{scope:"bounded exact class-group matrices on actual ideal products; classical operator identities; full reduced forms used for validation, not a uniform class-number argument",dMax:1000,primes,maxPower:4,counts,products,example};
}
console.log(JSON.stringify(primitiveSpectral416(),null,2));
