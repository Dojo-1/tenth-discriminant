"use strict";
function heckeFrames412(){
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
  return roots.map((_,k)=>{let a=[];for(let u=0;2*u<=k;u++)a.push(...roots[k-2*u]);return a});
 }
 function matrix(F,labels,d,S){let h=F.length,A=Array.from({length:h},()=>Array(h).fill(0));
  for(let j=0;j<h;j++)for(let P of S){let label=productClass(d,F[j],P),i=labels.get(label);check(i!==undefined,"actual class product label");A[i][j]++}
  return A
 }
 const mul=(A,B)=>A.map(row=>B[0].map((_,j)=>row.reduce((s,x,k)=>s+x*B[k][j],0)));
 const eq=(A,B)=>A.every((row,i)=>row.every((v,j)=>v===B[i][j]));
 const tr=A=>A[0].map((_,j)=>A.map(r=>r[j]));
 const sub=(A,B,k)=>A.map((row,i)=>row.map((v,j)=>v-k*B[i][j]));
 const primes=[2,3,5,7,11],counts={fields:0,classRepresentatives:0,primeFields:0,split:0,inert:0,ramified:0,shells:0,recurrenceMatrices:0,recurrenceEntries:0,commutators:0,genusEigenvectors:0,genusComponents:0,permutedOperators:0};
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
  counts.genusComponents+=g;
  let Hs=[];
  for(let p of primes){
   let ch=chi(-d,p),S=shells(d,p,3);
   counts.primeFields++;counts[ch===1?"split":ch===0?"ramified":"inert"]++;
   for(let k=0;k<=3;k++){let expect=ch===1?k+1:ch===0?1:k%2===0?1:0;check(S[k].length===expect,"prime shell norm multiplicity");counts.shells++}
   const M=S.map(s=>matrix(F,labels,d,s));let I=M[0];
   check(I.every((r,i)=>r.every((v,j)=>v===(i===j?1:0))),"identity norm one");
   check(eq(M[1],tr(M[1])),"Hecke self-adjoint");
   for(let k=2;k<=3;k++){check(eq(M[k],sub(mul(M[1],M[k-1]),M[k-2],ch)),"Euler recurrence");counts.recurrenceMatrices++;counts.recurrenceEntries+=h*h}
   for(let H of Hs){check(eq(mul(H,M[1]),mul(M[1],H)),"commuting class-group shifts");counts.commutators++}
   Hs.push(M[1]);
   for(let j=0;j<genusVectors.length;j++){let v=genusVectors[j],u=factorPairs[j],eig=chi(u[0],p)+chi(u[1],p);check(M[1].every((r,i)=>r.reduce((a,x,k)=>a+x*v[k],0)===eig*v[i]),"genus character eigenvalue");counts.genusEigenvectors++}
   // Relabel independently: cyclic shift and orientation reversal, with
   // exact conjugacy of the actual product maps (not a spectral proxy).
   let perm=Array.from({length:h},(_,i)=>(h-1-i+(p%h))%h);
   let G=perm.map(i=>perm.map(j=>M[1][i][j]));
   let Fp=perm.map(i=>F[i]),Lp=new Map(Fp.map((x,i)=>[x.label,i]));
   check(eq(G,matrix(Fp,Lp,d,S[1])),"class frame covariance");
   counts.permutedOperators++;
  }
 }
 return{scope:"bounded exact ideal-product HNF and integer Hecke matrices; full reduced-form representatives used in this validation only; Euler/genus identities classical, not Lean proof",dMax:1000,primes,maxPower:3,counts,products};
}
console.log(JSON.stringify(heckeFrames412(),null,2));
