"use strict";
function jointHeat414(){
 const MAXD=1000,N=256,S=10n**20n;
 const check=(v,m)=>{if(!v)throw Error(m)},abs=x=>x<0n?-x:x,mod=(a,b)=>((a%b)+b)%b;
 function gcd(a,b){a=Math.abs(a);b=Math.abs(b);while(b)[a,b]=[b,a%b];return a}
 function factors(n){let out=[];for(let p=2;p*p<=n;p++){let k=0;while(n%p===0){n/=p;k++}if(k)out.push([p,k])}if(n>1)out.push([n,1]);return out}
 const sf=n=>factors(n).every(([p,k])=>k===1);
 const fund=d=>d%4===3&&sf(d)||d%4===0&&[1,2].includes(d/4%4)&&sf(d/4);
 function chiPrime(D,p){if(p===2)return D%2===0?0:[1,7].includes(mod(D,8))?1:-1;let a=mod(D,p);if(!a)return 0;let b=1,e=(p-1)/2;while(e){if(e%2)b=b*a%p;a=a*a%p;e=Math.floor(e/2)}return b===1?1:-1}
 const chi=(D,n)=>factors(n).reduce((a,[p,k])=>a*chiPrime(D,p)**k,1);
 function ceil(a,b){check(a>=0n&&b>0n,"positive rational");return (a+b-1n)/b}
 const clocks=[[1,2],[2,3],[3,4],[4,5],[5,6],[6,7],[7,8],[9,10]].map(([a,b])=>{
  const A=BigInt(a),B=BigInt(b),Q=[],L=[];let u=1n,v=1n;
  for(let n=1;n<=N+1;n++){u*=A;v*=B;Q[n]=S*u/v;L[n]=S*u/(v-u)}
  const charTail=ceil(S*u*B,(B-A)*(v-u));
  const heatTail=ceil(6n*S*u*B*(BigInt(N+1)*B-BigInt(N)*A),v*(B-A)**2n);
  return{a,b,Q,L,charTail,heatTail};
 });
 function principal(d){let e=d%2,c=(d+e)/4,T=Array(N+1).fill(0);
  let Y=Math.floor(Math.sqrt(4*N/d));while((Y+1)**2*d<=4*N)Y++;while(Y*Y*d>4*N)Y--;
  const X=Math.ceil(Math.sqrt(N)+Y/2);
  for(let b=-Y;b<=Y;b++)for(let a=-X;a<=X;a++){let n=a*a+e*a*b+c*b*b;if(n>0&&n<=N)T[n]++}
  check(T.every(x=>x%2===0),"unit pairs");return T.map(x=>x/2);
 }
 function allCoeffs(d){let C=Array(N+1).fill(0),v=Array.from({length:N+1},(_,n)=>n?chi(-d,n):0);
  for(let m=1;m<=N;m++)for(let n=m;n<=N;n+=m)C[n]+=v[m];
  check(C.every(x=>x>=0),"ideal count");return C;
 }
 function classCount(d){let h=0;for(let a=1;3*a*a<=d;a++)for(let b=-a;b<=a;b++){let c=(b*b+d)/(4*a);if(Number.isInteger(c)&&a<=c&&gcd(gcd(a,b),c)===1&&!((Math.abs(b)===a||a===c)&&b<0))h++}return h}
 function orbit(d,primes,hyp){
  const gens=[[d-1,-1]];
  for(let p of primes)if(gcd(p,d)===1)gens.push([p,hyp?-1:chiPrime(-d,p)]);
  let group=Array(d).fill(-1),sign=Array(d).fill(0),known=[],reps=[];
  for(let r=1;r<d;r++)if(gcd(r,d)===1&&group[r]===-1){
   const id=known.length;known.push(r===1);reps.push(r);let queue=[r];group[r]=id;sign[r]=1;
   for(let i=0;i<queue.length;i++)for(let [g,c] of gens){
    let u=queue[i]*g%d,s=sign[queue[i]]*c;
    if(group[u]===-1){group[u]=id;sign[u]=s;queue.push(u)}
    else if(group[u]!==id||sign[u]!==s)return null;
   }
  }
  return{group,sign,known,reps};
 }
 function model(d,O){
  let unknown=O.reps.map((_,i)=>i).filter(i=>!O.known[i]);
  let cols=unknown.map(()=>Array(clocks.length).fill(0n)),known=Array(clocks.length).fill(0n),map=new Map(unknown.map((g,i)=>[g,i]));
  for(let n=1;n<=N;n++){let r=n%d,g=O.group[r];if(g<0)continue;let sign=BigInt(O.sign[r]);
   for(let j=0;j<clocks.length;j++){let v=sign*clocks[j].L[n];if(O.known[g])known[j]+=v;else cols[map.get(g)][j]+=v;}
  }
  const support=clocks.map((_,j)=>cols.reduce((a,v)=>a+abs(v[j]),0n));
  return{cols,known,support};
 }
 function target(M,C){
  let r=[],err=[];
  for(let j=0;j<clocks.length;j++){let c=clocks[j],z=0n,k=0n;
   for(let n=1;n<=N;n++){z+=BigInt(C[n])*c.Q[n];k+=BigInt(C[n])}
   check(C.every((v,n)=>v<=6*n),"target coefficient bound");
   r.push(z-M.known[j]);err.push(c.heatTail+c.charTail+k+BigInt(N));
  }
  return{r,err};
 }
 let axes=0,pairs=0,triples=0;
 function reject(M,T,maxDim=3){
  let {r,err}=T,{cols,support}=M;
  for(let i=0;i<r.length;i++){axes++;if(abs(r[i])>support[i]+err[i])return {dim:1,i}}
  if(maxDim<2)return null;
  let nonzero=cols.filter(v=>v.some(x=>x!==0n));
  for(let i=0;i<r.length;i++)for(let j=i+1;j<r.length;j++){
   let seen=new Set();
   for(let v of nonzero){let a=v[j],b=-v[i];if(a===0n&&b===0n)continue;let key=a+","+b;if(seen.has(key))continue;seen.add(key);pairs++;
    let H=abs(a)*err[i]+abs(b)*err[j];for(let w of nonzero)H+=abs(a*w[i]+b*w[j]);
    if(abs(a*r[i]+b*r[j])>H)return{dim:2,i,j,normal:[String(a),String(b)],margin:String(abs(a*r[i]+b*r[j])-H)};
   }
  }
  if(maxDim<3)return null;
  for(let i=0;i<r.length;i++)for(let j=i+1;j<r.length;j++)for(let k=j+1;k<r.length;k++){
   let V=nonzero.filter(v=>v[i]!==0n||v[j]!==0n||v[k]!==0n).slice(0,6);
   for(let l=0;l<V.length;l++)for(let m=l+1;m<V.length;m++){
    let u=V[l],v=V[m],a=u[j]*v[k]-u[k]*v[j],b=u[k]*v[i]-u[i]*v[k],c=u[i]*v[j]-u[j]*v[i];
    if(a===0n&&b===0n&&c===0n)continue;
    triples++;let H=abs(a)*err[i]+abs(b)*err[j]+abs(c)*err[k];
    for(let w of nonzero)H+=abs(a*w[i]+b*w[j]+c*w[k]);
    if(abs(a*r[i]+b*r[j]+c*r[k])>H)return{dim:3,i,j,k,normal:[String(a),String(b),String(c)],margin:String(abs(a*r[i]+b*r[j]+c*r[k])-H)};
   }
  }
  return null;
 }
 const settings=[[],[2],[2,3],[2,3,5]];
 const counts=settings.map(primes=>({primes,fields:0,valid:0,invalid:0,axis:0,pair:0,triple:0,unresolved:0,orbits:0,syntheticAxisPass:0,syntheticJointReject:0}));
 let examples=[],controls=0;
 for(let d=5;d<=MAXD;d++)if(fund(d)){
  let P=principal(d),A=allCoeffs(d),valid=P.every((v,i)=>v===A[i]),h=classCount(d);
  check(valid===(h===1),"independent reduced form count");
  for(let i=0;i<settings.length;i++){
   let C=counts[i],O=orbit(d,settings[i],false);check(O!==null,"actual character orbit");
   for(let n=1;n<d;n++)if(O.group[n]>=0)check(chi(-d,n)===O.sign[n]*chi(-d,O.reps[O.group[n]]),"actual character signed orbit");
   let M=model(d,O);C.fields++;C.orbits+=M.cols.length;
   let full=target(M,A);check(!reject(M,full),"true whole-field target false rejection");controls++;
   let T=target(M,P),result=reject(M,T);
   if(valid){C.valid++;check(!result,"valid principal target false rejection")}
   else{C.invalid++;if(!result)C.unresolved++;else if(result.dim===1)C.axis++;else if(result.dim===2){C.pair++;if(i>0||examples.length<12)examples.push({d,primes:settings[i],...result})}else{C.triple++;examples.push({d,primes:settings[i],...result})}}
   if(M.support[0]>0n&&M.support[7]>0n){
    let r=M.support.slice();r[7]=-r[7];let synthetic={r,err:clocks.map(()=>0n)};
    check(!reject(M,synthetic,1),"synthetic point in axis box");C.syntheticAxisPass++;
    let x=reject(M,synthetic,2);if(x)C.syntheticJointReject++;
   }
  }
 }
 let hypo={fields:0,ramified:0,orbitConflict:0,axis:0,pair:0,triple:0,unresolved:0};
 for(let d=5;d<=MAXD;d++)if(fund(d)){
  let primes=[2,3,5,7,11,13].filter(p=>4*p<d);hypo.fields++;
  if(primes.some(p=>gcd(p,d)>1)){check(classCount(d)>1,"ramified exclusion");hypo.ramified++;continue}
  let O=orbit(d,primes,true);
  if(!O){check(classCount(d)>1,"orbit exclusion");hypo.orbitConflict++;continue}
  let M=model(d,O),T=target(M,principal(d)),R=reject(M,T);
  if(R)check(classCount(d)>1,"heat exclusion");
  if(!R)hypo.unresolved++;else if(R.dim===1)hypo.axis++;else if(R.dim===2)hypo.pair++;else hypo.triple++;
 }
 return{scope:"exact directed fixed-point heat/Lambert feasibility, bounded fundamental fields; actual known prime signs and odd periodicity, shared unknown residue orbits; whole-field positive controls; no uniform exclusion or independent Lean proof",MAXD,N,scale:String(S),clocks:clocks.map(c=>[c.a,c.b]),counts,controls,axes,pairs,triples,examples,hypo};
}
console.log(JSON.stringify(jointHeat414(),null,2));
