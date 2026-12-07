// Exact directed Liouville kernel finite-arc certificate. Node.js, no dependencies.
function runArc(maxK=8,coarseK=6){
 const P=10n**20n,cap=10000,depthCap=24,Nmax=64*2**maxK;
 const ceil=(a,b)=>(a+b-1n)/b,abs=a=>a<0n?-a:a;
 const spf=new Int32Array(Nmax+1),pr=[],lam=new Int8Array(Nmax+1);lam[1]=1;
 for(let n=2;n<=Nmax;n++){
  if(!spf[n]){spf[n]=n;pr.push(n)}
  lam[n]=-lam[n/spf[n]];
  for(const p of pr){if(p>spf[n]||p*n>Nmax)break;spf[p*n]=p}
 }
 const divisor=new Int32Array(Nmax+1);
 for(let n=1;n<=Nmax;n++)for(let m=n;m<=Nmax;m+=n)divisor[m]+=lam[n];
 let controls=0;
 for(let n=1;n<=Nmax;n++){const q=Math.floor(Math.sqrt(n));if(divisor[n]!==Number(q*q===n))throw Error("divisor identity failure");controls++}
 const n2=[],n3=[];for(let n=0;n<=Nmax;n++){const b=BigInt(n);n2[n]=b*b;n3[n]=b*b*b}
 function cs(a,b){
  a=BigInt(a);b=BigInt(b);let c=0n,s=0n,ap=1n,bp=1n,f=1n;
  for(let k=0;k<=21;k++){
   let t=P*ap/(bp*f);if(k%4>=2)t=-t;
   if(k%2===0)c+=t;else s+=t;
   ap*=a;bp*=b;f*=BigInt(k+1);
  }
  return [c,s];
 }
 function endpoint(a,b,N,hostile=false){
  if(a<0||a>b)throw Error("angle outside Taylor domain");
  const [C,S]=cs(a,b);let c=P,s=0n,F=0n,D=0n;
  for(let n=1;n<=N;n++){
   const x=(c*C-s*S)/P,y=(s*C+c*S)/P;c=x;s=y;
   const sign=hostile?(n===1?1n:-1n):BigInt(lam[n]);
   F+=sign*(P-c)/n3[n];D+=sign*s/n2[n];
  }
  const H=BigInt(1+Math.ceil(Math.log2(N)));
  const E=BigInt(N)+104n,ED=BigInt(N)+52n*H,tail=ceil(P,BigInt(N)*BigInt(N));
  return {F,D,H,E,ED,tail};
 }
 function shell(k,mode,cache){
  const N=64*2**k,z={shell:k,N,mode,nodes:0,leaves:0,maxDepth:0,uniqueMidpoints:0,minMarginScaled:null,unresolved:[]};
  function visit(j,d){
   z.nodes++;z.maxDepth=Math.max(z.maxDepth,d);
   const key=j+"/"+d;let e=cache.get(key);
   if(!e){e=endpoint(2*j+1,2**(d+1),N);cache.set(key,e);z.uniqueMidpoints++}
   const den=2n**BigInt(d+1);
   const debit=mode==="signed"?ceil(abs(e.D)+e.ED,den)+ceil(P*e.H,2n*den*den):ceil(P*BigInt(k+1),2n**BigInt(k-1)*den);
   const margin=e.F-e.E-e.tail-debit;
   if(margin>0n){z.leaves++;const old=z.minMarginScaled===null?null:BigInt(z.minMarginScaled);if(old===null||margin<old)z.minMarginScaled=margin.toString();return true}
   if(d>=depthCap||z.nodes>=cap){z.unresolved.push({j,d,marginScaled:margin.toString(),midpointUpperScaled:(e.F+e.E+e.tail).toString()});return false}
   const l=visit(2*j,d+1);if(!l)return false;return visit(2*j+1,d+1);
  }
  z.pass=visit(1,k);return z;
 }
 const signed=[],coarse=[];
 for(let k=1;k<=maxK;k++){
  const cache=new Map();const a=shell(k,"signed",cache);signed.push(a);
  if(!a.pass)break;
  if(k<=coarseK)coarse.push(shell(k,"coarse",cache));
 }
 const h=endpoint(1,16,Math.min(Nmax,4096),true),upper=h.F+h.E+h.tail;
 if(upper>=0n)throw Error("hostile control not negative");
 // Universal arc: for theta in [1,pi], 1-cos(theta)>=11/24,
 // tail <=2*(1/8+1/27+1/18), exactly 47/216 gap? retain rational numerator.
 const num=11n*216n-24n*94n; // 2*(1/8+1/27+1/18)=47/108=94/216
 if(num<=0n)throw Error("large arc failure");
 return {maxK,coarseK,scale:P.toString(),Nmax,lambdaDivisorChecks:controls,signed,coarse,hostile:{theta:"1/16",N:Math.min(Nmax,4096),upperScaled:upper.toString()},universalLargeArcGap:"5/216",allSignedPass:signed.length===maxK&&signed.every(x=>x.pass),allCoarsePass:coarse.length===Math.min(maxK,coarseK)&&coarse.every(x=>x.pass)};
}
console.log(JSON.stringify(runArc(),null,2));
