// Directed universal arc certificate; dependency-free Node.js.
function runTransport(){
 const P=10n**20n,N=16384,B=P/100000000n,cap=10000,depthCap=24;
 const ceil=(a,b)=>(a+b-1n)/b,abs=a=>a<0n?-a:a;
 const spf=new Int32Array(N+1),pr=[],lam=new Int8Array(N+1);lam[1]=1;
 for(let n=2;n<=N;n++){
  if(!spf[n]){spf[n]=n;pr.push(n)}
  lam[n]=-lam[n/spf[n]];
  for(const p of pr){if(p>spf[n]||p*n>N)break;spf[p*n]=p}
 }
 const divisor=new Int32Array(N+1);
 for(let n=1;n<=N;n++)for(let m=n;m<=N;m+=n)divisor[m]+=lam[n];
 for(let n=1;n<=N;n++){const q=Math.floor(Math.sqrt(n));if(divisor[n]!==Number(q*q===n))throw Error("divisor identity failure")}
 const n2=[],n3=[];for(let n=0;n<=N;n++){const b=BigInt(n);n2[n]=b*b;n3[n]=b*b*b}
 function cs(a,b){
  a=BigInt(a);b=BigInt(b);let c=0n,s=0n,ap=1n,bp=1n,f=1n;
  for(let k=0;k<=21;k++){
   let t=P*ap/(bp*f);if(k%4>=2)t=-t;
   if(k%2===0)c+=t;else s+=t;
   ap*=a;bp*=b;f*=BigInt(k+1);
  }
  return [c,s];
 }
 function endpoint(a,b,L,hostile=false){
  if(a<0||a>b)throw Error("angle outside Taylor domain");
  const [C,S]=cs(a,b);let c=P,s=0n,F=0n,D=0n;
  for(let n=1;n<=L;n++){
   const x=(c*C-s*S)/P,y=(s*C+c*S)/P;c=x;s=y;
   const sign=hostile?(n===1?1n:-1n):BigInt(lam[n]);
   F+=sign*(P-c)/n3[n];D+=sign*s/n2[n];
  }
  const H=BigInt(1+Math.ceil(Math.log2(L)));
  return {F,D,H,E:BigInt(L)+104n,ED:BigInt(L)+52n*H,tail:ceil(P,BigInt(L)*BigInt(L))};
 }
 function cover(j,d,L,target){
  const z={start:[j,d],N:L,targetScaled:target.toString(),nodes:0,leaves:0,maxDepth:0,minLowerScaled:null,unresolved:[]};
  function visit(j,d){
   z.nodes++;z.maxDepth=Math.max(z.maxDepth,d);
   const e=endpoint(2*j+1,2**(d+1),L),den=2n**BigInt(d+1);
   const margin=e.F-e.E-e.tail-ceil(abs(e.D)+e.ED,den)-ceil(P*e.H,2n*den*den);
   if(margin>=target){z.leaves++;const old=z.minLowerScaled===null?null:BigInt(z.minLowerScaled);if(old===null||margin<old)z.minLowerScaled=margin.toString();return true}
   if(d>=depthCap||z.nodes>=cap){z.unresolved.push({j,d,marginScaled:margin.toString()});return false}
   return visit(2*j,d+1)&&visit(2*j+1,d+1);
  }
  z.pass=visit(j,d);return z;
 }
 const inner=cover(0,8,N,-B),outer=[];
 for(let k=1;k<=8;k++)outer.push(cover(1,k,64*2**k,ceil(9n*B,16n)+1n));
 const minOuter=outer.every(o=>o.pass)?outer.map(o=>BigInt(o.minLowerScaled)).reduce((a,b)=>a<b?a:b):null;
 const h=endpoint(1,16,4096,true),hu=h.F+h.E+h.tail;
 if(hu>=0n)throw Error("hostile control failed");
 return {scale:P.toString(),globalFloorScaled:(-B).toString(),inner,outer,lambdaDivisorChecks:N,hostileUpperScaled:hu.toString(),outerMinScaled:minOuter?.toString()??null,uniformCharacterMarginScaled:inner.pass&&minOuter!==null?(minOuter-ceil(9n*B,16n)).toString():null,transportPass:inner.pass&&minOuter!==null&&minOuter>ceil(9n*B,16n)};
}
console.log(JSON.stringify(runTransport(),null,2));
