// Deterministic exploratory search, not a certificate.
function explore(){
 const N=16384,spf=new Int32Array(N+1),ps=[];
 for(let n=2;n<=N;n++){if(!spf[n]){spf[n]=n;ps.push(n)}for(const p of ps){if(p>spf[n]||p*n>N)break;spf[p*n]=p}}
 const lists=ps.map(p=>{let a=[];for(let n=p;n<=N;n+=p){let k=n/p,e=1;while(k%p===0){k/=p;e^=1}if(e)a.push(n)}return a});
 let seed=934781;function rnd(){seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed/2**32}
 let best=[],allNegativeStarts=0;
 for(const theta of [0.002,0.004,0.008,0.012,0.016,0.025,0.04,0.06,0.08,0.1,0.15,0.2,0.3,0.4,0.5,0.6,0.8,1]){
  const w=new Float64Array(N+1);for(let n=1;n<=N;n++)w[n]=2*Math.sin(n*theta/2)**2/n**3;
  let min=Infinity,bp,allNegative=0;
  for(let trial=0;trial<12;trial++){
   const a=new Int8Array(N+1),sgn=new Int8Array(N+1);a[1]=1;
   for(const p of ps)sgn[p]=trial===0?-1:trial===1?1:rnd()<.7?-1:1;
   for(let n=2;n<=N;n++)a[n]=sgn[spf[n]]*a[n/spf[n]];
   for(let sweep=0;sweep<12;sweep++){let flips=0;for(let ii=0;ii<ps.length;ii++){let i=sweep%2?ps.length-1-ii:ii;let q=0;for(const n of lists[i])q+=a[n]*w[n];if(q>1e-22){sgn[ps[i]]*=-1;for(const n of lists[i])a[n]*=-1;flips++}}if(!flips)break}
   let val=0;for(let n=1;n<=N;n++)val+=a[n]*w[n];
   const plus=ps.filter(p=>sgn[p]>0);if(!plus.length)allNegative++;
   if(val<min){min=val;bp=plus}
  }
  allNegativeStarts+=allNegative;
  best.push({theta,min,normalized:min/(1-Math.cos(theta)),positivePrimes:bp,allNegativeStarts:allNegative,tail:1/N**2});
 }
 return {scope:"Exploratory finite floating-point coordinate search; not certified global optimization",N,seed:934781,startsPerAngle:12,maxSweeps:12,allNegativeStarts,best};
}
console.log(JSON.stringify(explore(),null,2));
