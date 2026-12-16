function residual467(){
 const checks={cells:0,fullRamp:0,truncated:0,truncatedIdentityFails:0,truncatedIdentityHolds:0,literal:0,boundary:0,positiveCorrection:0,monotonic:0,omitCorrectionRejected:0,oldProxyNonnegativeDoubleCount:0};
 function ramp(R,S,p){let m=R===0n?0n:(R-1n)/p;m=m<S?m:S-1n;return R*S*m-R*m*(m+1n)/2n-p*S*m*(m+1n)/2n+p*m*(m+1n)*(2n*m+1n)/6n}
 function proxy2scaled(R,S,p){return(2n*S-1n)*(3n*p*R*(R-1n)-6n*p*p*R)-R*(R-1n)*(2n*R-1n)}
 function parts(R,S,p){return[2n*(R-p*S)**3n,6n*p*p*R*(S-1n),3n*R*R*(p-1n),3n*p*R*(2n*S-1n),2n*p**3n*S,R]}
 for(const S of [1n,2n,7n,13n,31n])for(let R=0n;R<=72n;R++)for(let p=1n;p<=365n;p++){
  checks.cells++;
  const V=ramp(R,S,p),U=proxy2scaled(R,S,p),delta=12n*p*p*V-U;
  if(R<=24n&&p<=8n){let w=0n;for(let r=0n;r<R;r++)for(let s=0n;s<S;s++)w+=r/p<S-1n-s?r/p:S-1n-s;if(w!==V)throw Error("literal");checks.literal++}
  const xs=parts(R,S,p),total=xs.reduce((a,b)=>a+b,0n);
  if(p*S<=R){
   checks.fullRamp++;
   if(total!==delta||xs.some(x=>x<0n)||delta<=xs[0])throw Error("full identity");
   checks.positiveCorrection++;
   if(p*S===R)checks.boundary++;
   if(xs[0]===delta)throw Error("omitted correction");
   checks.omitCorrectionRejected++;
   for(const k of [p,(p+R/S)/2n,R/S]){
    if(delta*k*k<2n*(k-p)**3n*R*R*S)throw Error("monotonic lower");
    checks.monotonic++;
   }
   if(U>0n){if(U+12n*p*p*V<=12n*p*p*V)throw Error("double count");checks.oldProxyNonnegativeDoubleCount++}
  }else{
   checks.truncated++;
   if(delta!==total)checks.truncatedIdentityFails++;else checks.truncatedIdentityHolds++;
   if(delta<0n)throw Error("proxy upper");
  }
 }
 if(checks.cells!==365*365||!checks.truncatedIdentityFails||!checks.boundary)throw Error("control coverage");
 const P=[7n,11n,13n,17n,19n,23n],L=[1945910n,2397895n,2564949n,2833213n,2944438n,3135494n];
 const floors=[];
 for(const k of [25n,28n]){
   const rows=P.map((p,i)=>({p:Number(p),logFloor:Number(L[i]),cubeFloor1e9:((k-p)**3n*L[i]*1000n/(3n*k*k*p*p)).toString()}));
   const sum=rows.reduce((z,x)=>z+BigInt(x.cubeFloor1e9),0n);
   floors.push({k:Number(k),rows,sum1e9:sum.toString(),priorFloor1e9:k===25n?"170152075":"227932077",improvement1e9:(sum-(k===25n?170152075n:227932077n)).toString()});
 }
 return {checks,floors,scope:"Exact integer identity checks on full-ramp guards, truncated matched controls, and conditional weighted floor certificates; no new Lean verification, production Gram evaluation, or field cutoff."};
}
console.log(JSON.stringify(residual467(),null,2));
