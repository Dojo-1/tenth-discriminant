function scalar(){
 const gcd=(a,b)=>{if(a<0n)a=-a;while(b)[a,b]=[b,a%b];return a},Q=(n,d=1n)=>{n=BigInt(n);d=BigInt(d);if(d<=0n)throw Error("denom");const g=gcd(n,d);return[n/g,d/g]};
 const add=(a,b)=>Q(a[0]*b[1]+b[0]*a[1],a[1]*b[1]),sub=(a,b)=>Q(a[0]*b[1]-b[0]*a[1],a[1]*b[1]),mul=(a,b)=>Q(a[0]*b[0],a[1]*b[1]),div=(a,b)=>{if(b[0]<=0n)throw Error("div");return Q(a[0]*b[1],a[1]*b[0])},str=a=>a[0]+"/"+a[1],gt=(a,b)=>a[0]*b[1]>b[0]*a[1],neg=a=>[-a[0],a[1]];
 function atanhLog(z,N){let t=z,s=Q(0),z2=mul(z,z);for(let k=0;k<N;k++){s=add(s,div(t,Q(2*k+1)));t=mul(t,z2)}s=mul(Q(2),s);const tail=div(mul(Q(2),t[0]<0n?neg(t):t),mul(Q(2*N+1),sub(Q(1),z2)));return z[0]>=0n?[s,add(s,tail)]:[sub(s,tail),s]}
 const l2=atanhLog(Q(1,3),40); const fixed=[Q(-57103,10000),Q(4659,625000),Q(6931,1000000),Q(873747,250000000),Q(1386,100000),Q(106958,100000)].reduce(add,Q(0));
 const rows=[];
 for(const n of [256,255,254,252,248,240,224,200,163]){
   const D=BigInt(n)**4n,R=D/4n;
   const shift=atanhLog(Q(n-256,n+256),40);
   const constTerm=sub(sub(fixed,Q(16895455n,625000n*D)),Q(42,R));
   function endpoint(i){const logD=mul(Q(4),add(mul(Q(8),l2[i]),shift[i]));return add(add(mul(Q(199997,1000000),logD),mul(Q(1,4),l2[i])),constTerm)}
   const low=endpoint(0),high=endpoint(1),digits=1000000n;
   const debt=neg(low);const need=debt[0]<0n?0n:debt[0]*digits/debt[1]+1n;
   if(need>0n&&!gt(add(low,Q(need,digits)),Q(0)))throw Error("gain");
   if(n===256&&!gt(low,Q(0))||n<256&&!gt(Q(0),high))throw Error("gap sign");
   function floorScaled(q,s){const a=q[0]*s,b=q[1];return a>=0n?a/b:-((-a+b-1n)/b)}
   rows.push({n,D:D.toString(),R:R.toString(),marginLower:str(low),marginUpper:str(high),lowerFloor1e9:floorScaled(low,1000000000n).toString(),upperCeil1e9:(-floorScaled(neg(high),1000000000n)).toString(),sufficientExtraGainMillionths:need.toString()});
 }
 return {rows,scope:"Hypothetical extension of literal Phase408 scalar inequalities; R=floor(D/4). Monotone scalar margin. No geometry/arithmetic estimate is extended by this diagnostic."};
}
console.log(JSON.stringify(scalar(),null,2));
