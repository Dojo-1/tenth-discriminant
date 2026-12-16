function domain463(){
 const gcd=(a,b)=>{if(a<0n)a=-a;while(b)[a,b]=[b,a%b];return a},Q=(n,d=1n)=>{n=BigInt(n);d=BigInt(d);if(d<=0n)throw Error("den");let g=gcd(n,d);return[n/g,d/g]};
 const a=(x,y)=>Q(x[0]*y[1]+y[0]*x[1],x[1]*y[1]),m=(x,y)=>Q(x[0]*y[0],x[1]*y[1]),s=(x,y)=>a(x,Q(-y[0],y[1])),v=(x,y)=>Q(x[0]*y[1],x[1]*y[0]),p=(x,k)=>Q(x[0]**BigInt(k),x[1]**BigInt(k)),gt=(x,y)=>x[0]*y[1]>y[0]*x[1],str=x=>x[0]+"/"+x[1],fl=(x,T=10n**12n)=>x[0]>=0n?x[0]*T/x[1]:-((-x[0]*T+x[1]-1n)/x[1]),sum=x=>x.reduce(a,Q(0)),one=Q(1),zero=Q(0);
 const t=198n,D0=t**4n,R0=D0/4n,S0=R0/28n,A=Q(404101,1000000),alpha=Q(4041,10000),K=Q(28000004,1000000),PIL=Q(314159,100000),PIH=Q(22,7),L=Q(508929,1000000),U=Q(517304,1000000);
 function log(x,N=8){if(gt(one,x)){let z=log(v(one,x),N);return [m(Q(-1),z[1]),m(Q(-1),z[0])]}let k=0n;while(gt(x,Q(2))){x=v(x,Q(2));k++}function unit(y){let z=v(s(y,one),a(y,one)),z2=m(z,z),u=z,L=zero;for(let i=0;i<N;i++){L=a(L,v(u,Q(2*i+1)));u=m(u,z2)}L=m(Q(2),L);return [L,a(L,v(m(Q(2),u),m(Q(2*N+1),s(one,z2))))]}let y=unit(x),z=unit(Q(2));return[a(y[0],m(Q(k),z[0])),a(y[1],m(Q(k),z[1]))]}
 function coeff(t){return [sum([m(PIL,p(alpha,2)),m(Q(-2,t),A),m(Q(-2,t**3n),A),Q(-3,t**4n)]),sum([m(PIH,p(A,2)),m(Q(2,t),A),m(Q(2,t**3n),A),Q(1,t**4n)])]}
 const [lo,hi]=coeff(t),need=Q(57,112),old=coeff(t-1n)[0],lr=log(v(one,A)),ld=log(Q(D0)),raw=sum([Q(32923,10000),m(Q(56,1250),K),m(Q(999997,1000000),Q(13863,10000))]),base=s(a(Q(90609,100000),Q(386631,2800000)),Q(587,1000000));
 const guards=[
 ["ceiling",s(A,alpha),Q(1,t**3n)],["lower",lo,L],["interpolation",L,need],["upper",U,hi],["capacity",Q(58),m(U,a(Q(112),Q(111,S0)))],["aspect",s(K,Q(28)),Q(27,S0)],["radius ratio",s(Q(15n*t,112),m(Q(64),A)),Q(1,2)],["ratio floor debt",m(Q(1,2),Q(t**3n)),Q(15n*111n,112)],["cube",Q(t,4),a(Q(49499,1000),Q(3,4n*t**3n))],["log over R",m(Q(49499,1000000000),Q(t*t)),Q(4,3)],["rho/R",Q(8164,1000000),v(A,Q(49499,1000))],["endpoint",Q(584,1000000),m(Q(2,28),Q(8165,1000000))],["count",Q(3,1000000),a(Q(2,1000000),Q(3,R0))],["log D lower",ld[0],Q(21153,1000)],["log D upper",Q(21154,1000),ld[1]],["log inverse A lower",lr[0],Q(90609,100000)],["log inverse A upper",Q(90610,100000),lr[1]],["baseline",base,Q(10435,10000)],["raw",Q(5933,1000),raw],["197 sufficient lower fails",need,old]];
 for(const [name,x,y] of guards)if(!gt(x,y))throw Error(name);
 function isqrt(x){if(x<2n)return x;let h=1n<<BigInt(Math.ceil(x.toString(2).length/2));for(;;){let j=(h+x/h)/2n;if(j>=h)return h;h=j}}
 function ceil4(x){let z=isqrt(isqrt(x));return z**4n===x?z:z+1n}
 let checks={domains:0,slices:0,actualInterpolation:0,actualCapacity:0,directedArea:0,old25DimensionMismatch:0,ratio:0,ceilMutation:0},minSlack=null,minCap=null,minLower=null,maxUpper=null;
 for(let n of [198n,199n,200n,246n,4096n])for(let j=0;j<73;j++){
  const D=n**4n+BigInt((53*j+96)%100),R=D/4n,S=R/28n,num=4041n**4n*D**3n,den=10000n**4n,rho=ceil4((num+den-1n)/den),Y=isqrt(rho*rho/D);
  if(den*(rho-1n)**4n>=num||den*rho**4n<num)throw Error("ceil");
  checks.ceilMutation++;
  let C=2n*rho+1n;for(let y=1n;y<=Y;y++)C+=4n*isqrt(rho*rho-D*y*y)+2n;
  const scale=1000000n,b=isqrt(D*scale**2n),h=b+(b*b<D*scale**2n?1n:0n);
  let ll=s(v(m(PIL,Q(rho*rho*scale)),Q(h)),Q(2n*rho+2n*Y+3n));
  let hh=a(v(m(PIH,Q(rho*rho*scale)),Q(b)),Q(2n*rho+2n*Y+1n));
  if(gt(ll,Q(C))||gt(Q(C),hh)||gt(m(L,Q(D)),ll)||gt(hh,m(U,Q(D))))throw Error("area");
  if(C<=2n*R+S||C>58n*S)throw Error("count");
  if(R<R0||S<S0||R<28n*S||1000000n*R>28000004n*S||64n*rho>15n*S||rho>=R)throw Error("guard");
  checks.domains++;checks.slices+=Number(Y+1n);checks.actualInterpolation++;checks.actualCapacity++;checks.directedArea++;checks.ratio++;if(R/25n!==S)checks.old25DimensionMismatch++;
  const sl=C-2n*R-S,cp=58n*S-C,l=v(ll,Q(D)),u=v(hh,Q(D));
  minSlack=minSlack===null||sl<minSlack?sl:minSlack;minCap=minCap===null||cp<minCap?cp:minCap;minLower=minLower===null||gt(minLower,l)?l:minLower;maxUpper=maxUpper===null||gt(u,maxUpper)?u:maxUpper;
 }
 return {threshold:D0.toString(),R0:R0.toString(),S0:S0.toString(),lowerFloor1e12:fl(lo).toString(),upperFloor1e12:fl(hi).toString(),coarseInterpolationMargin:str(s(L,need)),baselineConstant:str(base),rawConstant:str(raw),guards:guards.map(([name,x,y])=>({name,margin:str(s(x,y))})),checks,minActualInterpolationSlack:minSlack.toString(),minActualCapacitySlack:minCap.toString(),minDirectedLowerFloor1e12:fl(minLower).toString(),maxDirectedUpperFloor1e12:fl(maxUpper).toString(),scope:"Exact slice counts and directed rational domain guards; universal outward-cell and determinant transports remain unverified."};
}
console.log(JSON.stringify(domain463(),null,2));
