function discrete435(){
 const S0=40000000n,scale=10n**12n,Knum=25000001n,Kden=1000000n,q=64n;
 const gcd=(a,b)=>{if(a<0n)a=-a;while(b)[a,b]=[b,a%b];return a},Q=(n,d=1n)=>{n=BigInt(n);d=BigInt(d);if(d<=0n)throw Error("denom");const g=gcd(n,d);return[n/g,d/g]};
 const a=(x,y)=>Q(x[0]*y[1]+y[0]*x[1],x[1]*y[1]),m=(x,y)=>Q(x[0]*y[0],x[1]*y[1]),s=(x,y)=>a(x,Q(-y[0],y[1])),v=(x,y)=>{if(y[0]<=0n)throw Error("division");return Q(x[0]*y[1],x[1]*y[0])},p=(x,k)=>Q(x[0]**BigInt(k),x[1]**BigInt(k)),gt=(x,y)=>x[0]*y[1]>y[0]*x[1],fl=(x,sc=scale)=>x[0]*sc/x[1],str=x=>x[0]+"/"+x[1];
 const one=Q(1),K=Q(Knum,Kden);
 let logMass=0n,firstMass=0n,secondMass=0n;
 for(let i=49n;i<400n;i++){
  const b=a(Q(500001,1000000),Q(16n,i-16n)),z=v(s(one,b),a(one,b));
  let L=Q(0);for(let k=0;k<4;k++)L=a(L,v(m(Q(2),p(z,2*k+1)),Q(2*k+1)));
  if(!gt(L,Q(0))||!gt(one,b))throw Error("radial");
  const u=499999n*(i-16n)-16000000n,w=1500001n*(i-16n)+16000000n;
  const numerator=2n*(105n*u*w**6n+35n*u**3n*w**4n+21n*u**5n*w**2n+15n*u**7n);
  const denominator=105n*w**7n;
  if(u<=0n||u>=w||scale*numerator/denominator!==fl(L))throw Error("natural prefix");
  logMass+=fl(L);
 }
 for(let i=75n;i<25n*q;i++){firstMass+=scale/(i+1n);secondMass+=q*scale/((i+1n)**2n);}
 const B=m(v(m(s(Q(1,16),Q(1,S0)),s(one,Q(1,S0))),p(K,2)),Q(logMass,scale));
 const eta=m(s(one,Q(1,S0)),s(one,Q(2,S0))),count=s(one,Q(q,S0));
 const F1=m(v(m(eta,count),p(K,2)),Q(firstMass,scale));
 const F2=m(v(m(m(eta,s(Q(2),Q(3,S0))),count),m(Q(6),p(K,2))),Q(secondMass,scale));
 const G=a(a(B,F1),F2);
 const totalFloor=Q(fl(G,1000000n),1000000);
 const margin=s(a(Q(75103,1000000000),totalFloor),Q(22856,1000000));
 if(!gt(margin,Q(0)))throw Error("loss of endpoint");
 return {q:q.toString(),firstBand:75,lastBand:1599,radialBandCount:351,factorialBandCount:1525,logMassLowerScaled:logMass.toString(),reciprocalMassLowerScaled:firstMass.toString(),reciprocalSquareMassLowerScaled:secondMass.toString(),radialLower1e9:fl(B,1000000000n).toString(),firstLower1e9:fl(F1,1000000000n).toString(),secondLower1e9:fl(F2,1000000000n).toString(),combinedSavingFloor:str(totalFloor),marginLower1e9:fl(margin,1000000000n).toString(),scope:"Exact finite directed rational substitute for the Phase433 integral lower bounds; uniform same-row proof still requires formalization."}
}
console.log(JSON.stringify(discrete435(),null,2));
