function tangent443(){
 const gcd=(a,b)=>{if(a<0n)a=-a;while(b)[a,b]=[b,a%b];return a},Q=(n,d=1n)=>{n=BigInt(n);d=BigInt(d);if(d<=0n)throw Error("denom");const g=gcd(n,d);return[n/g,d/g]};
 const a=(x,y)=>Q(x[0]*y[1]+y[0]*x[1],x[1]*y[1]),m=(x,y)=>Q(x[0]*y[0],x[1]*y[1]),s=(x,y)=>a(x,Q(-y[0],y[1])),v=(x,y)=>{if(y[0]<=0n)throw Error("division");return Q(x[0]*y[1],x[1]*y[0])},p=(x,k)=>Q(x[0]**BigInt(k),x[1]**BigInt(k)),gt=(x,y)=>x[0]*y[1]>y[0]*x[1],fl=(x,sc=10n**12n)=>x[0]>=0n?x[0]*sc/x[1]:-((-x[0]*sc+x[1]-1n)/x[1]);
 const T=10n**12n,S0=39000000n,e=Q(1,S0),K=Q(25000001,1000000),one=Q(1),zero=Q(0),q=64n;
 function prefix(x,N){let z=v(s(x,one),a(x,one)),t=z,L=zero,z2=m(z,z);if(gt(one,x)||gt(x,Q(2)))throw Error("range");for(let k=0;k<N;k++){L=a(L,v(t,Q(2*k+1)));t=m(t,z2)}return [m(Q(2),L),v(m(Q(2),t),m(Q(2*N+1),s(one,z2)))]}
 const log2=prefix(Q(2),8);
 let short=0n,rows=[],radial=0n;
 for(let i=11n;i<75n;i++){
  let x=Q(6n*i,q),shift=0n;while(gt(x,Q(2))){x=v(x,Q(2));shift++}
  let l=prefix(x,8),lf=fl(a(m(Q(shift),log2[0]),l[0])),L=Q(lf,T),V=Q(i+1n,q);
  let u=a(m(Q(shift),a(log2[0],log2[1])),a(l[0],l[1]));if(!gt(Q(3),u))throw Error("log upper");
  let lo=0n,hi=1024n;
  const slope=k=>{let t=Q(k,1024n);return a(m(Q(-2),L),a(v(m(Q(2),t),V),v(p(t,2),p(V,2))))};
  while(lo<hi){let k=(lo+hi+1n)/2n;if(!gt(slope(k),zero))lo=k;else hi=k-1n}
  let candidates=[lo,lo<1024n?lo+1n:lo],best=null,arg=null;
  for(let k of candidates){let t=Q(k,1024n),B=slope(k),A=s(s(s(m(Q(2),L),v(p(t,2),V)),v(m(Q(2),p(t,3)),m(Q(3),p(V,2)))),m(e,a(m(Q(2),L),a(v(one,V),v(one,m(Q(2),p(V,2)))))));
   let z=gt(B,zero)?A:a(A,B);if(best===null||gt(z,best)){best=z;arg=k}}
  let f=fl(best);if(f<0n)throw Error("negative");short+=f;rows.push({i:Number(i),shift:Number(shift),logFloor:lf.toString(),tangent:Number(arg),savingFloor:f.toString()})
 }
 for(let i=q;i<25n*q;i++){let u=499999n*(i-q),w=1500001n*i+499999n*q;let num=2n*(105n*u*w**6n+35n*u**3n*w**4n+21n*u**5n*w**2n+15n*u**7n),den=105n*w**7n;let b=a(Q(500001,1000000),m(Q(499999,1000000),Q(q,i)));let f=fl(prefix(v(one,b),4)[0]);if(f!==T*num/den)throw Error("radial mismatch");radial+=f}
 const B=m(v(m(s(Q(1,q),e),s(one,e)),p(K,2)),Q(radial,T));
 const eta=m(s(one,e),s(one,m(Q(2),e))),count=s(one,m(Q(q),e));
 const F1=m(v(m(eta,count),p(K,2)),Q(3053931409349n,T));
 const F2=m(v(m(m(eta,s(Q(2),m(Q(3),e))),count),m(Q(6),p(K,2))),Q(807682224140n,T));
 const Fshort=m(v(s(Q(1,q),e),p(K,2)),Q(short,T));
 const gain=a(a(B,F1),a(F2,Fshort)),floor=fl(gain,1000000n);
 if(floor<29533n)throw Error("lost target");
 return {shortMassScaled:short.toString(),radialMassScaled:radial.toString(),shortLower1e9:fl(Fshort,1000000000n).toString(),combinedFloorMillionths:floor.toString(),marginAt250Lower1e9:(377662n+(floor-29533n)*1000n).toString(),rows}
}
console.log(JSON.stringify(tangent443(),null,2));
