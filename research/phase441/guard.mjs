function phase441(){
 const gcd=(a,b)=>{if(a<0n)a=-a;while(b)[a,b]=[b,a%b];return a},Q=(n,d=1n)=>{n=BigInt(n);d=BigInt(d);if(d<=0n)throw Error("denom");const g=gcd(n,d);return[n/g,d/g]};
 const a=(x,y)=>Q(x[0]*y[1]+y[0]*x[1],x[1]*y[1]),m=(x,y)=>Q(x[0]*y[0],x[1]*y[1]),s=(x,y)=>a(x,Q(-y[0],y[1])),v=(x,y)=>{if(y[0]<=0n)throw Error("divide");return Q(x[0]*y[1],x[1]*y[0])},p=(x,k)=>Q(x[0]**BigInt(k),x[1]**BigInt(k)),gt=(x,y)=>x[0]*y[1]>y[0]*x[1],str=x=>x[0]+"/"+x[1];
 const S0=39000000n,R0=975000000n,K=Q(25000001,1000000),one=Q(1),zero=Q(0),T=10n**12n,q=64n,h=Q(500001,1000000),A=Q(405001,1000000),n0=250n,D0=n0**4n;
 const fl=(x,sc=T)=>{const a=x[0]*sc,b=x[1];return a>=0n?a/b:-((-a+b-1n)/b)};
 function prefix(x,N){if(gt(one,x)||gt(x,Q(2)))throw Error("unit range");let z=v(s(x,one),a(x,one)),z2=m(z,z),t=z,L=zero;for(let i=0;i<N;i++){L=a(L,v(t,Q(2*i+1)));t=m(t,z2)}L=m(Q(2),L);return [L,a(L,v(m(Q(2),t),m(Q(2*N+1),s(one,z2))))]}
 function log(x,N=24){let k=0;while(gt(x,Q(2))){x=v(x,Q(2));k++}if(gt(one,x))throw Error("log domain");let y=prefix(x,N),l2=prefix(Q(2),N);return [a(m(Q(k),l2[0]),y[0]),a(m(Q(k),l2[1]),y[1])]}
 let radial=0n,first=0n,second=0n,short=0n;
 let radialRows=[],shortRows=[];
 for(let i=q;i<25n*q;i++){let b=a(h,m(s(one,h),Q(q,i)));let L=fl(log(v(one,b),4)[0]);if(L<0n)throw Error("radial");radial+=L;radialRows.push({i:Number(i),logFloor:L.toString()})}
 for(let i=75n;i<25n*q;i++){first+=T/(i+1n);second+=q*T/(i+1n)**2n}
 for(let i=11n;i<75n;i++){
  const L=Q(fl(log(Q(6n*i,q),8)[0]),T);let best=null,arg=null;
  for(let k=0n;k<q;k++){
   let x=Q(k,q),rem=s(s(one,Q(k+1n,q)),Q(1,S0));if(gt(zero,rem))rem=zero;
   const lin=k===0n?zero:m(m(x,s(x,Q(1,S0))),Q(q,i+1n));
   const quad=k===0n?zero:m(m(m(x,s(x,Q(1,S0))),s(m(Q(2),x),Q(1,S0))),Q(q*q,6n*(i+1n)**2n));
   let pen=a(m(m(Q(2),rem),L),a(lin,quad));
   if(best===null||gt(best,pen)){best=pen;arg=k}
  }
  let f=fl(best);if(f<0n)throw Error("short");short+=f;shortRows.push({i:Number(i),minimumFloor:f.toString(),derivativeBand:Number(arg)})
 }
 const eta=m(s(one,Q(1,S0)),s(one,Q(2,S0))),count=s(one,Q(q,S0));
 const B=m(v(m(s(Q(1,q),Q(1,S0)),s(one,Q(1,S0))),p(K,2)),Q(radial,T));
 const F1=m(v(m(eta,count),p(K,2)),Q(first,T));
 const F2=m(v(m(m(eta,s(Q(2),Q(3,S0))),count),m(Q(6),p(K,2))),Q(second,T));
 const Fshort=m(v(s(Q(1,q),Q(1,S0)),p(K,2)),Q(short,T));
 const gain=a(a(B,F1),a(F2,Fshort)),gainFloor=Q(fl(gain,1000000n),1000000);
 const P=[7,11,13,17,19,23,29,31,37,41];let ten=zero,cols=zero;
 for(let x of P){let L=Q(fl(log(Q(x))[0]),T);ten=a(ten,m(s(v(one,m(K,Q(x*x))),Q(2,R0)),L))}
 for(let x of [2,3,5,...P]){let t=zero;for(let k=2;k<=6;k++)t=a(t,Q(1,BigInt(x)**BigInt(k)));cols=a(cols,m(s(v(t,Q(52)),Q(5,R0)),Q(fl(log(Q(x))[0]),T)))}
 const guards=[
 ["R0",Q(D0/4n),Q(R0)],["S0",Q(D0/100n),Q(S0)],["aspect",s(K,Q(25)),Q(24,S0)],
 ["ceil radius",s(A,Q(81,200)),Q(1,n0**3n)],
 ["cell area",m(Q(314159,100000),p(s(Q(81,200),v(a(one,Q(n0*n0)),Q(2n*n0**3n))),2)),Q(51,100)],
 ["count ratio",Q(519,1000),a(a(a(m(Q(22,7),p(A,2)),v(m(Q(2),A),Q(n0))),v(m(Q(2),A),Q(n0**3n))),Q(1,n0**4n))],
 ["capacity ratio",Q(52),m(Q(519,1000),a(Q(100),Q(99,S0)))],
 ["R cubic",Q(n0,4),a(Q(62499,1000),Q(3,4n*n0**3n))],
 ["rho <= S/6",Q(n0,100),a(m(Q(6),A),Q(1,n0**3n))],
 ["center radius",m(Q(2),m(s(h,Q(1,2)),p(m(Q(81,200),Q(n0**3n)),2))),one],
 ["log over R (log t <= t/2)",Q(1,1000000),Q(2000,62499n*n0*n0)],
 ["count log",Q(3,1000000),a(Q(2,1000000),Q(3,R0))],
 ["endpoint error",Q(52,100000),m(Q(2,25),a(v(A,Q(62499,1000)),Q(1,1000000)))],
 ["lower aspect",Q(250001,10000),K],
 ["log R loss",Q(13863,10000),a(m(Q(2),log(Q(2))[1]),Q(3,4n*R0))],
 ["log R upper",m(Q(2),log(Q(2))[0]),Q(13862,10000)],
 ["log rho upper",log(v(one,A))[0],Q(90386,100000)],
 ["log R lower guard",s(log(Q(D0))[0],Q(13863,10000)),Q(2)],
 ["raw loss",Q(58004,10000),a(a(Q(3294,1000),m(Q(56,1250),Q(250001,10000))),m(Q(999997,1000000),Q(13863,10000)))],
 ["ten",ten,Q(111,25000)],["columns",cols,Q(1386,100000)]];
 for(const [name,x,y] of guards)if(!gt(x,y))throw Error("guard "+name);
 function gap(n,dir){let D=BigInt(n)**4n,R=D/4n,L=log(Q(D))[dir],l=log(Q(2))[dir];
 return [m(Q(199997,1000000),L),m(Q(1,4),l),Q(-57103,10000),Q(4659,625000),Q(-16895455,625000n*D),Q(6931,1000000),Q(-2,R),Q(111,25000),Q(1386,100000),Q(105807,100000),gainFloor].reduce(a,zero)}
 const rows=[252,251,250,249].map(n=>({n,D:(BigInt(n)**4n).toString(),marginFloor1e9:fl(gap(n,0),1000000000n).toString(),marginCeil1e9:(-fl(m(Q(-1),gap(n,1)),1000000000n)).toString()}));
 if(!gt(gap(250,0),zero)||gt(gap(249,1),zero))throw Error("cutoff crossing");
 return {radial:radial.toString(),first:first.toString(),second:second.toString(),short:short.toString(),radialLower1e9:fl(B,1000000000n).toString(),longFirstLower1e9:fl(F1,1000000000n).toString(),longSecondLower1e9:fl(F2,1000000000n).toString(),shortLower1e9:fl(Fshort,1000000000n).toString(),total:str(gainFloor),rows,guards:guards.map(([name,x,y])=>({name,margin:str(s(x,y))})),radialRows,shortRows,scope:"Exact rational candidate budget for unchanged source on D>=250^4, no Lean source proof yet."}
}
console.log(JSON.stringify(phase441(),null,2));
