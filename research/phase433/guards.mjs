function phase433(){
 const gcd=(a,b)=>{if(a<0n)a=-a;while(b)[a,b]=[b,a%b];return a},Q=(n,d=1n)=>{n=BigInt(n);d=BigInt(d);if(d<=0n)throw Error("denom");const g=gcd(n,d);return[n/g,d/g]};
 const a=(x,y)=>Q(x[0]*y[1]+y[0]*x[1],x[1]*y[1]),m=(x,y)=>Q(x[0]*y[0],x[1]*y[1]),neg=x=>[-x[0],x[1]],s=(x,y)=>a(x,neg(y)),v=(x,y)=>{if(y[0]<=0n)throw Error("division");return Q(x[0]*y[1],x[1]*y[0])},p=(x,k)=>Q(x[0]**BigInt(k),x[1]**BigInt(k)),gt=(x,y)=>x[0]*y[1]>y[0]*x[1],str=x=>x[0]+"/"+x[1];
 function floor(x,scale=100000000n){let z=x[0]*scale;return z>=0n?z/x[1]:-((-z+x[1]-1n)/x[1])}
 const one=Q(1),zero=Q(0),scale=100000000n;
 function logUnit(x){if(gt(one,x)||gt(x,Q(2)))throw Error("unit range");let z=v(s(x,one),a(x,one)),z2=m(z,z),t=z,L=zero;for(let i=0;i<24;i++){L=a(L,v(t,Q(2*i+1)));t=m(t,z2)}L=m(Q(2),L);return [L,a(L,v(m(Q(2),t),m(Q(49),s(one,z2))))]}
 const l2=logUnit(Q(2));
 function log(x){let k=0;while(gt(x,Q(2))){x=v(x,Q(2));k++}if(gt(one,x))throw Error("log domain");let y=logUnit(x);return [a(m(Q(k),l2[0]),y[0]),a(m(Q(k),l2[1]),y[1])]}
 const S0=40000000n,R0=1000000000n,K=Q(25000001,1000000),n0=252n,D0=n0**4n,h=Q(500001,1000000),rhoHi=Q(405001,1000000);
 const d=[["R0",Q(D0/4n),Q(R0)],["S0",Q(D0/100n),Q(S0)],["aspect",s(K,Q(25)),Q(24,S0)],["ceil radius",s(rhoHi,Q(81,200)),Q(1,n0**3n)],["cell area",m(Q(157,50),p(s(Q(81,200),v(a(one,Q(n0*n0)),Q(2n*n0**3n))),2)),Q(51,100)],["count ratio",Q(519,1000),a(a(a(m(Q(22,7),p(rhoHi,2)),v(m(Q(2),rhoHi),Q(n0))),v(m(Q(2),rhoHi),Q(n0**3n))),Q(1,n0**4n))],["capacity ratio",Q(52),m(Q(519,1000),a(Q(100),Q(99,S0)))],["R cubic",Q(n0,4),a(Q(62999,1000),Q(3,4n*n0**3n))],["rho <= S/6",Q(n0,100),a(m(Q(6),rhoHi),Q(1,n0**3n))],["center radius",m(Q(2),m(s(h,Q(1,2)),p(m(Q(81,200),Q(n0**3n)),2))),one],["log over R",Q(1,1000000),Q(4000,62999n*n0*n0)],["endpoint error",Q(52,100000),m(Q(2,25),a(v(rhoHi,Q(62999,1000)),Q(1,1000000)))],["count log",Q(3,1000000),a(Q(2,1000000),Q(3,R0))],["m <= 1.17 S",Q(117,100),a(Q(7,6),Q(1,S0))],["lower aspect",Q(250001,10000),K],["log R loss",Q(13863,10000),a(m(Q(2),l2[1]),Q(3,4n*R0))],["log R upper",m(Q(2),l2[0]),Q(13862,10000)],["log rho upper",log(v(one,rhoHi))[0],Q(90386,100000)],["log R lower guard",s(log(Q(D0))[0],Q(13863,10000)),Q(2)],["raw loss",Q(58004,10000),a(a(Q(3294,1000),m(Q(56,1250),Q(250001,10000))),m(Q(999997,1000000),Q(13863,10000)))]];
 for(const [name,x,y] of d)if(!gt(x,y))throw Error("guard "+name);
 const q=16,band=[];let total=0n;for(let i=3*q;i<25*q;i++){let b=a(h,Q(q,i-q));if(!gt(one,b))continue;let L=floor(log(v(one,b))[0]);if(L<=0n)throw Error("band log");total+=L;band.push({i,b:str(b),logLower1e8:L.toString()})}
 const bandFactor=v(m(s(Q(1,q),Q(1,S0)),s(one,Q(1,S0))),p(K,2)),B=m(bandFactor,Q(total,scale));
 const eta=m(s(one,Q(1,S0)),s(one,Q(2,S0)));
 const H=Q(floor(log(Q(2500,117))[0]),scale);
 const F1=m(v(eta,p(K,2)),H);
 const F2=m(v(m(eta,s(Q(2),Q(3,S0))),m(Q(6),p(K,2))),s(Q(100,117),Q(1,25)));
 const F=a(F1,F2),gain=a(B,F),gainFloor=Q(floor(gain,1000000n),1000000);
 const P=[7,11,13,17,19,23,29,31,37,41];let ten=zero;const prime=[];for(let x of P){let L=Q(floor(log(Q(x))[0]),scale);let c=s(v(one,m(K,Q(x*x))),Q(2,R0));if(!gt(c,zero))throw Error("ten positivity");let z=m(c,L);ten=a(ten,z);prime.push({p:x,logLower:str(L),massLower1e9:floor(z,1000000000n).toString()})}
 const tenFloor=Q(floor(ten,1000000n),1000000);
 const allPrimes=[2,3,5,...P];let cols=zero;for(let x of allPrimes){let t=zero;for(let k=2;k<=6;k++)t=a(t,Q(1,BigInt(x)**BigInt(k)));const f=s(v(t,Q(52)),Q(5,R0));if(!gt(f,zero))throw Error("column positivity");cols=a(cols,m(f,Q(floor(log(Q(x))[0]),scale)))}
 if(!gt(cols,Q(1386,100000)))throw Error("column floor");
 const upperConst=Q(105807,100000);
 const base=a(Q(-90386,100000),a(m(Q(1,25),s(Q(90386,100000),Q(47724,10000))),Q(523,1000000)));
 if(!gt(neg(upperConst),base))throw Error("base");
 function gap(n,dir){let D=BigInt(n)**4n,R=D/4n,L=log(Q(D))[dir],l=log(Q(2))[dir];
 return [m(Q(199997,1000000),L),m(Q(1,4),l),Q(-57103,10000),Q(4659,625000),Q(-16895455,625000n*D),Q(6931,1000000),Q(-2,R),tenFloor,Q(1386,100000),upperConst,gainFloor].reduce(a,zero)}
 const rows=[256,255,254,253,252,251].map(n=>({n,D:(BigInt(n)**4n).toString(),marginFloor1e9:floor(gap(n,0),1000000000n).toString(),marginCeil1e9:(-floor(neg(gap(n,1)),1000000000n)).toString()}));
 if(!gt(gap(252,0),zero)||gt(gap(251,1),zero))throw Error("endpoint");
 return {guardD0:D0.toString(),guards:d.map(([name,x,y])=>({name,margin:str(s(x,y))})),bandCount:band.length,band,bandTotalLower1e8:total.toString(),radialLower1e9:floor(B,1000000000n).toString(),factorialFirstLower1e9:floor(F1,1000000000n).toString(),factorialSecondLower1e9:floor(F2,1000000000n).toString(),combinedSaving:str(gainFloor),tenPrimeLower:str(tenFloor),prime,selectionLower1e9:floor(cols,1000000000n).toString(),baselineUpperConstant:str(upperConst),rows,scope:"Exact scalar guards for paper-level source extension at D >= 252^4; below-domain 251 is scalar diagnostic only."}
}
console.log(JSON.stringify(phase433(),null,2));
