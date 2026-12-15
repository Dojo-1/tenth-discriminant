function residual455(){
 const gcd=(a,b)=>{if(a<0n)a=-a;while(b)[a,b]=[b,a%b];return a},Q=(n,d=1n)=>{n=BigInt(n);d=BigInt(d);if(d<=0n)throw Error("denom");const g=gcd(n,d);return[n/g,d/g]};
 const a=(x,y)=>Q(x[0]*y[1]+y[0]*x[1],x[1]*y[1]),m=(x,y)=>Q(x[0]*y[0],x[1]*y[1]),s=(x,y)=>a(x,Q(-y[0],y[1])),v=(x,y)=>{if(y[0]<=0n)throw Error("div");return Q(x[0]*y[1],x[1]*y[0])},gt=(x,y)=>x[0]*y[1]>y[0]*x[1],fl=(x,T)=>x[0]*T/x[1];
 const K=Q(25000002,1000000),one=Q(1),zero=Q(0),T=1000000000n,P=[7,11,13,17,19,23],L=[1945910,2397895,2564949,2833213,2944438,3135494];
 function log(x,N){let k=0n;while(gt(x,Q(2))){x=v(x,Q(2));k++}if(gt(one,x))throw Error("log domain");function unit(y){let z=v(s(y,one),a(y,one)),z2=m(z,z),u=z,L=zero;for(let i=0;i<N;i++){L=a(L,v(u,Q(2*i+1)));u=m(u,z2)}L=m(Q(2),L);return [L,a(L,v(m(Q(2),u),m(Q(2*N+1),s(one,z2))))]}let y=unit(x),z=unit(Q(2));return[a(y[0],m(Q(k),z[0])),a(y[1],m(Q(k),z[1]))]}
 const rows=P.map((p,i)=>{const c=a(s(s(v(s(one,Q(1,1000000)),K),Q(p,1875)),Q(1,p)),v(s(Q(25,3),Q(1,2000000)),Q(p*p)));let f=Q(L[i],1000000);if(!gt(c,zero)||gt(f,log(Q(p),8)[0]))throw Error("residual guard");return {p,logFloor:L[i],floor1e9:fl(m(c,f),T).toString()}});
 const sum=rows.reduce((z,x)=>z+BigInt(x.floor1e9),0n);
 const lD=log(Q(1600000000),8),la=log(Q(1000000,405501),8);
 if(!gt(lD[0],Q(211932,10000))||!gt(Q(211933,10000),lD[1])||!gt(la[0],Q(9026,10000))||!gt(Q(9027,10000),la[1]))throw Error("log certificates");
 if(!gt(Q(sum,T),Q(17014,100000)))throw Error("residual sum");
 const small=[3,5].map(p=>m(s(v(s(one,Q(1,1000000)),K),Q(p,1875)),Q(p===3?1098612:1609437,1000000))).reduce(a,zero);
 if(!gt(small,Q(10227,100000)))throw Error("small35");
 return {rows,sum:sum.toString(),small35Floor1e12:fl(small,10n**12n).toString(),logD:["21.1932","21.1933"],logInvRadius:["0.9026","0.9027"],residualFloor1e9:sum.toString(),scope:"Exact new aspect-ratio rational floor checks; same Phase452 rampResidual, not additional mass."};
}
console.log(JSON.stringify(residual455(),null,2));
