import {readFileSync} from 'node:fs';
function guard449(rows){
 const gcd=(a,b)=>{if(a<0n)a=-a;while(b)[a,b]=[b,a%b];return a},Q=(n,d=1n)=>{n=BigInt(n);d=BigInt(d);if(d<=0n)throw Error("denom");const g=gcd(n,d);return[n/g,d/g]};
 const a=(x,y)=>Q(x[0]*y[1]+y[0]*x[1],x[1]*y[1]),m=(x,y)=>Q(x[0]*y[0],x[1]*y[1]),s=(x,y)=>a(x,Q(-y[0],y[1])),v=(x,y)=>{if(y[0]<=0n)throw Error("div");return Q(x[0]*y[1],x[1]*y[0])},p=(x,k)=>Q(x[0]**BigInt(k),x[1]**BigInt(k)),gt=(x,y)=>x[0]*y[1]>y[0]*x[1],str=x=>x[0]+"/"+x[1];
 const T=10n**12n,S0=36000000n,R0=915000000n,K=Q(25000001,1000000),one=Q(1),zero=Q(0),e=Q(1,S0),q=64n,A=Q(405001,1000000),n0=246n,D0=n0**4n;
 const fl=(x,sc=T)=>x[0]>=0n?x[0]*sc/x[1]:-((-x[0]*sc+x[1]-1n)/x[1]);
 function log(x,N=24){let k=0n;while(gt(x,Q(2))){x=v(x,Q(2));k++}if(gt(one,x))throw Error("log domain");function unit(y){let z=v(s(y,one),a(y,one)),z2=m(z,z),t=z,L=zero;for(let i=0;i<N;i++){L=a(L,v(t,Q(2*i+1)));t=m(t,z2)}L=m(Q(2),L);return [L,a(L,v(m(Q(2),t),m(Q(2*N+1),s(one,z2))))]}let y=unit(x),z=unit(Q(2));return[a(y[0],m(Q(k),z[0])),a(y[1],m(Q(k),z[1]))]}
 let short=0n,oldSum=0n;
 const newRows=rows.map(w=>{let L=Q(w.logFloor,T),t=Q(w.tangent,1024),V=Q(w.i+1,64);let B=a(m(Q(-2),L),a(v(m(Q(2),t),V),v(p(t,2),p(V,2))));let c=s(s(s(m(Q(2),L),v(p(t,2),V)),v(m(Q(2),p(t,3)),m(Q(3),p(V,2)))),m(e,a(m(Q(2),L),a(v(one,V),v(one,m(Q(2),p(V,2)))))));let f=fl(gt(B,zero)?c:a(c,B));if(f<0n||f>BigInt(w.savingFloor)||gt(L,log(Q(6*w.i,64))[0]))throw Error("short debt");short+=f;oldSum+=BigInt(w.savingFloor);return {i:w.i,shift:w.shift,logFloor:w.logFloor,tangent:w.tangent,savingFloor:f.toString(),oldSavingFloor:w.savingFloor}});
 if(oldSum!==89172696988771n||newRows.length!==64)throw Error("old receipt");
 const eta=m(s(one,e),s(one,m(Q(2),e))),count=s(one,m(Q(q),e));
 const B=m(v(m(s(Q(1,q),e),s(one,e)),p(K,2)),Q(881789125992839n,T));
 const F1=m(v(m(eta,count),p(K,2)),Q(3053931409349n,T));
 const F2=m(v(m(m(eta,s(Q(2),m(Q(3),e))),count),m(Q(6),p(K,2)),),Q(807682224140n,T));
 const Fshort=m(v(s(Q(1,q),e),p(K,2)),Q(short,T));
 let gain=a(a(B,F1),a(F2,Fshort));
 const recovered=[3,5].map(x=>m(s(v(s(one,e),K),Q(x,1875)),Q(x===3?1098612:1609437,1000000))).reduce(a,zero);
 const rawLoss=a(a(Q(32923,10000),m(Q(56,1250),Q(250001,10000))),m(Q(999997,1000000),Q(13863,10000)));
 const P=[2,3,5,7,11,13,17,19,23,29,31,37,41],L=[693147,1098612,1609437,1945910,2397895,2564949,2833213,2944438,3135494,3367295,3433987,3610917,3713572];
 let column=0n,ten=0n;
 let primeRows=P.map((x,i)=>{let layers=zero;for(let k=2;k<=6;k++)layers=a(layers,Q(1,BigInt(x)**BigInt(k)));let ll=Q(L[i],1000000);if(gt(ll,log(Q(x))[0]))throw Error("prime log");let c=fl(m(s(v(layers,Q(52)),Q(6,1000000000)),ll),1000000000n),h=x>=7?fl(m(s(v(one,m(K,Q(x*x))),Q(2,R0)),ll),1000000000n):0n;column+=c;ten+=h;return {p:x,columnFloor1e9:c.toString(),tenFloor1e9:h.toString()}});
 let checks=[
 ["S0",Q(D0/100n),Q(S0)],["R0",Q(D0/4n),Q(R0)],["aspect",s(K,Q(25)),Q(24,S0)],["radius ceil",s(A,Q(81,200)),Q(1,n0**3n)],
 ["cell debt",Q(2034,1000000),Q(1n+n0*n0,2n*n0**3n)],["cell area",m(Q(314159,100000),p(Q(402966,1000000),2)),Q(51,100)],
 ["count",Q(519,1000),a(a(a(m(Q(22,7),p(A,2)),v(m(Q(2),A),Q(n0))),v(m(Q(2),A),Q(n0**3n))),Q(1,D0))],
 ["capacity",Q(52),m(Q(519,1000),a(Q(100),Q(99,S0)))],["R cubic",Q(n0,4),a(Q(61499,1000),Q(3,4n*n0**3n))],
 ["rho <= S/6",s(Q(n0,100),m(Q(6),A)),Q(1,100)],["center",m(Q(2),m(Q(1,1000000),p(m(Q(81,200),Q(n0**3n)),2))),one],
 ["log over R",Q(1,1000000),Q(2000,61499n*n0*n0)],
 ["rho/R ratio",Q(659,100000),v(A,Q(61499,1000))],
 ["endpoint error",Q(53,100000),m(Q(2,25),Q(6591,1000000))],
 ["count error",Q(3,1000000),a(Q(2,1000000),Q(3,R0))],["raw linear debt",Q(1,10000),Q(19800,R0)],
 ["raw constant",Q(57987,10000),rawLoss],["small35 gain",recovered,Q(10227,100000)],["new geometric sum",gain,Q(29591,1000000)],
 ["column debt",Q(6,1000000000),Q(5,R0)],["column sum",Q(column,1000000000),Q(1386,100000)],["ten sum",Q(ten,1000000000),Q(111,25000)],["D debt",Q(1,100000000),Q(16895455,625000n*D0)],
 ["upper baseline loss",Q(10580686,10000000),Q(105806,100000)],
 ["log lower eight terms",log(Q(D0),8)[0],Q(220213,10000)],
 ["log upper eight terms",Q(220214,10000),log(Q(D0),8)[1]]
 ];
 for(let [name,x,y] of checks)if(!gt(x,y))throw Error("guard "+name);
 function gap(n,dir){let D=BigInt(n)**4n,R=D/4n;return [m(Q(199997,1000000),log(Q(D))[dir]),m(Q(1,4),log(Q(2))[dir]),Q(-569643,100000),Q(4659,625000),Q(-16895455,625000n*D),Q(6931,1000000),Q(-2,R),Q(111,25000),Q(1386,100000),Q(105806,100000),Q(29591,1000000)].reduce(a,zero)}
 let margins=[245,246,247,250].map(n=>({n,D:(BigInt(n)**4n).toString(),floor1e9:fl(gap(n,0),1000000000n).toString(),ceil1e9:(-fl(m(Q(-1),gap(n,1)),1000000000n)).toString()}));
 if(!gt(gap(246,0),zero)||gt(gap(245,1),zero))throw Error("threshold");
 let coarse=[m(Q(199997,1000000),Q(220213,10000)),Q(693147,4000000),Q(-569643,100000),Q(4659,625000),Q(-1,100000000),Q(6931,1000000),Q(-2,R0),Q(111,25000),Q(1386,100000),Q(105806,100000),Q(29591,1000000)].reduce(a,zero);
 if(!gt(coarse,zero))throw Error("coarse");
 return {newShortMass:short.toString(),oldShortMass:oldSum.toString(),radialFloor1e12:fl(B).toString(),longFirstFloor1e12:fl(F1).toString(),longSecondFloor1e12:fl(F2).toString(),shortFloor1e12:fl(Fshort).toString(),geometricFloor1e12:fl(gain).toString(),recovered35Floor1e12:fl(recovered).toString(),rawLoss:str(rawLoss),column:column.toString(),ten:ten.toString(),coarseMargin:str(coarse),coarseMarginFloor1e12:fl(coarse).toString(),margins,guardMargins:checks.map(([name,x,y])=>({name,margin:str(s(x,y))})),newRows,primeRows};
}
const table=JSON.parse(readFileSync(new URL('../phase443/receipt.json',import.meta.url),'utf8'));
console.log(JSON.stringify(guard449(table.rows),null,2));
