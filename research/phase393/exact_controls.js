// Phase393 independently evaluated BigInt rational log and source guards. Node >=18.
function exact393(){
 const abs=a=>a<0n?-a:a; const gcd=(a,b)=>{a=abs(a);b=abs(b);while(b){let c=a%b;a=b;b=c}return a};
 const f=(a,b=1)=>{a=BigInt(a);b=BigInt(b);if(b<0n){a=-a;b=-b}let g=gcd(a,b);return[a/g,b/g]};
 const add=(a,b)=>f(a[0]*b[1]+b[0]*a[1],a[1]*b[1]), neg=a=>[-a[0],a[1]],sub=(a,b)=>add(a,neg(b)),mul=(a,b)=>f(a[0]*b[0],a[1]*b[1]),div=(a,b)=>f(a[0]*b[1],a[1]*b[0]),pow=(a,n)=>f(a[0]**BigInt(n),a[1]**BigInt(n)),le=(a,b)=>sub(b,a)[0]>=0n, str=a=>a.map(String).join("/"),assert=(b,m)=>{if(!b)throw Error(m)};
 const sum=a=>a.reduce(add,f(0));
 const odd=(z,N)=>{let lo=sum(Array.from({length:N},(_,i)=>mul(f(2,2*i+1),pow(z,2*i+1))));return[lo,add(lo,div(mul(f(2,2*N+1),pow(z,2*N+1)),sub(f(1),pow(z,2))))]};
 const bounds=(x,k,N)=>{let y=div(x,f(2n**BigInt(k))), z=div(sub(y,f(1)),add(y,f(1)));assert(le(f(1),y)&&!le(f(2),y),"binary range");let a=odd(f(1,3),N),b=odd(z,N);return a.map((v,i)=>add(mul(f(k),v),b[i]))};
 const logTests=[[f(288),8,f(56629,10000),f(56630,10000)],[f(287),8,f(56594,10000),f(56595,10000)],[f(2),1,f(693147,1000000),f(693148,1000000)],[f(1000000,440001),1,f(8209,10000),f(8211,10000)]];
 for(let [x,k,l,u] of logTests){let [a,b]=bounds(x,k,8);assert(le(l,a)&&le(b,u),"log enclosure "+str(x))}
 const a=f(999997,1000000), K=f(250001,10000), A=sum([f(3294,1000),mul(f(56,1250),K),mul(a,f(13863,10000))]);
 assert(le(A,f(58004,10000)),"arithmetic envelope");
 const U=sum([mul(f(24,25),f(8209,10000)),mul(f(2,25),f(23862,10000)),f(-3,1000000),f(-51,100000)]);
 assert(le(f(9784,10000),U),"analytic envelope");
 const gap=(log,log2)=>sum([mul(sub(a,f(4,5)),mul(f(4),log)),f(-57103,10000),mul(f(1,4),log2),f(4659,625000),f(6931,1000000),f(873747,250000000),f(9899,10000)]);
 const positive=sum([gap(f(56629,10000),f(6931,10000)),f(-1,100000),f(-1,1000000)]);
 const negative=gap(f(56595,10000),f(6932,10000));assert(positive[0]>0n&&negative[0]<0n,"scalar margins");
 assert(le(f(1),mul(f(1,1000000),f(288n**3n))),"radius ceil");
 assert(le(f(4),mul(f(70,1000000),f(288n**2n))),"log D/R guard");
 assert(le(mul(f(2,25),f(6301,1000000)),f(51,100000)),"endpoint");
 assert(le(add(f(3,100000000),f(2,1000000)),f(3,1000000)),"count log");
 // Analytic padded-cardinality bound using r<=.6t^3; after dividing by t^2:
 // pi*r^2/t^2 + 2r + 2*r/t^2 + 1 <= (1.44+1.2/t+1.2/t^3+1/t^4)D.
 // Use the weaker actual coefficient from pinned source, checked separately in the Lean candidate.
 const isqrt=n=>{let l=0n,h=n+1n;while(h-l>1n){let m=(l+h)/2n;if(m*m<=n)l=m;else h=m}return l};
 const source=D=>{let l=0n,h=D;while(h-l>1n){let m=(l+h)/2n;if((25n*m)**4n>=11n**4n*D**3n)h=m;else l=m}let rho=h,R=D/4n,S=R/25n,Y=isqrt(rho*rho/D),Q=0n;for(let y=-Y;y<=Y;y++)Q+=2n*isqrt(rho*rho-D*y*y)+1n;
 assert(Q<=4n*D&&Q>2n*(R-1n)+(S-1n),"source cardinality");
 assert(rho<R&&rho>=10n&&10000n*R<=250001n*S,"source dimensions");
 assert((1000000n*rho)**4n<=440001n**4n*D**3n,"thin radius");
 assert(R**4n>=70n**4n*D**3n,"70 cube guard");
 return{D:String(D),R:String(R),S:String(S),rho:String(rho),Q:String(Q),positivityMargin:String(Q-2n*(R-1n)-(S-1n))}};
 const cases=[288n**4n,288n**4n+1n,288n**4n+3n,289n**4n+7n,300n**4n+1n,322n**4n+15n,1000n**4n+3n].map(source);
 return{logCertificates:logTests.length,arithmeticConstant:str(A),directUpperSaving:str(U),positive288Margin:str(positive),negative287UpperMargin:str(negative),cases};
}
console.log(JSON.stringify(exact393(),null,2));
