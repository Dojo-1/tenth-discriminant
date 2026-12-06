// Phase394 independent lifted polynomial, shifted precision, and compressed index controls.
// Node >=18, exact BigInt; the final presentation-only logarithm is floating point.
function phase394ShiftedControls(){
 const assert=(x,m)=>{if(!x)throw Error(m)}, pow=(x,n)=>x**BigInt(n);
 const w=(j,p)=>{let a=0;for(let d=p*p;d<=j;d*=p)a+=Math.floor(j/d);return a};
 const weight=(j,p)=>{let a=0n;for(let d=p*p;d<=j;d*=p)a+=j/d;return a};
 const fac=n=>{let a=1n;for(let i=2;i<=n;i++)a*=BigInt(i);return a},choose=(n,k)=>fac(n)/(fac(k)*fac(n-k));
 const add=(a,b)=>[a[0]+b[0],a[1]+b[1]],scale=(a,c)=>a.map(v=>v*c);
 const mul=(a,b,D)=>[a[0]*b[0]-D*a[1]*b[1],a[0]*b[1]+a[1]*b[0]];
 const qp=(a,n,D)=>{let b=[1n,0n];for(let k=0;k<n;k++)b=mul(b,a,D);return b};
 const div=(a,d)=>{assert(a.every(v=>v%d===0n),"nonintegral");return a.map(v=>v/d)};
 const jet=(r,s,j,z,D)=>j>r?[0n,0n]:scale(mul(qp(z,r-j,D),qp([z[0],-z[1]],s,D),D),fac(r)/fac(r-j));
 const lift=(z,p,D)=>{let W=[z[0],-z[1]],P=BigInt(p);return [W,div(add(qp(z,p,D),scale(W,-1n)),P),div(add(qp(W,p*p,D),scale(W,-1n)),P)]};
 const deriv=(T,p)=>{let N=new Map(),put=(a,k,c)=>{let x=a+","+k;N.set(x,(N.get(x)||0n)+c)};for(let [x,c] of T){let [a,k]=x.split(",").map(Number);if(a)put(a-1,k,c*BigInt(a));if(k)put(a+p-1,k-1,c*BigInt(k))}return N};
 const evalPoly=(T,z,q,D)=>{let v=[0n,0n];for(let [x,c] of T){let [a,k]=x.split(",").map(Number);v=add(v,scale(mul(qp(z,a,D),qp(q,k,D),D),c))}return v};
 const direct=(p,D,z,a,b,k,l,j)=>{let v=[0n,0n];for(let t=0;t<=k;t++)for(let u=0;u<=l;u++){let r=a+p*(k-t),s=b+t+p*p*(l-u)+u;v=add(v,scale(jet(r,s,j,z,D),((t+u)%2?-1n:1n)*choose(k,t)*choose(l,u)))}return div(v,pow(BigInt(p),k+l))};
 let pairOracle=0,polyCoefficients=0,shiftChecks=0,necessity=null;
 for(let r=0;r<10;r++)for(let s=0;s<10;s++){
   let p=3,D=7n,k=Math.min(Math.floor(r/p),9-s),l=Math.floor(s/9),a=r-p*k,b=s-9*l,T=new Map([[a+","+k,1n]]);
   for(let j=0;j<11;j++){
     let d=pow(3n,w(j,p));for(let c of T.values()){assert(c%d===0n,"universal coeff");polyCoefficients++}
     for(let x=0;x<5;x++){let z=[BigInt(x),1n], [W,q,h]=lift(z,p,D);let actual=mul(evalPoly(T,z,q,D),mul(qp(W,b,D),qp(h,l,D),D),D);
       let expected=direct(p,D,z,a,b,k,l,j);assert(actual.every((v,i)=>v===expected[i]),"independent lifted source mismatch");pairOracle++}
     T=deriv(T,p);
   }
 }
 for(const [p,D] of [[3,7n],[3,19n],[5,3n],[5,7n],[7,1n]]){
   for(const [a,b,k,l] of [[0,0,p+1,0],[1,1,p+2,1],[2,1,p+1,2],[0,2,2*p,1]]){
     let T=new Map([[a+","+k,1n]]),P=BigInt(p);
     for(let j=0;j<=a+p*k+1;j++){
       let v=w(j,p),factor=pow(P,v);for(let c of T.values()){assert(c%factor===0n,"coefficient divisibility");polyCoefficients++}
       const normalized=z=>{let [W,q,h]=lift(z,p,D);return mul(evalPoly(T,z,q,D),mul(qp(W,b,D),qp(h,l,D),D),D)};
       for(let z of [[0n,1n],[1n,1n],[-2n,1n]]){
         let initial=normalized(z);for(let s=1;s<=3;s++){
           let m=v+s,mod=pow(P,m),step=pow(P,s+1);
           let after=normalized([z[0]+step,z[1]-step]);
           assert(after.every((x,i)=>(x-initial[i])%mod===0n),"shifted precision failure");shiftChecks++;
           if(v>0&&!necessity){
             let bad=normalized([z[0]+pow(P,s),z[1]]);
             if(bad.some((x,i)=>(x-initial[i])%mod!==0n))necessity={p,D:String(D),a,b,k,l,j,w:v,m,point:z.map(String),oneDigitLessShift: String(pow(P,s)),difference:bad.map((x,i)=>String(x-initial[i]))};
           }
         }
       }
       T=deriv(T,p);
     }
   }
 }
 assert(necessity!==null,"expected one-digit-less hostile witness not found");
 // Exact production ellipse used in Phase387/392. Only geometry and certified bounds,
 // not determinant evaluation or class-number-one assumption.
 const D=322n**4n+15n,p=3n,R=D/4n,J=R/25n,n=R*J;
 const isqrt=x=>{let l=0n,h=x+1n;while(h-l>1n){let m=(l+h)/2n;if(m*m<=x)l=m;else h=m}return l};
 let lo=0n,hi=D;while(hi-lo>1n){let m=(lo+hi)/2n;if((25n*m)**4n>=11n**4n*D**3n)hi=m;else lo=m}const rho=hi,Y=isqrt(rho*rho/D);
 const slices=[];let Q=0n;for(let y=-Y;y<=Y;y++){let x=isqrt(rho*rho-D*y*y);slices.push([y,x]);Q+=2n*x+1n}
 const counts=[];for(let d=1n;d<=100n;d++){let q=p**(d+1n),M=new Map();for(let [y,x] of slices){let r=((y%q)+q)%q;let prev=M.get(r);if(prev===undefined||x>prev)M.set(r,x)}let c=0n;for(let x of M.values()){let k=2n*x+1n;c+=k<q?k:q}counts.push(c);if(c===Q)break}
 assert(counts[counts.length-1]===Q,"unsaturated counts");
 const sat=BigInt(counts.length),C=2n*Q,k=n/C,r=n%C,m0=weight(k,p);
 const active=m=>{if(m<=0n)return 0n;let l=0n,h=J;while(l<h){let mid=(l+h)/2n;if(weight(mid,p)<m)l=mid+1n;else h=mid}return l};
 let sumW=0n;for(let q=p*p;q<=k;q*=p){let a=k/q,b=k%q;sumW+=q*a*(a-1n)/2n+a*b}
 const col=C*sumW+r*weight(k,p);
 let prefix=0n;for(let d=1n;d<sat;d++)prefix+=2n*(Q-counts[Number(d-1n)])*active(m0-d+1n);
 let tail=0n;
 const positive=x=>x>0n?x:0n;
 const cap=m=>{let x=C*active(m);for(let d=1n;d<sat;d++)x-=2n*(Q-counts[Number(d-1n)])*(active(m-d+1n)-active(m-d));return x};
 for(let m=m0+1n;m<m0+sat;m++)tail+=positive(n-cap(m));
 assert(cap(m0+sat)>=n,"tail cutoff");
 const joint=col+prefix+tail;
 // Independent direct depth sum on small finite instances, including nonsaturated tail,
 // compared with the telescoping expression (not a production determinant).
 let directControls=0;
 for(let P of [2n,3n,5n])for(let L of [13n,37n,81n])for(let N of [3n,17n,59n,130n]){
   const full=4n,cs=[1n,2n,4n],CC=2n*full;if(N>CC*L)continue;
   const W=j=>weight(j,P),Wlist=Array.from({length:Number(L)},(_,i)=>W(BigInt(i)));
   const activeSmall=m=>BigInt(Wlist.filter(v=>v<m).length);
   let baseline=0n,brute=0n;
   for(let m=1n;m<=W(L-1n)+3n;m++){
     baseline+=positive(N-CC*activeSmall(m));let M=0n;for(let v of Wlist)if(v<m){let d=m-v;M+=2n*cs[Number(d>=3n?2n:d-1n)]}brute+=positive(N-M)
   }
   let kk=N/CC,mm=kk<L?W(kk):W(L-1n);
   let pre=0n;for(let d=1n;d<3n;d++)pre+=2n*(full-cs[Number(d-1n)])*activeSmall(mm-d+1n);
   let post=0n;for(let m=mm+1n;m<mm+3n;m++){let M=CC*activeSmall(m);for(let d=1n;d<3n;d++)M-=2n*(full-cs[Number(d-1n)])*(activeSmall(m-d+1n)-activeSmall(m-d));post+=positive(N-M)}
   assert(baseline+pre+post===brute,"telescoping vs direct failure");directControls++;
 }
 // Metric substitution counterexample: same A but non-diagonal trace replacement changes Gram.
 const bdiag=1n*1n+1n*1n,boff=1n*1n+2n*1n*1n+1n*1n;assert(bdiag!==boff,"metric substitution not rejected");
 return{independentSourcePairs:pairOracle,integerPolynomialCoefficientChecks:polyCoefficients,shiftedDepthChecks:shiftChecks,oneDigitLessHostile:necessity,telescopingChecks:directControls,production:{D:String(D),Q:String(Q),R:String(R),J:String(J),slices:slices.length,occupiedCounts:counts.map(String),saturationDepth:String(sat),m0:String(m0),columnFloor:String(col),jointFloor:String(joint),additionalIndex:String(joint-col),prefixCorrection:String(prefix),tailCorrection:String(tail),normalizedAdditionalLog:2*Number(joint-col)*Math.log(3)/Number(R*R*J)}};
}
console.log(JSON.stringify(phase394ShiftedControls(),null,2));
