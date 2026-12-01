// Phase392 exact bounded controls; run with Node.js >= 18.
// Direct expansion versus lifted ordinary derivation; BigInt exact arithmetic.
function phase392Check(){
  const assert=(cond,msg)=>{if(!cond)throw Error(msg)};
  const pow=(a,n)=>a**BigInt(n);
  const fac=n=>{let v=1n;for(let i=2;i<=n;i++)v*=BigInt(i);return v};
  const choose=(n,k)=>fac(n)/(fac(k)*fac(n-k));
  const fall=(n,j)=>j>n?0n:fac(n)/fac(n-j);
  const pair=(x,y)=>[BigInt(x),BigInt(y)];
  const add=(a,b)=>[a[0]+b[0],a[1]+b[1]];
  const scale=(a,k)=>a.map(v=>v*k);
  const mul=(a,b,D)=>[a[0]*b[0]-D*a[1]*b[1],a[0]*b[1]+a[1]*b[0]];
  const power=(a,n,D)=>{let b=pair(1,0);while(n){if(n%2)b=mul(b,a,D);n=Math.floor(n/2);if(n)a=mul(a,a,D)}return b};
  const div=(a,n)=>{assert(a.every(v=>v%n===0n),"nonintegral quotient");return a.map(v=>v/n)};
  const eq=(a,b)=>a.every((v,i)=>v===b[i]);
  const mod=(a,p)=>((a%p)+p)%p;
  const w=(j,p)=>{let s=0;for(let d=p*p;d<=j;d*=p)s+=Math.floor(j/d);return s};
  const direct=(p,D,z,a,b,k,l,j)=>{
    const W=[z[0],-z[1]];let sum=pair(0,0);
    for(let t=0;t<=k;t++)for(let u=0;u<=l;u++){
      let r=a+p*(k-t),s=b+t+p*p*(l-u)+u;
      if(j>r)continue;
      sum=add(sum,scale(mul(power(z,r-j,D),power(W,s,D),D),((t+u)%2?-1n:1n)*choose(k,t)*choose(l,u)*fall(r,j)));
    }
    return div(sum,pow(BigInt(p),k+l));
  };
  // Independent lifted ordinary derivation on Z^a q^k, with W and h fixed.
  const deriv=(terms,p)=>{
    const out=new Map();const put=(a,k,c)=>{const key=a+","+k;out.set(key,(out.get(key)||0n)+c)};
    for(const [key,c] of terms){const [a,k]=key.split(",").map(Number);
      if(a)put(a-1,k,c*BigInt(a));
      if(k)put(a+p-1,k-1,c*BigInt(k));
    }return out;
  };
  const evaluate=(terms,z,q,D)=>{let s=pair(0,0);for(const [key,c] of terms){const [a,k]=key.split(",").map(Number);s=add(s,scale(mul(power(z,a,D),power(q,k,D),D),c))}return s};
  let checked=0,reflection=0,sharp=0;
  for(const [p,Dnum] of [[3,7],[3,19],[3,43],[5,3],[5,7],[7,1]]){
    const D=BigInt(Dnum),P=BigInt(p);
    for(const z of [pair(0,0),pair(1,0),pair(1,1),pair(-2,1),pair(2,-1)]){
      const W=[z[0],-z[1]];
      const q=div(add(power(z,p,D),scale(W,-1n)),P);
      const h=div(add(power(W,p*p,D),scale(W,-1n)),P);
      for(const [a,b,k,l] of [[0,0,1,0],[1,2,2,1],[2,1,p+1,2],[0,0,p,0]]){
        let terms=new Map([[a+","+k,1n]]);
        const constpart=mul(power(W,b,D),power(h,l,D),D);
        for(let j=0;j<=a+p*k+1;j++){
          const actual=direct(p,D,z,a,b,k,l,j),via=mul(evaluate(terms,z,q,D),constpart,D);
          assert(eq(actual,via),"ordinary-jet mismatch "+[p,Dnum,a,b,k,l,j]);
          assert(actual.every(v=>v%pow(P,w(j,p))===0n),"column valuation failed");
          if(j===p){const expected=k===0?pair(0,0):scale(mul(mul(power(z,a,D),power(q,k-1,D),D),constpart,D),-BigInt(k));
            assert(actual.every((v,i)=>mod(v-expected[i],P)===0n),"p-th derivation identity failed");reflection++;}
          if(a===0&&b===0&&k===p&&l===0&&j===p*p){assert(actual[1]===0n&&actual[0]%P===0n&&actual[0]%(P*P)!==0n,"sharpness failed");sharp++;}
          checked++;terms=deriv(terms,p);
        }
      }
    }
  }
  let splitRejected=false;try{const z=pair(0,1),D=19n;div(add(power(z,5,D),pair(0,1)),5n)}catch(e){splitRejected=true}
  assert(splitRejected,"split counterexample failed");
  const D=322n**4n+15n,R=D/4n,J=R/25n,n=R*J;
  const radiusGuard=r=> (25n*r)**4n>=11n**4n*D**3n;
  let lo=0n,hi=D;while(lo<hi){const m=(lo+hi)/2n;if(radiusGuard(m))hi=m;else lo=m+1n;}const rho=lo;
  const isqrt=v=>{let lo=0n,hi=v+1n;while(hi-lo>1n){const m=(lo+hi)/2n;if(m*m<=v)lo=m;else hi=m}return lo};
  const yMax=isqrt(rho*rho/D);let Q=0n;for(let y=-yMax;y<=yMax;y++)Q+=2n*isqrt(rho*rho-D*y*y)+1n;
  assert(rho===14689950n&&Q===6538432431n,"source count mismatch");
  const C=2n*Q,k=n/C,r=n%C,p=3n;
  let sumW=0n,wk=0n;for(let d=p*p;d<=k;d*=p){const a=k/d,b=k%d;sumW+=d*a*(a-1n)/2n+a*b;wk+=k/d}
  const index=C*sumW+r*wk;assert(index===531970273119810229251132n,"production exact index floor mismatch");
  const gcd=(a,b)=>{a=a<0n?-a:a;b=b<0n?-b:b;while(b)[a,b]=[b,a%b];return a};
  const f=(a,b=1)=>{a=BigInt(a);b=BigInt(b);const g=gcd(a,b);return[a/g,b/g]};
  const plus=(x,y)=>f(x[0]*y[1]+y[0]*x[1],x[1]*y[1]);
  const times=(x,y)=>f(x[0]*y[0],x[1]*y[1]);
  const neg=x=>[-x[0],x[1]];
  const minus=(x,y)=>plus(x,neg(y));
  const gain=(a,b,l)=>times(l,minus(times(times(f(2,13),a),f(399,10000)),times(f(2,100000000),plus(a,f(b)))));
  const gain3=gain(f(4,27),2,f(1098,1000)),gain5=gain(f(1,25),1,f(1609,1000));
  const g=plus(gain3,gain5),target=f(13,10000);
  assert(minus(g,target)[0]>0n,"uniform gain threshold failed");
  const logD=times(f(4),minus(f(5707,1000),f(1,300)));
  const base=[times(f(199997,1000000),logD),f(-57193,10000),f(6931,40000),f(4659,625000),f(6931,1000000),f(873747,250000000),f(4821,5000),f(-1,100000),f(-1,1000000)].reduce(plus,f(0));
  const gap=plus(base,target);assert(gap[0]>0n,"conditional 300 scalar margin failed");
  const weak=minus(f(1,100),plus(f(521,74000),f(1,9000)));assert(weak[0]>0n,"74-cube endpoint budget failed");
  const Dbad=300n**4n+1n,Rbad=Dbad/4n;
  assert(Rbad**4n<75n**4n*Dbad**3n,"75 cube negative control failed");
  const str=x=>x.map(String).join("/");
  return {checkedOrdinaryJets:checked,checkedPthDerivation:reflection,sharpP2Columns:sharp,splitRejected,source:{D:String(D),R:String(R),J:String(J),rho:String(rho),Q:String(Q),n:String(n),indexFloor:String(index),gramFloor:String(2n*index),normalizedScale:String(R*R*J)},exactUniformGain:str(g),conditional300Gap:str(gap),weakenedRadiusBudget:str(weak),old75CubeGuardCounterexample:String(Dbad)};
}
console.log(JSON.stringify(phase392Check(), null, 2));
