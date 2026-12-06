"use strict";
function movingFrames412(){
  const check=(v,m)=>{if(!v)throw Error(m)};
  const gcd=(a,b)=>{if(a<0n)a=-a;if(b<0n)b=-b;while(b)[a,b]=[b,a%b];return a};
  const mod=(a,b)=>((a%b)+b)%b;
  const det=(u,v)=>u[0]*v[1]-u[1]*v[0];
  const add=(a,b)=>[a[0]+b[0],a[1]+b[1]];
  const scale=(a,k)=>[a[0]*k,a[1]*k];
  const abs=a=>a<0n?-a:a;
  const minorPairs=k=>{let out=[];for(let i=0;i<k;i++)for(let j=i+1;j<k;j++)out.push([i,j]);return out};
  function minors(V){return minorPairs(V.length).map(([i,j])=>det(V[i],V[j]))}
  function index(V){return minors(V).reduce(gcd,0n)}
  function member(V,u){let k=index(V);return k!==0n&&V.every(v=>det(v,u)%k===0n)}
  function mulA(A,u){return [A[0][0]*u[0]+A[0][1]*u[1],A[1][0]*u[0]+A[1][1]*u[1]]}
  function id(n){return Array.from({length:n},(_,i)=>Array.from({length:n},(_,j)=>i===j?1n:0n))}
  function matmul(A,B){return A.map(row=>B[0].map((_,j)=>row.reduce((s,x,k)=>s+x*B[k][j],0n)))}
  function right(V,B){return B[0].map((_,j)=>V.reduce((s,v,i)=>add(s,scale(v,B[i][j])),[0n,0n]))}
  let seed=41220261206n;
  const rand=n=>{seed=(1664525n*seed+1013904223n)&0xffffffffn;return Number(seed%BigInt(n))};
  function gauge(n){
    let A=id(n),sign=1n;
    for(let k=0;k<8;k++){
      let i=rand(n),j=(i+1+rand(n-1))%n,kind=rand(3);
      if(kind===0){[A[i],A[j]]=[A[j],A[i]];sign=-sign}
      else if(kind===1){A[i]=A[i].map(x=>-x);sign=-sign}
      else{let t=BigInt(rand(13)-6);A[i]=A[i].map((x,l)=>x+t*A[j][l])}
    }
    return {A,sign}
  }
  function transformMinors(V,B,sign){
    const pairs=minorPairs(V.length),old=minors(V);
    return pairs.map(([i,j])=>sign*pairs.reduce((s,[r,t],k)=>s+old[k]*(B[r][i]*B[t][j]-B[r][j]*B[t][i]),0n));
  }
  function normEq(d,m){
    const out=[],eps=d%2,c=(d+eps)/4;
    for(let y=1;y*y*d<=4*m;y++){
      let t=4*m-d*y*y,x=Math.floor(Math.sqrt(t));
      while((x+1)*(x+1)<=t)x++;while(x*x>t)x--;
      if(x*x!==t||(x-eps*y)%2!==0)continue;
      for(let v of [y,-y]){let a=(x-eps*v)/2;check(a*a+eps*a*v+c*v*v===m,"norm exact");out.push([BigInt(a),BigInt(v)])}
    }
    return out;
  }
  function sf(d){for(let p=2;p*p<=d;p++)if(d%(p*p)===0)return false;return true}
  function fundamental(d){return d%4===3&&sf(d)||d%4===0&&[1,2].includes(d/4%4)&&sf(d/4)}
  function ngcd(a,b){a=Math.abs(a);b=Math.abs(b);while(b)[a,b]=[b,a%b];return a}
  function reduced(a,b,c){while(true){let k=Math.floor((a-b)/(2*a));c+=k*b+k*k*a;b+=2*k*a;if(a>c){[a,b,c]=[c,-b,a];continue}if(a===c&&b<0)b=-b;return[a,b,c].join(",")}}
  function roots(d,N){let eps=d%2,out=[];for(let n=1;n<=N;n++)for(let b=-n+1;b<=n;b++){let c=(b*b+d)/(4*n);if(Number.isInteger(c)&&ngcd(ngcd(n,b),c)===1){let r=((eps+b)/2%n+n)%n;out.push({n,r,oracle:reduced(n,b,c)})}}return out}
  function lattice(d,I,J){let eps=BigInt(d%2),c=(BigInt(d)+eps)/4n,n=BigInt(I.n),m=BigInt(J.n),r=BigInt(I.r),s=mod(eps-BigInt(J.r),m);return [[n*m,0n],[-n*s,n],[-m*r,m],[r*s-c,eps-r-s]]}
  const counts={fields:0,pairs:0,classComparisons:0,representedButDifferent:0,memberChecks:0,frameChecks:0,pluckerChecks:0,composedFrameChecks:0,arbitraryProbeChecks:0,nonunimodularControls:0};
  let maximumCoordinate=0n;
  // No random field selection; all fundamental discriminants <=1000.
  // Twelve deterministic pseudorandom sampled pairs per field plus fixed same and
  // distinct ideal controls. Two independent ambient and generator frames.
  for(let d=5;d<=1000;d++){
    if(!fundamental(d))continue;counts.fields++;
    let roots0=roots(d,32);
    check(roots0.length>0,"root support");
    let pairs=[];
    for(let i=0;i<12;i++){
      let a=rand(roots0.length),b=rand(roots0.length);
      if(a===b&&roots0.length>1)b=(b+1)%roots0.length;
      pairs.push([roots0[a],roots0[b]]);
    }
    for(const [I,J] of pairs){
      const V=lattice(d,I,J),k=BigInt(I.n*J.n);
      check(index(V)===k,"product index");counts.pairs++;
      let [a,b,c,e,f,g]=minors(V);check(a*g-b*f+c*e===0n,"Plucker relation");counts.pluckerChecks++;
      const A=gauge(2),B=gauge(4),C=gauge(2),E=gauge(4);
      const V1=right(V.map(v=>mulA(A.A,v)),B.A),V2=right(V1.map(v=>mulA(C.A,v)),E.A);
      const A2=matmul(C.A,A.A),B2=matmul(B.A,E.A);
      const direct=right(V.map(v=>mulA(A2,v)),B2);
      check(V2.every((v,i)=>v.every((x,j)=>x===direct[i][j])),"frame composition");counts.composedFrameChecks++;
      check(index(V1)===k&&index(V2)===k,"moving index");
      for(const [W,T,sign] of [[V1,B.A,A.sign],[V2,B2,A.sign*C.sign]]){
        let got=minors(W),expected=transformMinors(V,T,sign);
        check(got.every((x,j)=>x===expected[j]),"exterior-square covariance");counts.frameChecks++;
        let [a,b,c,e,f,g]=got;check(a*g-b*f+c*e===0n,"moving Plucker relation");counts.pluckerChecks++;
        for(let v of W)for(let x of v)if(abs(x)>maximumCoordinate)maximumCoordinate=abs(x);
      }
      let candidates=normEq(d,I.n*J.n),same=I.n===J.n&&I.r===J.r;
      let witnessed=false;
      for(let u of candidates){
        let ok=member(V,u);check(ok===member(V1,mulA(A.A,u))&&ok===member(V2,mulA(A2,u)),"membership covariance");counts.memberChecks+=2;
        if(ok)witnessed=true;
      }
      same=same||witnessed;
      check(same===(I.oracle===J.oracle),"independent reduced form class");counts.classComparisons++;
      if(candidates.length&&!same)counts.representedButDifferent++;
      // Probe arbitrary vectors, known lattice vectors and a generator frame
      // whose determinant is not a unit.
      let arbitrary=[BigInt(rand(401)-200),BigInt(rand(401)-200)];
      let inL=V.reduce((s,v)=>add(s,scale(v,BigInt(rand(15)-7))),[0n,0n]);
      check(member(V,inL),"known lattice vector");
      for(let u of [arbitrary,inL]){check(member(V,u)===member(V1,mulA(A.A,u))&&member(V,u)===member(V2,mulA(A2,u)),"general membership");counts.arbitraryProbeChecks+=2}
    }
  }
  // hostile non-unimodular change of generating frame: proper sublattice
  for(let k=1n;k<=32n;k++){
    let V=[[k,0n],[0n,1n],[0n,0n],[0n,0n]],B=id(4);B[1][1]=2n;
    let W=right(V,B),u=[0n,1n];
    check(index(W)===2n*index(V)&&member(V,u)&&!member(W,u),"non-unimodular false gauge");counts.nonunimodularControls++;
  }
  return{scope:"exact BigInt exterior-square gauge covariance on bounded ideal products, reduced form labels only in validation; paper lattice theorem, not Lean proof",seed:"41220261206",dMax:1000,nMax:32,counts,maximumCoordinate:String(maximumCoordinate)};
}
console.log(JSON.stringify(movingFrames412(),null,2));
