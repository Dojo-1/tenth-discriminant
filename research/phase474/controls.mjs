function replay(){
  function check(ok){if(!ok) throw Error("failed control")}
  function gap(R,S,p){
    const q=R/p, t=q*(q+1n)/2n, u=q*(q+1n)*(2n*q+1n)/6n
    const F=R*q-p*t, Q=R*(2n*t-q)-p*(2n*u-t)
    const V=R*S*q-(R+p*S)*t+p*u
    const T=R*(R-1n)/2n, M=T*(2n*R-1n)/3n
    const net=M-p*p*Q, raw=net+(2n*S-1n)*p*(p*(F+R)-T)
    check(q<=S && 2n*V===(2n*S-1n)*F-Q && net>=0n && net<=2n*T*p)
    return {F,Q,V,raw,net}
  }
  let tests=0
  for(let R=1n;R<=60n;R++)for(let p=1n;p<=R+1n;p++)for(const S of [R/p,R/p+2n]){
    let f=0n,b=0n,v=0n
    for(let r=0n;r<R;r++){
      f+=r/p;b+=(r/p)**2n
      for(let j=0n;j<S;j++)v+=j<r/p?j:r/p
    }
    const {F,Q,V}=gap(R,S,p)
    check(f===F && b===Q && v===V);tests++
  }
  const rows=[]
  for(const R of [100000n,1000000n,10000000n]){
    const S=R/28n,W=R*R*S, composite=new Uint8Array(Number(R))
    let count=0,raw=0,net=0,cap=0
    for(let i=2;i<composite.length;i++){
      if(composite[i])continue
      for(let j=i*i;j<composite.length;j+=i)composite[j]=1
      if(i<=10000)continue
      const p=BigInt(i),g=gap(R,S,p),w=Math.log(i)/Number(W*p*p)
      count++;raw+=w*Number(g.raw);net+=w*Number(g.net);cap+=w*Number(R*(R-1n)*p)
    }
    check(0<net && net<=cap && cap<raw)
    rows.push({R:Number(R),S:Number(S),count,raw:raw.toPrecision(8),net:net.toPrecision(8),cap:cap.toPrecision(8)})
  }
  return {tests,rows}
}
console.log(JSON.stringify(replay(),null,2))
