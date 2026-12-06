#!/usr/bin/env python3
"""Read exact uploaded source files, run pure worker functions in isolated Node vm,
compare with Python exact arithmetic. No browser rendering or external network."""
import hashlib,json,re,subprocess,sys
from pathlib import Path
from collections import Counter
from hecke_weave import STARS,forms,neighbours,chi,disc,check

def run(root):
    root=Path(root);base=sorted(root.glob('Hecke Dust*.html'),key=lambda p:p.name)
    check(len(base)==4,'expected four HTML files')
    cases=[]
    for f in (1,2,3,5,7,9,12,25,31,47,105):
        Q=forms(f)
        for q in Q[:min(5,len(Q))]:
            for p in (2,3,5,7,11,13,17,19,23,29,37,41,43,47):cases.append([f,list(q),p])
    ps=[2,3,5,7,11,13,17,19,23,29,31,37,41,43,47]
    tasks=[];hashes={}
    for path in base:
        raw=path.read_bytes();s=raw.decode();hashes[path.name]=hashlib.sha256(raw).hexdigest()
        worker=re.search(r'<script id="(engine|life)"[^>]*>(.*?)</script>',s,re.S)
        check(worker is not None,('worker',path.name));name,code=worker.groups()
        if name=='engine':
            expr='JSON.stringify('+json.dumps(ps)+'.map(l=>{const r=processPrime(l,false);return [l,r.cls,r.alg,r.horiz,r.nDesc]}))'
            tasks.append({'name':path.name,'kind':'engine','code':code,'expr':expr})
        else:
            expr='JSON.stringify('+json.dumps(cases)+'.map(([f,q,p])=>{const [a,b,c]=q;const o={a,b,c,f,g:p,x:-b/(2*a),y:Math.sqrt(31)*f/(2*a)};return [f,q,p,neighbours(o).map(z=>[z.f,[z.a,z.b,z.c]])]}))'
            tasks.append({'name':path.name,'kind':'life','code':code,'expr':expr})
        volcano=re.search(r'<script id="volc"[^>]*>(.*?)</script>',s,re.S)
        if volcano:
            tasks.append({'name':path.name,'kind':'volcano','code':volcano.group(1),'expr':'JSON.stringify([[2,4],[3,3],[5,3],[47,1]].map(([p,d])=>[p,volcano(p,d).levels.map(L=>L.map(q=>q.f.map(Number)))]))'})
    # The source contains no user-visible external actions; execute only extracted arithmetic functions,
    # without process, require, fetch, window or browser APIs exposed. VM is a test harness, not a security sandbox.
    js="""const vm=require('node:vm');const fs=require('node:fs');const tasks=JSON.parse(fs.readFileSync(0,'utf8'));let out=[];for(const t of tasks){let ctx=vm.createContext({onmessage:null,postMessage:()=>{},performance:{now:()=>0}});const result=vm.runInContext(t.code+'\\n;'+t.expr,ctx,{timeout:15000});out.push({name:t.name,kind:t.kind,data:JSON.parse(result)});}process.stdout.write(JSON.stringify(out));"""
    got=json.loads(subprocess.run(['node','-e',js],input=json.dumps(tasks),text=True,capture_output=True,check=True,timeout=60).stdout)
    totals=Counter();rows=[]
    for item in got:
        n=0
        if item['kind']=='engine':
            for p,cls,alg,hor,count in item['data']:
                href=[[STARS.index(r) for g,r in neighbours(q,1,p) if g==1] for q in STARS]
                check([sorted(x) for x in hor]==[sorted(x) for x in href],('JS horizontal',item['name'],p,hor,href))
                check(count==3*(p-chi(p)),('JS descending count',item['name'],p,count))
                if p!=31:check(cls==alg,('JS oracle agreement',item['name'],p,cls,alg))
                n+=1
        elif item['kind']=='life':
            for f,q,p,js in item['data']:
                want=Counter((g,r) for g,r in neighbours(tuple(q),f,p) if g<=1500)
                have=Counter((g,tuple(r)) for g,r in js)
                check(want==have,('JS life',f,q,p,want,have));n+=1;totals['life_neighbor_images']+=sum(have.values())
        else:
            for p,levels in item['data']:
                for depth,qs in enumerate(levels):
                    check(set(map(tuple,qs))==set(forms(p**depth)) and len(qs)==len(forms(p**depth)),('JS volcano',p,depth));n+=1
                    totals['volcano_points']+=len(qs)
        totals[item['kind']]+=n;rows.append({'name':item['name'],'kind':item['kind'],'checks':n})
    lean=next(root.glob('L37_CognifoldOperator*.lean'));hashes[lean.name]=hashlib.sha256(lean.read_bytes()).hexdigest()
    return {'sources':hashes,'checks':dict(totals),'runs':rows,'browser_rendered':False,'lean_compiled':False,'scope':'pure extracted worker and volcano replay; no full artificial life simulation or WebGL rendering'}
if __name__=='__main__':print(json.dumps(run(sys.argv[1] if len(sys.argv)>1 else '/mnt/data'),indent=2))
