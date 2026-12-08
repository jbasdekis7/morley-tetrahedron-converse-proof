#!/usr/bin/env python3
"""Replay the 143,698-node certificate: every leaf is re-checked on its own box in exact integer arithmetic.

`tree.xz` holds one byte per node in preorder, one complete binary tree per canonical start cell.
Bytes 128-133 bisect one of the six coordinates. Every other byte is a terminal test whose data, if any,
is read from `hints.xz` (and, for covered scale grids, from `rectangles.xz`).

Two replays are provided. Both walk the same tree and share the checks of the ordinary, dual, polynomial
and mixed-secant leaves. They differ on the distance leaves:

  guided       native C evaluation of the listed scale rectangles;
  rectangles   an independent arbitrary-precision Python evaluation of the same rectangles.

A replay passes only if every leaf test succeeds, every stream is consumed exactly, and the stream
hashes match the manifest.
"""
import argparse
import itertools
import time
import independent as ind
import rectangles
import native
from common import *
from witness import visits,unpack,DIST

ROOT=Path(__file__).resolve().parents[2]
CERTIFICATE=ROOT/"certificates"/"hybrid"

def run(kind,folder=CERTIFICATE,progress=None):
    raw,hints,meta=unpack(folder)
    points=tuple(tuple(x+8 for x in r) for r in checked.validator.root_tuples())
    assert len(points)==len(set(points))==12496
    assert points==roots()
    assert kind in ("guided","rectangles")
    l=native.guided() if kind=="guided" else None
    old,aff=native.geometry(),native.columns()
    choices=[(r,c) for n in range(1,5) for r in itertools.combinations(range(20),n) for c in itertools.combinations(range(4),n)]
    mat=(ct.c_int64*80)();corners=(ct.c_int64*(12*64))()
    assert len(raw)==meta["nodes"] and len(raw)==2*meta["leaves"]-meta["roots"]
    wdata=b""
    if kind!="native":
        proof_file="rectangles" if kind in ("guided","rectangles") else "distance-hints"
        wdata=lzma.decompress((folder/(proof_file+".xz")).read_bytes())
        assert sha(wdata)==json.loads((folder/(proof_file+".json")).read_bytes())["sha256"]
    w=checked.Stream(wdata)
    used=Counter();comp={};start=time.perf_counter();cpu=time.process_time()
    for at,base,box,src,op,payload in visits(folder,points):
        used["leaves"]+=1
        if src!=box:used["widened"]+=1
        if op==DIST:
            mode,code=payload;ids=[]
            if code==2 and kind!="native":
                last=-1
                for _ in range(w.nat()):last+=1+w.nat();ids.append(last)
            if kind in ("independent","rectangles"):
                key=(src,mode,code,tuple(ids))
                if key not in comp:
                    comp[key]=(rectangles.verify if kind=="rectangles" else ind.verify)(src,mode,code,ids)
                assert comp[key],(at,src,mode,code,ids)
            elif kind=="guided":
                m,n,q,adv,method=MODES[mode];assert method==1
                assert l.guided(*native_box(src),m,n,q,adv,code,(ct.c_int*len(ids))(*ids),len(ids))==1
            else:assert l.dist(*native_box(src),*MODES[mode])==code
            used["distance_"+str(mode)]+=1
        elif op==126:
            h=checked.Stream(payload);W=[h.nat() for _ in range(10)];assert h.pos==len(payload)
            W=[-((z+1)//2) if z%2 else z//2 for z in W]
            b=checked.validator.edge_bounds(tuple(i-8 for i in base),src)
            ss=[checked.validator.scales(tuple(b[e] for e in ii)) for ii in INC]
            good,rev=checked.validator.margin(b,ss,W);assert good>0>=rev;used["polynomial"]+=1
        elif op==127:
            lo,hi,order=native_box(src);h=checked.Stream(payload);n=h.nat();assert 1<=n<=1548;used["mixed_terms"]+=n
            cached={};good=[0]*64;rev=[0]*64
            for _ in range(n):
                t,v=h.nat(),h.nat();k,r=divmod(t,12)
                assert k<=128 and v>0
                if k not in cached:
                    assert aff.anchor_rows(lo,hi,order,k,corners)==1
                    cached[k]=list(corners)
                a=cached[k]
                for j in range(64):
                    good[j]+=v*a[64*r+j];rev[j]+=v*a[64*(r^1)+j]
            assert min(good)>0>=min(rev) and h.pos==len(payload);used["mixed"]+=1
        else:
            assert 0<op<16 and op not in (9,10)
            stage=old.verify_geometry(*native_box(src),op,mat)
            if op==2:
                h=checked.Stream(payload);v=h.nat();assert h.pos==len(payload)
                if v==10625:assert stage==1
                else:
                    assert v<len(choices) and stage==2
                    z=checked.scores(mat,*choices[v]);assert min(z)>=0 and max(z)>0;used["duals"]+=1
            else:assert stage==1 and not payload
            used["ordinary_"+str(op)]+=1
        if progress and used["leaves"]%10000==0:progress(kind,used["leaves"],round(time.perf_counter()-start,1))
    assert used["leaves"]==meta["leaves"] and w.pos==len(wdata)
    digests=dict(tree=sha(raw),original_and_rule_hints=sha(hints))
    if kind!="native":digests["forbidden_bin_hints"]=sha(wdata)
    result=dict(verifier=kind,roots=meta["roots"],nodes=meta["nodes"],tallies=dict(used),
                sha256=digests,
                seconds=round(time.perf_counter()-start,3),cpu=round(time.process_time()-cpu,3),
                distinct_new_proofs=len(comp),streams_consumed=len(digests))
    if l:
        result["distance_sign_calls"],result["unrefuted_full_scale_tuples_tried"]=stats(l)
    if kind=="guided":
        total=(ct.c_uint64*2)();l.guide_counts(total)
        result["row_band_evaluations"],result["rectangle_checks"]=total
    return result

def main():
    p=argparse.ArgumentParser(description=__doc__,formatter_class=argparse.RawDescriptionHelpFormatter)
    p.add_argument("--kind",choices=["guided","rectangles","both"],default="both")
    p.add_argument("--json",type=Path,help="write the results here")
    a=p.parse_args()
    results=[]
    for kind in (["guided","rectangles"] if a.kind=="both" else [a.kind]):
        result=run(kind,progress=lambda *v:print(*v,flush=True))
        print(json.dumps(result,indent=1))
        print("hybrid certificate (%s): PASS (%d nodes, %d leaves)"%(kind,result["nodes"],result["tallies"]["leaves"]))
        results.append(result)
    if a.json:a.json.write_text(json.dumps(results,indent=1)+chr(10),encoding="utf8")

if __name__=="__main__":
    main()
