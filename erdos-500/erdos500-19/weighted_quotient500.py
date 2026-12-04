"""Direct 0-1 model of weighted tetrahedron-free substitutions of any finite order."""
import argparse
from itertools import combinations, combinations_with_replacement, permutations
from math import comb
from pathlib import Path
import json
import numpy as np
from scipy.optimize import Bounds, LinearConstraint, milp
from scipy.sparse import coo_matrix
from multipartite500 import turan


def model(weights,threshold,seconds,resize=False):
    w=tuple(weights);colors=range(len(w))
    weights=[];names=[];index={}
    def variable(key,cost):
        index[key]=len(weights)
        names.append(key);weights.append(cost)
        return index[key]
    edges={e:variable(('edge',)+e,w[e[0]]*w[e[1]]*w[e[2]]) for e in combinations(colors,3)}
    arcs={(i,j):variable(('arc',i,j),comb(w[i],2)*w[j]) for i,j in permutations(colors,2) if w[i]>1}
    sinks={i:variable(('inside',i),turan(w[i])) for i in colors if w[i]>2}
    rows=[];cols=[];coeff=[];rhs=[]
    def le(variables,values,target):
        r=len(rhs);rows.extend([r]*len(variables));cols.extend(variables);coeff.extend(values);rhs.append(target)
    def ban(indices):le(indices,[1]*len(indices),len(indices)-1)
    for i,j in combinations(colors,2):
        if (i,j) in arcs and (j,i) in arcs:ban([arcs[i,j],arcs[j,i]])
    for e,j in edges.items():
        for i in e:
            if w[i]>1:ban([j]+[arcs[i,h] for h in e if h!=i])
    for q in combinations(colors,4):
        ban([edges[e] for e in combinations(q,3)])
    for i,j in arcs:
        if i in sinks:ban([arcs[i,j],sinks[i]])
    # Order twin-weight colors by the number of selected quotient triples that contain them.
    for i in colors:
        if i and w[i]==w[i-1]:
            positive=[v for e,v in edges.items() if i in e and i-1 not in e]
            negative=[v for e,v in edges.items() if i-1 in e and i not in e]
            le(positive+negative,[1]*len(positive)+[-1]*len(negative),0)
    if resize:
        if sum(w)!=19:
            raise ValueError('the lower-order bounds are certified here for order 19 only')
        for u in neighboring_weights(w):
            cap=turan(sum(u))
            if threshold>=574 and sum(u)==18 and all(a<=b for a,b in zip(u,w)):
                cap=485
            differences=[]
            for key,original in zip(names,weights):
                kind,*indices=key
                if kind=='edge':
                    i,j,k=indices; new=u[i]*u[j]*u[k]
                elif kind=='arc':
                    i,j=indices; new=comb(u[i],2)*u[j]
                else:
                    new=turan(u[indices[0]])
                differences.append(new-original)
            ids=[i for i,value in enumerate(differences) if value]
            le(ids,[differences[i] for i in ids],cap-threshold)
    le(list(range(len(weights))),[-x for x in weights],-threshold)
    A=coo_matrix((coeff,(rows,cols)),shape=(len(rhs),len(weights))).tocsc()
    opt=milp(np.zeros(len(weights)),integrality=np.ones(len(weights)),bounds=Bounds(0,1),
             constraints=LinearConstraint(A,-np.inf,rhs),
             options={'time_limit':seconds,'threads':1})
    record=dict(weights=w,threshold=threshold,status=opt.message,nodes=getattr(opt,'mip_node_count',None),resize=resize)
    if opt.x is None:return record
    x=np.rint(opt.x).astype(int)
    assert np.all(A@x<=rhs) and np.all((x==0)|(x==1))
    record['score']=int(x@weights)
    record['selected']=[name for name,take in zip(names,x) if take]
    return record


def neighboring_weights(w):
    # The same selected types give a tetrahedron-free construction at every
    # weight vector, with a fresh balanced construction inside each active sink.
    vectors=set()
    for drop,add in [(1,0),(2,0),(3,0),(2,1),(3,1)]:
        for minus in combinations_with_replacement(range(len(w)),drop):
            base=list(w)
            for i in minus:base[i]-=1
            if min(base)<0:continue
            if add==0:
                vectors.add(tuple(base));continue
            for j in range(len(w)):
                if j in minus:continue
                u=base.copy();u[j]+=1;vectors.add(tuple(u))
    return sorted(vectors)


if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('weights',type=int,nargs='+')
    p.add_argument('--seconds',type=float,default=30);p.add_argument('--increment',type=int,default=1)
    p.add_argument('--out',type=Path);p.add_argument('--resize',action='store_true');args=p.parse_args()
    r=model(args.weights,turan(sum(args.weights))+args.increment,args.seconds,args.resize)
    print(r,flush=True)
    if args.out:args.out.write_text(json.dumps(r))
