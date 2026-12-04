"""Necessary finite flag constraints for a candidate with exactly 221 edges on 14 vertices."""
from itertools import combinations, permutations
from math import comb
from pathlib import Path
import json
import sys

import numpy as np
from scipy.optimize import linprog

TRIPLES = tuple(combinations(range(6), 3))
INDEX = {edge: i for i, edge in enumerate(TRIPLES)}
PERMS = tuple(permutations(range(6)))
BIT_ORDERS = np.array([[INDEX[tuple(sorted(perm[i] for i in edge))] for edge in TRIPLES]
                       for perm in PERMS], dtype=np.int32)


def all_labelings(mask):
    return (mask >> BIT_ORDERS) & 1


def deletion_bounds(masks):
    root_edges = tuple(combinations(range(4),3))
    pos = lambda t: INDEX[tuple(sorted(t))]
    root_indices = [pos(t) for t in root_edges]
    result = np.zeros((len(masks), 4, 16))
    for i, mask in enumerate(masks):
        flags = all_labelings(int(mask))
        codes = flags[:,root_indices] @ (1 << np.arange(4))
        for count, extremal in enumerate((174,136,102,75), start=1):
            # Expected number of edges lost when deleting the first count roots,
            # conditional on an ordered injection of our four-root test.
            lost = np.zeros(720, dtype=np.int32)
            for edge in root_edges:
                if min(edge) < count:
                    lost += flags[:,pos(edge)]
            for a,b in combinations(range(4),2):
                if a < count:
                    lost += 10 * flags[:,pos((a,b,4))]
            for a in range(count):
                lost += 45 * flags[:,pos((a,4,5))]
            result[i,count-1] = np.bincount(codes,weights=(221-extremal)-lost,minlength=16)/720
    return result.reshape(len(masks),-1).T


def model_frequencies(masks):
    # The 220-edge cyclic model has classes of sizes 4,5,5.
    lookup = {}
    for i, mask in enumerate(masks):
        edgeflags = all_labelings(int(mask))
        for value in np.unique(edgeflags @ (1 << np.arange(20))):
            lookup[int(value)] = i
    freq = np.zeros(len(masks))
    for size0 in range(5):
        for size1 in range(6):
            size2 = 6-size0-size1
            if not 0 <= size2 <= 5:
                continue
            zones = [0]*size0+[1]*size1+[2]*size2
            mask = 0
            for i, tri in enumerate(TRIPLES):
                counts = [sum(zones[t]==z for t in tri) for z in range(3)]
                if max(counts)==1 or any(counts[z]==2 and counts[(z+1)%3]==1 for z in range(3)):
                    mask |= 1<<i
            freq[lookup[mask]] += comb(4,size0)*comb(5,size1)*comb(5,size2)/comb(14,6)
    assert abs(freq.sum()-1)<1e-10
    assert abs(freq @ np.array([int(m).bit_count() for m in masks])/20 - 220/364)<1e-12
    return freq


def normalize(A,b):
    A,b=np.asarray(A,dtype=float),np.asarray(b,dtype=float)
    scale = np.maximum(np.abs(A).max(axis=1),np.abs(b))
    assert np.all((scale > 0) | (b==0))
    scale = np.where(scale>0,scale,1)
    return A/scale[:,None],b/scale


def load_data():
    from flag_six import six_types, gram_blocks
    from flag_exact import linear_data
    masks=six_types()
    blocks=gram_blocks(masks)
    Aeq,beq,Aub,bub=linear_data(masks)
    extra=deletion_bounds(masks)
    Aeq,beq=normalize(Aeq,beq)
    Aub,bub=normalize(np.vstack((Aub,extra)),np.r_[bub,np.zeros(len(extra))])
    freq=model_frequencies(masks)
    for key,Q in blocks.items():
        mat=np.einsum('i,ijk->jk',freq,Q)
        if np.linalg.eigvalsh(mat).min() < -1e-9:
            raise RuntimeError(f'Invalid PSD constraint on known construction: {key}')
    print(f'{len(masks)} types, {len(beq)} equations, {len(bub)} inequalities, PSD block sizes',
          {key: Q.shape[1] for key,Q in blocks.items()}, flush=True)
    return masks,blocks,Aeq,beq,Aub,bub


def run(iterations):
    masks,blocks,Aeq,beq,Aub,bub=load_data()
    cuts=[]
    history=[]
    for iteration in range(iterations+1):
        all_A=np.vstack([Aub,*cuts]) if cuts else Aub
        all_b=np.r_[bub,np.zeros(len(all_A)-len(Aub))]
        res=linprog(np.zeros(len(masks)), A_ub=all_A,b_ub=all_b,A_eq=Aeq,b_eq=beq,
                    method='highs', bounds=(0,None),
                    options={'primal_feasibility_tolerance':1e-9,'dual_feasibility_tolerance':1e-9})
        if not res.success:
            history.append({'step':iteration,'solver':res.message})
            break
        spectrum={}
        newcuts=[]
        for key,arrays in blocks.items():
            target=np.einsum('i,ijk->jk',res.x,arrays)
            values,vectors=np.linalg.eigh(target)
            spectrum[key]=float(values.min())
            for col in np.where(values < -1e-8)[0]:
                # Integer directions define genuine necessary linear constraints.
                v=np.rint(vectors[:,col]*2**16)
                row=-np.einsum('i,kij,j->k',v,arrays,v,optimize=True)
                scale=np.max(np.abs(row))
                if scale and row@res.x>1e-10*scale:
                    newcuts.append(row/scale)
        history.append({'step':iteration,'rows':len(all_b),'cuts':len(newcuts),'minimum_eigenvalue':spectrum})
        if iteration%10==0 or not newcuts:
            print(iteration,len(all_b),min(spectrum.values()),len(newcuts),flush=True)
        if not newcuts:
            break
        cuts.append(np.array(newcuts))
    print(history[-1],flush=True)
    Path('flag-sdp-progress.json').write_text(json.dumps(history,indent=1)+'\n',encoding='utf8')
    if res.success:
        np.savez_compressed('flag-relaxed-point.npz',masks=masks,weights=res.x)


if __name__=='__main__':
    run(int(sys.argv[1]) if len(sys.argv)>1 else 20)

