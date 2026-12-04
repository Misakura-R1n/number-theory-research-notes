import csv
import json
import math
from pathlib import Path

import numpy as np

HERE = Path(__file__).resolve().parent
WIDTH = 10**12
LOW = 10**22
HIGH = LOW + WIDTH
W = 116396280
B = 360360
T0 = LOW//W
LENGTH = HIGH//W - T0 + 1
CHUNK = 96
SHIFTS = (1,2,3,4,5,6,8,9,10,12,18,20,24)
ROOTS = json.loads((HERE.parent/"continuous-audit"/"wheel.json").read_bytes())["remaining"]


def codes(root):
    start = W*T0 + B*root
    out = np.zeros(LENGTH, dtype=np.int64)
    for q in range(2,65522):
        for j in SHIFTS:
            if q <= j:
                continue
            step = W//j
            target = 1-start//j
            g = math.gcd(q,step)
            if target % g:
                continue
            m = q//g
            k = target//g * pow(step//g,-1,m) % m
            zone = out[k::m]
            zone[zone==0] = 32*q+j
        if not q % 10 and out.all():break
    if not out.all():
        k = next(i for i, c in enumerate(out) if not c)
        raise ValueError(f"no witness for {start+W*k}")
    result = list(map(int,out))
    for k, c in enumerate(result):
        j = c%32
        q = c//32
        n = start+W*k
        assert n>j and (n-j)%(q*j)==0 and (q*j)**2<n-j and q>j
        assert j in SHIFTS and 4*sum(j%a==0 for a in range(1,j+1))>j+2
    return result


def join_proof(blocks):
    if len(blocks)==1:
        name, length = blocks[0]
        return name,length
    left, a = join_proof(blocks[:len(blocks)//2])
    right, b = join_proof(blocks[len(blocks)//2:])
    return f"(join (a := {a}) (b := {b}) {left} {right})",a+b


def write_lane(root, src, sample=False):
    name = f"FormalLane{root:03d}" if not sample else "FormalSample"
    lines = ["import FormalCommon", "", f"namespace {name}", "open P647FormalWindow", "",
             "set_option maxRecDepth 8192", "set_option maxHeartbeats 2000000", "",
             "-- The least significant 21 bits encode the first witness, 32*q + j.",
             "-- Each successive index increases n by 116396280.", ""]
    blocks=[]
    for k in range(0,len(src),CHUNK):
        values = src[k:k+CHUNK]
        packed = sum(value<<(21*i) for i,value in enumerate(values))
        size = len(values)
        local = f"block{k//CHUNK}"
        n = W*(T0+k)+B*root
        lines += [f"private theorem {local} : Covered {n} {W} {size} :=",
                  f"  block_sound (data := 0x{packed:x}) (by decide)", ""]
        blocks.append((local,size))
    network, size = join_proof(blocks)
    lines += [f"theorem lane : Covered {W*T0+B*root} {W} {size} :=", f"  {network}", "",
              f"end {name}"]
    (HERE/(name+".lean")).write_text("\n".join(lines)+"\n",encoding="utf8")


def main():
    stats = []
    with (HERE/"witnesses.csv").open("w",encoding="ascii",newline="") as f:
        writer=csv.writer(f)
        writer.writerow(["r","k","j","q"])
        for root in ROOTS:
            src = codes(root)
            if root == 0:write_lane(0,src[:CHUNK],True)
            write_lane(root,src)
            writer.writerows((root,k,c%32,c//32) for k,c in enumerate(src))
            stats.append({"root":root,"entries":len(src),"max_factor":max(c//32 for c in src)})
    # Group the independent lane proofs to load Mathlib once per group.
    group_names = []
    for first in range(0, len(ROOTS), 14):
        name = f"FormalGroup{first//14}"
        group_names.append(name)
        pieces = ["import FormalCommon\n"]
        for r in ROOTS[first:first+14]:
            lane = (HERE/f"FormalLane{r:03d}.lean").read_text(encoding="utf8")
            pieces.append(lane.removeprefix("import FormalCommon\n"))
        (HERE/(name+".lean")).write_text("\n".join(pieces),encoding="utf8")
    lines = [f"import {name}" for name in group_names]
    lines += ["","namespace P647FormalWindow", "open P647Reduction P647Wheel", "",
              f"private theorem cover_lanes (r : ℕ) (hr : r ∈ P647ContinuousWheel.remaining) :",
              f"    Covered ({B}*r + {W}*{T0}) {W} {LENGTH} := by",
              "  simp [P647ContinuousWheel.remaining] at hr",
              "  rcases hr with "+ " | ".join(["rfl"]*len(ROOTS))]
    lines += [f"  · exact FormalLane{r:03d}.lane" for r in ROOTS]
    lines += ["",f"theorem excluded_interval {{n : ℕ}} (hl : {LOW} ≤ n) (hu : n ≤ {HIGH}) :",
              "    ¬ P647Reduction.Good n := by", "  intro h",
              "  obtain ⟨k, hk⟩ := necessary_modulus (by omega) h",
              f"  have hr := P647ContinuousWheel.remaining_of_good (n := n) (by omega) h",
              f"  have hq : n/{B} = k := by omega", "  rw [hq] at hr",
              "  have hsplit := Nat.mod_add_div k 323",
              "  have hrbd := Nat.mod_lt k (by decide : 0 < 323)",
              f"  have hmin : {T0} ≤ k/323 := by omega",
              f"  have hmax : k/323-{T0} < {LENGTH} := by omega",
              "  have himpossible := cover_lanes (k%323) hr _ hmax",
              f"  have he : {B}*(k%323)+{W}*{T0}+{W}*(k/323-{T0}) = n := by omega",
              "  exact himpossible (he.symm ▸ h)", "",
              "#print axioms P647FormalWindow.excluded_interval", "", "end P647FormalWindow"]
    (HERE/"FormalWindow.lean").write_text("\n".join(lines)+"\n",encoding="utf8")
    stats={"low_inclusive":LOW,"high_inclusive":HIGH,"t0":T0,"lane_length":LENGTH,
           "number_of_records":LENGTH*len(ROOTS),"lanes":stats}
    (HERE/"certificate-summary.json").write_text(json.dumps(stats,indent=2),encoding="utf8")
    print(LENGTH*len(ROOTS),len(ROOTS),LENGTH,max(r["max_factor"] for r in stats["lanes"]))


if __name__ == "__main__":
    main()

