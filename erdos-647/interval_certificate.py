from pathlib import Path
import sys
import numpy as np
from sympy import divisor_count

HERE=Path(__file__).resolve().parent
LOW=10**22
M=360360

LEAN = """import P647Wheel

namespace P647Interval
open P647Reduction P647Wheel

private structure Witness where
  divisor : ℕ
  count : ℕ
  count_le : count ≤ divisor.divisors.card

private def test (n : ℕ) (w : Witness) : Bool :=
  let j := n % w.divisor
  decide (0 < j ∧ j + 2 < 2*w.count ∧ w.divisor^2 < n-j)

private theorem test_sound {n : ℕ} {w : Witness} (h : test n w = true) : ¬ Good n := by
  intro hg
  have hh : 0 < n % w.divisor ∧ n % w.divisor + 2 < 2*w.count ∧
      w.divisor^2 < n - n % w.divisor := of_decide_eq_true h
  obtain ⟨hj, hc, hs⟩ := hh
  have he := Nat.mod_add_div n w.divisor
  have hd : w.divisor ∣ n - n % w.divisor := ⟨n/w.divisor, by omega⟩
  have h1 := twice_divisors_le_of_square_lt hd hs
  have h2 := (good_iff_offsets (by omega : 0<n)).mp hg (n % w.divisor) hj (by omega)
  have h3 := w.count_le
  omega

private def run (t : ℕ) : List Witness → Bool
  | [] => true
  | w :: ws => test (360360*t) w && run (t+1) ws

private theorem run_sound {t k : ℕ} {ws : List Witness} (h : run t ws = true)
    (hk : k < ws.length) : ¬ Good (360360*(t+k)) := by
  induction ws generalizing t k with
  | nil => simp at hk
  | cons w ws ih =>
    obtain ⟨hw, hws⟩ := Bool.and_eq_true_iff.mp h
    cases k with
    | zero => simpa using test_sound hw
    | succ k =>
      have hl : k < ws.length := by simpa using hk
      simpa only [show t + (k+1) = t+1+k by omega] using ih hws hl

private def numEntries : List (List Witness) → ℕ
  | [] => 0
  | ws :: rest => ws.length + numEntries rest

private def batches (t : ℕ) : List (List Witness) → Bool
  | [] => true
  | ws :: rest => run t ws && batches (t+ws.length) rest

private theorem batches_sound {blocks : List (List Witness)} {t k : ℕ}
    (h : batches t blocks = true) (hk : k < numEntries blocks) :
    ¬ Good (360360*(t+k)) := by
  induction blocks generalizing t k with
  | nil => simp [numEntries] at hk
  | cons ws rest ih =>
    obtain ⟨hws, hrest⟩ := Bool.and_eq_true_iff.mp h
    by_cases hlt : k < ws.length
    · exact run_sound hws hlt
    · change k < ws.length + numEntries rest at hk
      have hr := ih hrest (k := k-ws.length) (by omega)
      rwa [show t + ws.length + (k-ws.length) = t+k by omega] at hr
"""


def main(width):
    first=LOW//M+1
    count=(LOW+width)//M-first+1
    t=np.arange(first,first+count,dtype=np.int64)
    values=np.zeros(count,dtype=np.int32)
    ds={}
    for d in range(2,3000):
        tau=int(divisor_count(d))
        j=(t%d)*(M%d)%d
        selected=(values==0)&(j>0)&(j+2<2*tau)
        if selected.any():
            ds[d]=tau
            values[selected]=d
        if np.all(values):break
    assert np.all(values)
    out=[LEAN]
    for d,tau in ds.items():
        out.append(f"private def w{d} : Witness := ⟨{d}, {tau}, by decide⟩")
    blocksize=32
    names=[]
    for i in range(0,count,blocksize):
        name=f"b{i//blocksize}"
        names.append(name)
        row=", ".join(f"w{d}" for d in values[i:i+blocksize])
        out.append(f"private def {name} : List Witness := [{row}]")
    out.append("private def blocks : List (List Witness) := ["+", ".join(names)+"]")
    out.extend([f"private theorem verified : batches {first} blocks = true := by decide",
                f"private theorem entry_count : numEntries blocks = {count} := by decide",
                f"theorem excluded_interval {{n : ℕ}} (hl : {LOW} < n) (hu : n ≤ {LOW+width}) : ¬ Good n := by",
                "  intro hg", "  obtain ⟨t, ht⟩ := necessary_modulus (by omega) hg",
                f"  have hbound : t - {first} < numEntries blocks := by rw [entry_count]; omega",
                f"  have h := batches_sound verified hbound", "  apply h",
                f"  rwa [show {first}+(t-{first})=t by omega, ← ht]", "",
                "end P647Interval"])
    (HERE/"P647Interval.lean").write_text("\n".join(out)+"\n",encoding="utf8")
    print("integers",width,"checked multiples",count,"distinct divisors",len(ds))

if __name__=="__main__":
    main(int(sys.argv[1]))
