from math import gcd
from pathlib import Path
from sympy import divisors, divisor_count

HERE = Path(__file__).resolve().parent


def square_witness(m, p, i):
    return min((d*d+j, j, d)
               for j in range(1, min(70, m*i)+1)
               for d in divisors(gcd(m*p, m*i-j))
               if 2*divisor_count(d)>j+2)


def small_witness(n):
    return min((d,j) for j in range(1,min(n,70))
               for d in divisors(n-j) if divisor_count(d)>j+2)


def build():
    out = ["""import P647Reduction

namespace P647Wheel
open P647Reduction

private theorem mirror_obstruction {n d j : ℕ} (hg : Good n)
    (hj : 0 < j) (hd : d ∣ n-j) (hs : d^2 < n-j)
    (hc : j+2 < 2*d.divisors.card) : False := by
  have hlt : j < n := by omega
  have h1 := (good_iff_offsets (by omega : 0 < n)).mp hg j hj hlt.le
  have h2 := twice_divisors_le_of_square_lt hd hs
  omega

private theorem divisor_obstruction {n d j : ℕ} (hg : Good n)
    (hj : 0 < j) (hjn : j < n) (hd : d ∣ n-j)
    (hc : j+2 < d.divisors.card) : False := by
  have h1 := (good_iff_offsets (by omega : 0 < n)).mp hg j hj hjn.le
  have h2 := Finset.card_le_card (Nat.divisors_subset_of_dvd (by omega : n-j ≠ 0) hd)
  omega
"""]
    m = 24
    chain = []
    for p in (3,5,7,11,13):
        name = f"lift_{m}_{p}"
        chain.append(name)
        out.extend([f"private theorem {name} {{n : ℕ}} (_hn : 24 < n) (hg : Good n) (hm : {m} ∣ n) : {m*p} ∣ n := by",
                    "  obtain ⟨k, hk⟩ := hm",
                    f"  have hbound := Nat.mod_lt k (by decide : 0 < {p})",
                    f"  have hsplit := Nat.mod_add_div k {p}",
                    "  have hr : "+" ∨ ".join(f"k % {p} = {i}" for i in range(p))+" := by omega",
                    "  rcases hr with "+" | ".join(["hr"]*p),
                    f"  · exact ⟨k/{p}, by omega⟩"])
        for i in range(1,p):
            threshold, j, d = square_witness(m,p,i)
            small = [n for n in range(m*i,threshold+1,m*p) if n>24]
            out.extend([f"  · have hd : {d} ∣ n-{j} := by",
                        f"      refine ⟨{m*p//d} * (k/{p}) + {(m*i-j)//d}, ?_⟩",
                        f"      omega", "    exfalso",
                        f"    by_cases hs : {d*d} < n-{j}",
                        f"    · exact mirror_obstruction hg (j := {j}) (by decide) hd (by simpa using hs) (by decide)"])
            if not small:
                out.append("    · omega")
                continue
            out.append("    · have he : "+" ∨ ".join(f"n = {n}" for n in small)+" := by omega")
            if len(small)>1:
                out.append("      rcases he with "+" | ".join(["h"]*len(small)))
            for n in small:
                divisor, shift = small_witness(n)
                out.extend(["      "+"· rw [h] at hg" if len(small)>1 else "      rw [he] at hg",
                            ("        " if len(small)>1 else "      ")+f"exact divisor_obstruction hg (d := {divisor}) (j := {shift}) (by decide) (by decide) (by decide) (by decide)"])
        out.append("")
        m *= p
    out.extend(["theorem necessary_modulus {n : ℕ} (hn : 24 < n) (hg : Good n) : 360360 ∣ n := by",
                "  have h0 := twentyfour_dvd_of_good hn hg"])
    for i, name in enumerate(chain, 1):
        out.append(f"  have h{i} := {name} hn hg h{i-1}")
    out.extend([f"  exact h{len(chain)}","","end P647Wheel"])
    (HERE/"P647Wheel.lean").write_text("\n".join(out)+"\n", encoding="utf-8")


if __name__ == "__main__":
    build()
