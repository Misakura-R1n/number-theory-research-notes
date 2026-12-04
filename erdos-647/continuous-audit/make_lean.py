from pathlib import Path
import json
from audit import factor_small, divisors_from_factors

data = json.loads(Path(__file__).with_name("wheel.json").read_bytes())
rows = data["excluded"]
pairs = sorted({(j,d) for r,j,d,t in rows})
entries = []
for j, d in pairs:
    nums = divisors_from_factors(factor_small(d))[: (j+2)//2 + 1]
    entries.append(f"  ⟨{j}, {d}, by decide, by decide, by decide, "
                   f"count_via {nums} (by decide) (by decide) (by decide) (by decide)⟩")
template = '''import P647Wheel

namespace P647ContinuousWheel
open P647Reduction P647Wheel

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

def remaining : List ℕ := REMAINING

private theorem count_via {d j : ℕ} (ds : List ℕ) (hd : d ≠ 0)
    (hnd : ds.Nodup) (hdiv : ds.all (fun a => decide (a ∣ d)) = true)
    (hcard : j+2 < 2*ds.length) : j+2 < 2*d.divisors.card := by
  have hs : ds.toFinset ⊆ d.divisors := by
    intro a ha
    exact Nat.mem_divisors.mpr ⟨of_decide_eq_true (List.all_eq_true.mp hdiv a
      (List.mem_toFinset.mp ha)), hd⟩
  have hle := Finset.card_le_card hs
  rw [List.toFinset_card_of_nodup hnd] at hle
  omega

private structure Witness where
  j : ℕ
  d : ℕ
  positive : 0 < j
  divides : d ∣ 116396280
  square : d^2+j < 10^22
  many : j+2 < 2*d.divisors.card

private def witnesses : List Witness := [
ENTRIES
]

private def matchesResidue (r : ℕ) (w : Witness) : Bool :=
  decide ((360360*r) % w.d = w.j % w.d)

private theorem coverage : ∀ r : Fin 323,
    remaining.contains r.val || witnesses.any (matchesResidue r.val) = true := by decide

theorem remaining_of_good {n : ℕ} (hn : 10^22 ≤ n) (hg : Good n) :
    n/360360 % 323 ∈ remaining := by
  obtain ⟨k, hk⟩ := necessary_modulus (by omega : 24 < n) hg
  have hkq : n / 360360 = k := by omega
  rw [hkq]
  let r := k % 323
  have hr : r < 323 := Nat.mod_lt _ (by decide)
  rcases Bool.or_eq_true_iff.mp (coverage ⟨r, hr⟩) with good | bad
  · exact List.contains_iff_mem.mp good
  · obtain ⟨w, _, hw⟩ := List.any_eq_true.mp bad
    have he : 360360*r ≡ w.j [MOD w.d] := of_decide_eq_true hw
    have hdecomp : n = 360360*r + 116396280*(k/323) := by
      dsimp [r]
      have := Nat.mod_add_div k 323
      omega
    have hmultiple : w.d ∣ 116396280*(k/323) := dvd_mul_of_dvd_left w.divides _
    have heq : 360360*r ≡ n [MOD w.d] := by
      conv_rhs => rw [hdecomp]
      simpa using (Nat.ModEq.refl (360360*r)).add hmultiple.zero_modEq_nat
    have hsize := w.square
    have hjn : w.j ≤ n := by omega
    have hdn : w.d ∣ n-w.j := (Nat.modEq_iff_dvd' hjn).mp (he.symm.trans heq)
    have hb := twice_divisors_le_of_square_lt hdn (by omega : w.d^2 < n-w.j)
    have hp := (good_iff_offsets (by omega : 0 < n)).mp hg w.j w.positive hjn
    have hc := w.many
    omega

#print axioms P647ContinuousWheel.remaining_of_good

end P647ContinuousWheel
'''
Path(__file__).with_name("P647ContinuousWheel.lean").write_text(
    template.replace("REMAINING", str(data["remaining"])).replace("ENTRIES", ",\n".join(entries)),
    encoding="utf8")

