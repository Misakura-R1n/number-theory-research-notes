import P647Wheel

namespace P647ContinuousWheel
open P647Reduction P647Wheel

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

def remaining : List ℕ := [0, 6, 9, 12, 17, 18, 34, 37, 43, 57, 63, 69, 74, 85, 88, 91, 94, 114, 119, 120, 131, 139, 142, 145, 148, 170, 171, 176, 190, 196, 199, 205, 207, 221, 224, 227, 247, 256, 264, 272, 309]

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
  ⟨1, 17, by decide, by decide, by decide, count_via [1, 17] (by decide) (by decide) (by decide) (by decide)⟩,
  ⟨1, 19, by decide, by decide, by decide, count_via [1, 19] (by decide) (by decide) (by decide) (by decide)⟩,
  ⟨1, 323, by decide, by decide, by decide, count_via [1, 17] (by decide) (by decide) (by decide) (by decide)⟩,
  ⟨2, 34, by decide, by decide, by decide, count_via [1, 2, 17] (by decide) (by decide) (by decide) (by decide)⟩,
  ⟨2, 38, by decide, by decide, by decide, count_via [1, 2, 19] (by decide) (by decide) (by decide) (by decide)⟩,
  ⟨2, 646, by decide, by decide, by decide, count_via [1, 2, 17] (by decide) (by decide) (by decide) (by decide)⟩,
  ⟨3, 51, by decide, by decide, by decide, count_via [1, 3, 17] (by decide) (by decide) (by decide) (by decide)⟩,
  ⟨3, 57, by decide, by decide, by decide, count_via [1, 3, 19] (by decide) (by decide) (by decide) (by decide)⟩,
  ⟨3, 969, by decide, by decide, by decide, count_via [1, 3, 17] (by decide) (by decide) (by decide) (by decide)⟩,
  ⟨4, 68, by decide, by decide, by decide, count_via [1, 2, 4, 17] (by decide) (by decide) (by decide) (by decide)⟩,
  ⟨4, 76, by decide, by decide, by decide, count_via [1, 2, 4, 19] (by decide) (by decide) (by decide) (by decide)⟩,
  ⟨4, 1292, by decide, by decide, by decide, count_via [1, 2, 4, 17] (by decide) (by decide) (by decide) (by decide)⟩,
  ⟨5, 85, by decide, by decide, by decide, count_via [1, 5, 17, 85] (by decide) (by decide) (by decide) (by decide)⟩,
  ⟨5, 95, by decide, by decide, by decide, count_via [1, 5, 19, 95] (by decide) (by decide) (by decide) (by decide)⟩,
  ⟨5, 1615, by decide, by decide, by decide, count_via [1, 5, 17, 19] (by decide) (by decide) (by decide) (by decide)⟩,
  ⟨6, 102, by decide, by decide, by decide, count_via [1, 2, 3, 6, 17] (by decide) (by decide) (by decide) (by decide)⟩,
  ⟨6, 114, by decide, by decide, by decide, count_via [1, 2, 3, 6, 19] (by decide) (by decide) (by decide) (by decide)⟩,
  ⟨6, 1938, by decide, by decide, by decide, count_via [1, 2, 3, 6, 17] (by decide) (by decide) (by decide) (by decide)⟩,
  ⟨7, 2261, by decide, by decide, by decide, count_via [1, 7, 17, 19, 119] (by decide) (by decide) (by decide) (by decide)⟩,
  ⟨8, 136, by decide, by decide, by decide, count_via [1, 2, 4, 8, 17, 34] (by decide) (by decide) (by decide) (by decide)⟩,
  ⟨8, 152, by decide, by decide, by decide, count_via [1, 2, 4, 8, 19, 38] (by decide) (by decide) (by decide) (by decide)⟩,
  ⟨8, 2584, by decide, by decide, by decide, count_via [1, 2, 4, 8, 17, 19] (by decide) (by decide) (by decide) (by decide)⟩,
  ⟨9, 153, by decide, by decide, by decide, count_via [1, 3, 9, 17, 51, 153] (by decide) (by decide) (by decide) (by decide)⟩,
  ⟨9, 171, by decide, by decide, by decide, count_via [1, 3, 9, 19, 57, 171] (by decide) (by decide) (by decide) (by decide)⟩,
  ⟨9, 2907, by decide, by decide, by decide, count_via [1, 3, 9, 17, 19, 51] (by decide) (by decide) (by decide) (by decide)⟩,
  ⟨10, 170, by decide, by decide, by decide, count_via [1, 2, 5, 10, 17, 34, 85] (by decide) (by decide) (by decide) (by decide)⟩,
  ⟨10, 190, by decide, by decide, by decide, count_via [1, 2, 5, 10, 19, 38, 95] (by decide) (by decide) (by decide) (by decide)⟩,
  ⟨10, 3230, by decide, by decide, by decide, count_via [1, 2, 5, 10, 17, 19, 34] (by decide) (by decide) (by decide) (by decide)⟩,
  ⟨11, 3553, by decide, by decide, by decide, count_via [1, 11, 17, 19, 187, 209, 323] (by decide) (by decide) (by decide) (by decide)⟩,
  ⟨12, 204, by decide, by decide, by decide, count_via [1, 2, 3, 4, 6, 12, 17, 34] (by decide) (by decide) (by decide) (by decide)⟩,
  ⟨12, 228, by decide, by decide, by decide, count_via [1, 2, 3, 4, 6, 12, 19, 38] (by decide) (by decide) (by decide) (by decide)⟩,
  ⟨12, 3876, by decide, by decide, by decide, count_via [1, 2, 3, 4, 6, 12, 17, 19] (by decide) (by decide) (by decide) (by decide)⟩,
  ⟨13, 4199, by decide, by decide, by decide, count_via [1, 13, 17, 19, 221, 247, 323, 4199] (by decide) (by decide) (by decide) (by decide)⟩,
  ⟨14, 4522, by decide, by decide, by decide, count_via [1, 2, 7, 14, 17, 19, 34, 38, 119] (by decide) (by decide) (by decide) (by decide)⟩,
  ⟨15, 4845, by decide, by decide, by decide, count_via [1, 3, 5, 15, 17, 19, 51, 57, 85] (by decide) (by decide) (by decide) (by decide)⟩,
  ⟨16, 2584, by decide, by decide, by decide, count_via [1, 2, 4, 8, 17, 19, 34, 38, 68, 76] (by decide) (by decide) (by decide) (by decide)⟩,
  ⟨18, 342, by decide, by decide, by decide, count_via [1, 2, 3, 6, 9, 18, 19, 38, 57, 114, 171] (by decide) (by decide) (by decide) (by decide)⟩,
  ⟨24, 408, by decide, by decide, by decide, count_via [1, 2, 3, 4, 6, 8, 12, 17, 24, 34, 51, 68, 102, 136] (by decide) (by decide) (by decide) (by decide)⟩,
  ⟨30, 9690, by decide, by decide, by decide, count_via [1, 2, 3, 5, 6, 10, 15, 17, 19, 30, 34, 38, 51, 57, 85, 95, 102] (by decide) (by decide) (by decide) (by decide)⟩,
  ⟨45, 14535, by decide, by decide, by decide, count_via [1, 3, 5, 9, 15, 17, 19, 45, 51, 57, 85, 95, 153, 171, 255, 285, 323, 765, 855, 969, 1615, 2907, 4845, 14535] (by decide) (by decide) (by decide) (by decide)⟩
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
