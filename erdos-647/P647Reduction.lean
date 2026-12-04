import Mathlib

namespace P647Reduction

open ArithmeticFunction.sigma

def Good (n : ℕ) : Prop :=
  (⨆ m : Fin n, (m : ℕ) + σ 0 m) ≤ n + 2

theorem good_iff_offsets {n : ℕ} (hn : 0 < n) :
    Good n ↔ ∀ j : ℕ, 0 < j → j ≤ n → (n - j).divisors.card ≤ j + 2 := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hbd := (Set.finite_range (fun m : Fin n => (m : ℕ) + σ 0 m)).bddAbove
  rw [Good, ciSup_le_iff hbd]
  constructor
  · intro h j hj hjn
    have hlt : n - j < n := by omega
    have e := h ⟨n - j, hlt⟩
    change n - j + σ 0 (n - j) ≤ n + 2 at e
    rw [ArithmeticFunction.sigma_zero_apply] at e
    omega
  · intro h m
    have e := h (n - m.val) (by omega) (by omega)
    rw [Nat.sub_sub_self m.isLt.le] at e
    rw [ArithmeticFunction.sigma_zero_apply]
    omega

theorem good_iff_before_cutoff {n T : ℕ} (hn : 0 < n)
    (hT : ∀ m < n, m.divisors.card ≤ T + 2) :
    Good n ↔ ∀ j : ℕ, 0 < j → j ≤ n → j < T → (n - j).divisors.card ≤ j + 2 := by
  rw [good_iff_offsets hn]
  constructor
  · exact fun h j hj hjn _ => h j hj hjn
  · intro h j hj hjn
    by_cases hsmall : j < T
    · exact h j hj hjn hsmall
    · exact (hT (n-j) (by omega)).trans (by omega)

theorem twice_divisors_le {q k : ℕ} (hq : 0 < q) (hk : q < k) :
    2 * q.divisors.card ≤ (q * k).divisors.card := by
  classical
  have hk0 : 0 < k := by omega
  have hqk0 : q * k ≠ 0 := Nat.mul_ne_zero hq.ne' hk0.ne'
  let e : ℕ ↪ ℕ := ⟨fun d => k * d, fun _ _ h => Nat.eq_of_mul_eq_mul_left hk0 h⟩
  have hdisj : Disjoint q.divisors (q.divisors.map e) := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    obtain ⟨d, hd, rfl⟩ := Finset.mem_map.mp hx'
    have hxle := Nat.le_of_dvd hq (Nat.dvd_of_mem_divisors hx)
    have hdone := Nat.pos_of_mem_divisors hd
    change k * d ≤ q at hxle
    have hkle : k ≤ k * d := by simpa using Nat.mul_le_mul_left k hdone
    omega
  have hsub : q.divisors ∪ q.divisors.map e ⊆ (q * k).divisors := by
    intro x hx
    rcases Finset.mem_union.mp hx with h | h
    · exact Nat.divisors_subset_of_dvd hqk0 (dvd_mul_right q k) h
    · obtain ⟨d, hd, rfl⟩ := Finset.mem_map.mp h
      apply Nat.mem_divisors.mpr
      refine ⟨?_, hqk0⟩
      change k * d ∣ q * k
      rw [Nat.mul_comm q k]
      exact Nat.mul_dvd_mul_left k (Nat.dvd_of_mem_divisors hd)
  have hr := Finset.card_le_card hsub
  rwa [Finset.card_union_of_disjoint hdisj, Finset.card_map, ← two_mul] at hr

theorem twice_divisors_le_of_square_lt {q m : ℕ} (hqm : q ∣ m) (hsq : q ^ 2 < m) :
    2 * q.divisors.card ≤ m.divisors.card := by
  obtain ⟨k, rfl⟩ := hqm
  have hq : 0 < q := by
    by_contra! h
    simp [Nat.eq_zero_of_le_zero h] at hsq
  apply twice_divisors_le hq
  rw [sq] at hsq
  exact Nat.lt_of_mul_lt_mul_left hsq

theorem divisor_count_lt_of_dvd_lt {q m : ℕ} (hqm : q ∣ m) (hlt : q < m) :
    q.divisors.card < m.divisors.card := by
  have hm : m ≠ 0 := by omega
  apply Finset.card_lt_card
  refine ⟨Nat.divisors_subset_of_dvd hm hqm, fun h => ?_⟩
  have hmem : m ∈ m.divisors := Nat.mem_divisors.mpr ⟨dvd_rfl, hm⟩
  exact hlt.not_ge (Nat.divisor_le <| h hmem)

theorem forbid_residue {n j p : ℕ} (hg : Good n) (hj : 0 < j) (hjn : j ∣ n)
    (hp : p.Prime) (hcop : j.Coprime p) (hsq : (j * p) ^ 2 < n - j)
    (hrich : j + 2 < 4 * j.divisors.card) : ¬ Nat.ModEq p j n := by
  intro heq
  have hlt : j < n := by omega
  have hpdvd := (Nat.modEq_iff_dvd' hlt.le).mp heq
  have hjdvd : j ∣ n - j := Nat.dvd_sub hjn dvd_rfl
  have hcount := twice_divisors_le_of_square_lt (hcop.mul_dvd_of_dvd_of_dvd hjdvd hpdvd) hsq
  have hpcount : p.divisors.card = 2 := by
    simpa only [ArithmeticFunction.sigma_zero_apply, pow_one] using
      (ArithmeticFunction.sigma_zero_apply_prime_pow (i := 1) hp)
  rw [hcop.card_divisors_mul, hpcount] at hcount
  have hu := (good_iff_offsets (by omega)).mp hg j hj hlt.le
  omega

theorem twentyfour_dvd_of_good {n : ℕ} (hn : 24 < n) (hg : Good n) : 24 ∣ n := by
  have hoff := (good_iff_offsets (by omega : 0 < n)).mp hg
  have hu1 := hoff 1 (by decide) (by omega)
  have hu2 := hoff 2 (by decide) (by omega)
  have hu4 := hoff 4 (by decide) (by omega)
  have c2 : (2 : ℕ).divisors.card = 2 := by decide
  have c3 : (3 : ℕ).divisors.card = 2 := by decide
  have c4 : (4 : ℕ).divisors.card = 3 := by decide
  have c6 : (6 : ℕ).divisors.card = 4 := by decide
  have c8 : (8 : ℕ).divisors.card = 4 := by decide
  have nn1 : ¬ 2 ∣ n - 1 := by
    intro hd
    have h := twice_divisors_le_of_square_lt hd (by omega)
    omega
  have nn2 : ¬ 3 ∣ n - 1 := by
    intro hd
    have h := twice_divisors_le_of_square_lt hd (by omega)
    omega
  have nn3 : ¬ 4 ∣ n - 2 := by
    intro hd
    have h := twice_divisors_le_of_square_lt hd (by omega)
    omega
  have nn4 : ¬ 6 ∣ n - 2 := by
    intro hd
    have h := divisor_count_lt_of_dvd_lt hd (by omega)
    omega
  have h12 : 12 ∣ n := by
    let r : Fin 12 := ⟨Nat.mod n 12, Nat.mod_lt _ (by decide)⟩
    have cases12 : ∀ a : Fin 12, a.val = 0 ∨ Nat.ModEq 2 1 a.val ∨ Nat.ModEq 3 1 a.val ∨
        Nat.ModEq 4 2 a.val ∨ Nat.ModEq 6 2 a.val := by decide
    have lift {d j : ℕ} (hd : d ∣ 12) (hj : j ≤ n) (he : Nat.ModEq d j r.val) :
        d ∣ n - j :=
      (Nat.modEq_iff_dvd' hj).mp (he.trans ((Nat.mod_modEq n 12).of_dvd hd))
    rcases cases12 r with hz | h | h | h | h
    · exact Nat.dvd_of_mod_eq_zero hz
    · exact (nn1 (lift (by decide) (by omega) h)).elim
    · exact (nn2 (lift (by decide) (by omega) h)).elim
    · exact (nn3 (lift (by decide) (by omega) h)).elim
    · exact (nn4 (lift (by decide) (by omega) h)).elim
  by_contra hf
  have h8 : 8 ∣ n - 4 := by omega
  by_cases hbig : 8 ^ 2 < n - 4
  · have h := twice_divisors_le_of_square_lt h8 hbig
    omega
  · have hsmall : n = 36 ∨ n = 60 := by omega
    rcases hsmall with rfl | rfl
    · exact (by decide : ¬ (36 - 1 : ℕ).divisors.card ≤ 1 + 2) hu1
    · exact (by decide : ¬ (60 - 4 : ℕ).divisors.card ≤ 4 + 2) hu4

end P647Reduction
