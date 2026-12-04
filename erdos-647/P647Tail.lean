import P647Reduction

namespace P647Tail

open Finset P647Reduction

private def compensation (p : ℕ) : ℕ :=
  if p < 32 then
    match p with
    | 2 => 263
    | 3 => 39
    | 5 => 10
    | 7 => 5
    | 11 | 13 => 3
    | 17 | 19 | 23 | 29 | 31 => 2
    | _ => 1
  else 1

private theorem compensation_pos (p : ℕ) : 1 ≤ compensation p := by
  by_cases h : p < 32
  · exact (by decide : ∀ q : Fin 32, 1 ≤ compensation q.val) ⟨p, h⟩
  · simp [compensation, h]

private theorem prime_power_base (p a : ℕ) (hp : p.Prime) (ha : a ≤ 6) :
    (a + 1) ^ 5 ≤ compensation p * p ^ a := by
  by_cases h : p < 32
  · have tbl : ∀ q : Fin 32, q.val.Prime → ∀ b : Fin 7,
        (b.val + 1) ^ 5 ≤ compensation q.val * q.val ^ b.val := by decide
    exact tbl ⟨p, h⟩ hp ⟨a, by omega⟩
  · have all : ∀ b : Fin 7, (b.val + 1) ^ 5 ≤ 32 ^ b.val := by decide
    have lo := all ⟨a, by omega⟩
    simp only [compensation, ite_eq_right h, one_mul]
    exact lo.trans (Nat.pow_le_pow_left (by omega) a)

private theorem prime_power_bound (p : ℕ) (hp : p.Prime) (a : ℕ) :
    (a + 1) ^ 5 ≤ compensation p * p ^ a := by
  induction a with
  | zero => exact prime_power_base p 0 hp (by decide)
  | succ a ih =>
    by_cases hs : a + 1 ≤ 6
    · exact prime_power_base p (a+1) hp hs
    · have hdiff : 6 ≤ a := by omega
      obtain ⟨z, rfl⟩ := Nat.exists_eq_add_of_le hdiff
      have hstep : (6 + z + 2) ^ 5 ≤ 2 * (6 + z + 1) ^ 5 := by
        ring_nf
        omega
      calc
        _ ≤ 2 * (6 + z + 1) ^ 5 := hstep
        _ ≤ p * (compensation p * p ^ (6 + z)) := Nat.mul_le_mul hp.two_le ih
        _ = _ := by rw [pow_succ]; ac_rfl

def smallPrimeWeight (m : ℕ) : ℕ :=
  ((range 32).filter (· ∣ m)).prod compensation

private theorem compensation_product_local (m : ℕ) :
    m.primeFactors.prod compensation ≤ smallPrimeWeight m := by
  have hsmall : (m.primeFactors.filter (· < 32)).prod compensation =
      m.primeFactors.prod compensation := Finset.prod_filter_of_ne fun p _ hp => by
    by_contra h
    exact hp (by simp [compensation, h])
  rw [← hsmall]
  apply Finset.prod_le_prod_of_subset_of_one_le₀ _ (fun _ _ => Nat.zero_le _)
    (fun p _ _ => compensation_pos p)
  intro p hp
  obtain ⟨hp, hb⟩ := mem_filter.mp hp
  exact mem_filter.mpr ⟨mem_range.mpr hb, Nat.dvd_of_mem_primeFactors hp⟩

theorem smallPrimeWeight_le (m : ℕ) : smallPrimeWeight m ≤ 147700800 := by
  unfold smallPrimeWeight
  calc
    _ ≤ (range 32).prod compensation :=
      Finset.prod_le_prod_of_subset_of_one_le₀
        (Finset.filter_subset _ _)
        (fun _ _ => Nat.zero_le _) (fun p _ _ => compensation_pos p)
    _ = 147700800 := by decide

theorem divisor_count_fifth_power_local (m : ℕ) :
    m.divisors.card ^ 5 ≤ smallPrimeWeight m * m := by
  by_cases hm : m = 0
  · simp [hm]
  rw [Nat.card_divisors hm, ← Finset.prod_pow]
  calc
    _ ≤ ∏ p ∈ m.primeFactors, compensation p * p ^ m.factorization p :=
      Finset.prod_le_prod fun p hp => prime_power_bound p (Nat.prime_of_mem_primeFactors hp) _
    _ = (∏ p ∈ m.primeFactors, compensation p) * m := by
      rw [Finset.prod_mul_distrib, ← Nat.prod_primeFactors_pow_factorization hm]
    _ ≤ smallPrimeWeight m * m := Nat.mul_le_mul_right _ (compensation_product_local m)

theorem divisor_count_fifth_power (m : ℕ) :
    m.divisors.card ^ 5 ≤ 147700800 * m :=
  (divisor_count_fifth_power_local m).trans (Nat.mul_le_mul_right _ (smallPrimeWeight_le m))

theorem good_iff_before_fifth_power_cutoff {n T : ℕ} (hn : 0 < n)
    (hbound : 147700800 * n ≤ (T + 2) ^ 5) :
    Good n ↔ ∀ j : ℕ, 0 < j → j ≤ n → j < T → (n - j).divisors.card ≤ j + 2 := by
  apply good_iff_before_cutoff hn
  intro m hm
  have h := (divisor_count_fifth_power m).trans
    ((Nat.mul_le_mul_left 147700800 hm.le).trans hbound)
  exact le_of_pow_le_pow_left₀ (by decide : 5 ≠ 0) (Nat.zero_le _) h

theorem good_iff_before_2715666 {n : ℕ} (hn : 0 < n) (hupper : n ≤ 10 ^ 24) :
    Good n ↔ ∀ j : ℕ, 0 < j → j ≤ n → j < 2715666 → (n - j).divisors.card ≤ j + 2 := by
  apply good_iff_before_fifth_power_cutoff hn
  exact (Nat.mul_le_mul_left 147700800 hupper).trans (by decide)

theorem good_iff_sieved {n T : ℕ} (hn : 0 < n) (hbound : 147700800 * n ≤ (T + 2) ^ 5) :
    Good n ↔ ∀ j : ℕ, 0 < j → j ≤ n → j < T →
      (j + 2) ^ 5 < smallPrimeWeight (n - j) * (n - j) → (n - j).divisors.card ≤ j + 2 := by
  rw [good_iff_before_fifth_power_cutoff hn hbound]
  constructor
  · exact fun h j hj hjn hT _ => h j hj hjn hT
  · intro h j hj hjn hT
    by_cases hb : (j + 2) ^ 5 < smallPrimeWeight (n - j) * (n - j)
    · exact h j hj hjn hT hb
    · exact le_of_pow_le_pow_left₀ (by decide : 5 ≠ 0) (Nat.zero_le _)
        ((divisor_count_fifth_power_local (n - j)).trans (le_of_not_gt hb))

end P647Tail
