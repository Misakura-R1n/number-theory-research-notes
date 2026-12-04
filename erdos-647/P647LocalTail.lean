import P647Tail

namespace P647LocalTail

private theorem polynomial_bound (b : ℕ) (hb : 21 ≤ b) :
    147700800 * (b + 5) ^ 15 ≤ 2 ^ (4 * b + 14) := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hb
  clear hb
  induction t with
  | zero => decide
  | succ t ih =>
    have hstep : (21 + (t + 1) + 5) ^ 15 ≤ 16 * (21 + t + 5) ^ 15 := by
      ring_nf
      omega
    calc
      _ ≤ 147700800 * (16 * (21 + t + 5) ^ 15) := Nat.mul_le_mul_left _ hstep
      _ = 16 * (147700800 * (21 + t + 5) ^ 15) := by ring
      _ ≤ 16 * 2 ^ (4 * (21 + t) + 14) := Nat.mul_le_mul_left _ ih
      _ = _ := by
        rw [show 4 * (21 + (t + 1)) + 14 = (4 * (21 + t) + 14) + 4 by omega, pow_add]
        ring

private theorem valuation_bound {m b k p : ℕ} (hm : 0 < m) (hmax : m < 2 ^ (b + 2))
    (hbase : 2 ^ k ≤ p) : k * m.factorization p < b + 2 := by
  apply (pow_lt_pow_iff_right₀ (by decide : 1 < (2 : ℕ))).mp
  calc
    2 ^ (k * m.factorization p) = (2 ^ k) ^ m.factorization p := pow_mul _ _ _
    _ ≤ p ^ m.factorization p := Nat.pow_le_pow_left hbase _
    _ ≤ m := Nat.ordProj_le p hm.ne'
    _ < _ := hmax

theorem shifted_tail {j h2 h17 h19 : ℕ} (hj : 2 ^ 21 ≤ j)
    (h2max : h2 ≤ 18) (h17max : h17 ≤ 18) (h19max : h19 ≤ 18) :
    2 * j.divisors.card * ((j + h2).factorization 2 + 1) *
      ((j + h17).factorization 17 + 1) * ((j + h19).factorization 19 + 1) ≤ j := by
  let b := Nat.log 2 j
  have hjpos : 0 < j := by omega
  have hb : 21 ≤ b := (Nat.le_log_iff_pow_le (by decide) hjpos.ne').mpr hj
  have hlo : 2 ^ b ≤ j := Nat.pow_log_le_self 2 hjpos.ne'
  have hup : j < 2 ^ (b + 1) := Nat.lt_pow_succ_log_self (by decide) _
  have hu (h : ℕ) (hh : h ≤ 18) : j + h < 2 ^ (b + 2) := by
    rw [show b + 2 = (b + 1) + 1 by omega, pow_succ]
    omega
  let e := (j + h2).factorization 2 + 1
  let f := (j + h17).factorization 17 + 1
  let g := (j + h19).factorization 19 + 1
  have he : e ≤ b + 5 := by
    have h := valuation_bound (m := j+h2) (k := 1) (p := 2) (by omega) (hu _ h2max) (by decide)
    dsimp [e]
    omega
  have hf : 4 * f ≤ b + 5 := by
    have h := valuation_bound (m := j+h17) (k := 4) (p := 17) (by omega) (hu _ h17max) (by decide)
    dsimp [f]
    omega
  have hg : 4 * g ≤ b + 5 := by
    have h := valuation_bound (m := j+h19) (k := 4) (p := 19) (by omega) (hu _ h19max) (by decide)
    dsimp [g]
    omega
  have hprod : 16 * (e * f * g) ≤ (b + 5) ^ 3 := calc
    _ = e * (4 * f) * (4 * g) := by ring
    _ ≤ (b + 5) * (b + 5) * (b + 5) := Nat.mul_le_mul (Nat.mul_le_mul he hf) hg
    _ = _ := by ring
  have hτ := (P647Tail.divisor_count_fifth_power j).trans (Nat.mul_le_mul_left _ hup.le)
  have hpower : (j.divisors.card * (b+5)^3)^5 ≤ (8*2^b)^5 := calc
    _ = j.divisors.card ^ 5 * (b + 5) ^ 15 := by ring
    _ ≤ (147700800 * 2 ^ (b+1)) * (b+5)^15 := Nat.mul_le_mul_right _ hτ
    _ = (147700800 * (b+5)^15) * (2^b * 2) := by rw [pow_succ]; ring
    _ ≤ (2^(4*b+14)) * (2^b * 2) := Nat.mul_le_mul_right _ (polynomial_bound b hb)
    _ = _ := by rw [pow_add, Nat.mul_comm 4 b, pow_mul]; ring
  have hbound := le_of_pow_le_pow_left₀ (by decide : 5 ≠ 0) (Nat.zero_le _) hpower
  have hscaled : 8 * (2 * j.divisors.card * e * f * g) ≤ 8 * 2^b := calc
    _ = j.divisors.card * (16 * (e * f * g)) := by ring
    _ ≤ j.divisors.card * (b+5)^3 := Nat.mul_le_mul_left _ hprod
    _ ≤ _ := hbound
  exact (Nat.le_of_mul_le_mul_left hscaled (by decide : 0 < 8)).trans hlo

end P647LocalTail
