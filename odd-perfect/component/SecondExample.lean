import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.FactorisationProperties
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum.Prime

open Finset
namespace PrimitiveComponent.SecondExample

def radical (n : ℕ) : ℕ := ∏ p ∈ n.primeFactors, p
def isPrimitive (n : ℕ) : Prop := ∀ d : ℕ, d ∣ n → d < n → d.divisors.sum id < 2*d


theorem deficient_iff_index (n : ℕ) (hn : 0 < n) :
    n.divisors.sum id < 2 * n ↔ n.abundancyIndex < 2 := by
  rw [Nat.abundancyIndex, div_lt_iff₀ (show (0 : ℚ) < n by exact_mod_cast hn)]
  exact_mod_cast Iff.rfl

theorem primitive_iff_prime_deletions (n : ℕ) (hn : 0 < n) :
    (∀ d : ℕ, d ∣ n → d < n → d.divisors.sum id < 2 * d) ↔
    ∀ p ∈ n.primeFactors, (n / p).abundancyIndex < 2 := by
  constructor
  · intro h p hp
    obtain ⟨hprime, hd, _⟩ := Nat.mem_primeFactors.mp hp
    have hpos := Nat.div_pos (Nat.le_of_dvd hn hd) hprime.pos
    exact (deficient_iff_index _ hpos).mp
      (h _ (Nat.div_dvd_of_dvd hd) (Nat.div_lt_self hn hprime.one_lt))
  · intro h d hd hlt
    obtain ⟨p, hprime, hpn, hdp⟩ := Nat.exists_prime_and_dvd_and_dvd_div hd hlt.ne
    have hp : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hprime, hpn, hn.ne'⟩
    have hpos := Nat.div_pos (Nat.le_of_dvd hn hpn) hprime.pos
    exact (deficient_iff_index d (Nat.pos_of_dvd_of_pos hd hn)).mpr
      ((Nat.abundancyIndex_le_of_dvd hpos.ne' hdp).trans_lt (h p hp))



def N : ℕ := ((3^31 : ℕ) * ((5^21 : ℕ) * ((17^12 : ℕ) * ((257^6 : ℕ) * ((117163^2 : ℕ) * (148727^2 : ℕ))))))
private def sig (n : ℕ) := n.divisors.sum id

private theorem sig_mul {a b : ℕ} (h : a.Coprime b) : sig (a*b) = sig a * sig b := h.sum_divisors_mul
private theorem sig_pow {p : ℕ} (h : p.Prime) (e : ℕ) : sig (p^e) = ∑ j ∈ range (e+1), p^j := Nat.sum_divisors_prime_pow h

private theorem prime3 : Nat.Prime 3 := by norm_num1
private theorem prime5 : Nat.Prime 5 := by norm_num1
private theorem prime17 : Nat.Prime 17 := by norm_num1
private theorem prime257 : Nat.Prime 257 := by norm_num1
private theorem prime117163 : Nat.Prime 117163 := by norm_num1
private theorem prime148727 : Nat.Prime 148727 := by norm_num1

theorem support : N.primeFactors = {3, 5, 17, 257, 117163, 148727} := by
  unfold N
  rw [Nat.primeFactors_mul (by decide : (3^31 : ℕ) ≠ 0) (by decide : ((5^21 : ℕ) * ((17^12 : ℕ) * ((257^6 : ℕ) * ((117163^2 : ℕ) * (148727^2 : ℕ))))) ≠ 0)]
  rw [Nat.primeFactors_mul (by decide : (5^21 : ℕ) ≠ 0) (by decide : ((17^12 : ℕ) * ((257^6 : ℕ) * ((117163^2 : ℕ) * (148727^2 : ℕ)))) ≠ 0)]
  rw [Nat.primeFactors_mul (by decide : (17^12 : ℕ) ≠ 0) (by decide : ((257^6 : ℕ) * ((117163^2 : ℕ) * (148727^2 : ℕ))) ≠ 0)]
  rw [Nat.primeFactors_mul (by decide : (257^6 : ℕ) ≠ 0) (by decide : ((117163^2 : ℕ) * (148727^2 : ℕ)) ≠ 0)]
  rw [Nat.primeFactors_mul (by decide : (117163^2 : ℕ) ≠ 0) (by decide : (148727^2 : ℕ) ≠ 0)]
  rw [Nat.primeFactors_pow 3 (by decide : (31:ℕ) ≠ 0), prime3.primeFactors]
  rw [Nat.primeFactors_pow 5 (by decide : (21:ℕ) ≠ 0), prime5.primeFactors]
  rw [Nat.primeFactors_pow 17 (by decide : (12:ℕ) ≠ 0), prime17.primeFactors]
  rw [Nat.primeFactors_pow 257 (by decide : (6:ℕ) ≠ 0), prime257.primeFactors]
  rw [Nat.primeFactors_pow 117163 (by decide : (2:ℕ) ≠ 0), prime117163.primeFactors]
  rw [Nat.primeFactors_pow 148727 (by decide : (2:ℕ) ≠ 0), prime148727.primeFactors]
  decide

private theorem factors : N.factorization = Finsupp.single 3 31 + Finsupp.single 5 21 + Finsupp.single 17 12 + Finsupp.single 257 6 + Finsupp.single 117163 2 + Finsupp.single 148727 2 := by
  unfold N
  rw [Nat.factorization_mul (by decide : (3^31 : ℕ) ≠ 0) (by decide : ((5^21 : ℕ) * ((17^12 : ℕ) * ((257^6 : ℕ) * ((117163^2 : ℕ) * (148727^2 : ℕ))))) ≠ 0)]
  rw [Nat.factorization_mul (by decide : (5^21 : ℕ) ≠ 0) (by decide : ((17^12 : ℕ) * ((257^6 : ℕ) * ((117163^2 : ℕ) * (148727^2 : ℕ)))) ≠ 0)]
  rw [Nat.factorization_mul (by decide : (17^12 : ℕ) ≠ 0) (by decide : ((257^6 : ℕ) * ((117163^2 : ℕ) * (148727^2 : ℕ))) ≠ 0)]
  rw [Nat.factorization_mul (by decide : (257^6 : ℕ) ≠ 0) (by decide : ((117163^2 : ℕ) * (148727^2 : ℕ)) ≠ 0)]
  rw [Nat.factorization_mul (by decide : (117163^2 : ℕ) ≠ 0) (by decide : (148727^2 : ℕ) ≠ 0)]
  rw [prime3.factorization_pow]
  rw [prime5.factorization_pow]
  rw [prime17.factorization_pow]
  rw [prime257.factorization_pow]
  rw [prime117163.factorization_pow]
  rw [prime148727.factorization_pow]
  abel

theorem radical_N : radical N = 1141967133868035 := by
  rw [radical, support]
  decide

private theorem sigma_full : sig N = 30026546308853798084445836306592299813226865916150374903424992803583313459168640 := by
  unfold N
  rw [sig_mul (by decide : Nat.Coprime (3^31 : ℕ) ((5^21 : ℕ) * ((17^12 : ℕ) * ((257^6 : ℕ) * ((117163^2 : ℕ) * (148727^2 : ℕ))))))]
  rw [sig_mul (by decide : Nat.Coprime (5^21 : ℕ) ((17^12 : ℕ) * ((257^6 : ℕ) * ((117163^2 : ℕ) * (148727^2 : ℕ)))))]
  rw [sig_mul (by decide : Nat.Coprime (17^12 : ℕ) ((257^6 : ℕ) * ((117163^2 : ℕ) * (148727^2 : ℕ))))]
  rw [sig_mul (by decide : Nat.Coprime (257^6 : ℕ) ((117163^2 : ℕ) * (148727^2 : ℕ)))]
  rw [sig_mul (by decide : Nat.Coprime (117163^2 : ℕ) (148727^2 : ℕ))]
  rw [sig_pow prime3 31]
  rw [sig_pow prime5 21]
  rw [sig_pow prime17 12]
  rw [sig_pow prime257 6]
  rw [sig_pow prime117163 2]
  rw [sig_pow prime148727 2]
  decide

private theorem sigma_div3 : sig (N / 3) = 10008848769617921892074078394171622219642275413813080969086768954233274620907366 := by
  rw [show N / 3 = ((3^30 : ℕ) * ((5^21 : ℕ) * ((17^12 : ℕ) * ((257^6 : ℕ) * ((117163^2 : ℕ) * (148727^2 : ℕ)))))) by decide]
  rw [sig_mul (by decide : Nat.Coprime (3^30 : ℕ) ((5^21 : ℕ) * ((17^12 : ℕ) * ((257^6 : ℕ) * ((117163^2 : ℕ) * (148727^2 : ℕ))))))]
  rw [sig_mul (by decide : Nat.Coprime (5^21 : ℕ) ((17^12 : ℕ) * ((257^6 : ℕ) * ((117163^2 : ℕ) * (148727^2 : ℕ)))))]
  rw [sig_mul (by decide : Nat.Coprime (17^12 : ℕ) ((257^6 : ℕ) * ((117163^2 : ℕ) * (148727^2 : ℕ))))]
  rw [sig_mul (by decide : Nat.Coprime (257^6 : ℕ) ((117163^2 : ℕ) * (148727^2 : ℕ)))]
  rw [sig_mul (by decide : Nat.Coprime (117163^2 : ℕ) (148727^2 : ℕ))]
  rw [sig_pow prime3 30]
  rw [sig_pow prime5 21]
  rw [sig_pow prime17 12]
  rw [sig_pow prime257 6]
  rw [sig_pow prime117163 2]
  rw [sig_pow prime148727 2]
  decide

private theorem sigma_div5 : sig (N / 5) = 6005309261770749541652104108456576439253159826284365945543863805780579084168640 := by
  rw [show N / 5 = ((3^31 : ℕ) * ((5^20 : ℕ) * ((17^12 : ℕ) * ((257^6 : ℕ) * ((117163^2 : ℕ) * (148727^2 : ℕ)))))) by decide]
  rw [sig_mul (by decide : Nat.Coprime (3^31 : ℕ) ((5^20 : ℕ) * ((17^12 : ℕ) * ((257^6 : ℕ) * ((117163^2 : ℕ) * (148727^2 : ℕ))))))]
  rw [sig_mul (by decide : Nat.Coprime (5^20 : ℕ) ((17^12 : ℕ) * ((257^6 : ℕ) * ((117163^2 : ℕ) * (148727^2 : ℕ)))))]
  rw [sig_mul (by decide : Nat.Coprime (17^12 : ℕ) ((257^6 : ℕ) * ((117163^2 : ℕ) * (148727^2 : ℕ))))]
  rw [sig_mul (by decide : Nat.Coprime (257^6 : ℕ) ((117163^2 : ℕ) * (148727^2 : ℕ)))]
  rw [sig_mul (by decide : Nat.Coprime (117163^2 : ℕ) (148727^2 : ℕ))]
  rw [sig_pow prime3 31]
  rw [sig_pow prime5 20]
  rw [sig_pow prime17 12]
  rw [sig_pow prime257 6]
  rw [sig_pow prime117163 2]
  rw [sig_pow prime148727 2]
  decide

private theorem sigma_div17 : sig (N / 17) = 1766267429932573504654377868770606748149954624807141231126559527557030934182400 := by
  rw [show N / 17 = ((3^31 : ℕ) * ((5^21 : ℕ) * ((17^11 : ℕ) * ((257^6 : ℕ) * ((117163^2 : ℕ) * (148727^2 : ℕ)))))) by decide]
  rw [sig_mul (by decide : Nat.Coprime (3^31 : ℕ) ((5^21 : ℕ) * ((17^11 : ℕ) * ((257^6 : ℕ) * ((117163^2 : ℕ) * (148727^2 : ℕ))))))]
  rw [sig_mul (by decide : Nat.Coprime (5^21 : ℕ) ((17^11 : ℕ) * ((257^6 : ℕ) * ((117163^2 : ℕ) * (148727^2 : ℕ)))))]
  rw [sig_mul (by decide : Nat.Coprime (17^11 : ℕ) ((257^6 : ℕ) * ((117163^2 : ℕ) * (148727^2 : ℕ))))]
  rw [sig_mul (by decide : Nat.Coprime (257^6 : ℕ) ((117163^2 : ℕ) * (148727^2 : ℕ)))]
  rw [sig_mul (by decide : Nat.Coprime (117163^2 : ℕ) (148727^2 : ℕ))]
  rw [sig_pow prime3 31]
  rw [sig_pow prime5 21]
  rw [sig_pow prime17 11]
  rw [sig_pow prime257 6]
  rw [sig_pow prime117163 2]
  rw [sig_pow prime148727 2]
  decide

private theorem sigma_div257 : sig (N / 257) = 116834810540286748173503703425372309912140109705878230028944307945957663676160 := by
  rw [show N / 257 = ((3^31 : ℕ) * ((5^21 : ℕ) * ((17^12 : ℕ) * ((257^5 : ℕ) * ((117163^2 : ℕ) * (148727^2 : ℕ)))))) by decide]
  rw [sig_mul (by decide : Nat.Coprime (3^31 : ℕ) ((5^21 : ℕ) * ((17^12 : ℕ) * ((257^5 : ℕ) * ((117163^2 : ℕ) * (148727^2 : ℕ))))))]
  rw [sig_mul (by decide : Nat.Coprime (5^21 : ℕ) ((17^12 : ℕ) * ((257^5 : ℕ) * ((117163^2 : ℕ) * (148727^2 : ℕ)))))]
  rw [sig_mul (by decide : Nat.Coprime (17^12 : ℕ) ((257^5 : ℕ) * ((117163^2 : ℕ) * (148727^2 : ℕ))))]
  rw [sig_mul (by decide : Nat.Coprime (257^5 : ℕ) ((117163^2 : ℕ) * (148727^2 : ℕ)))]
  rw [sig_mul (by decide : Nat.Coprime (117163^2 : ℕ) (148727^2 : ℕ))]
  rw [sig_pow prime3 31]
  rw [sig_pow prime5 21]
  rw [sig_pow prime17 12]
  rw [sig_pow prime257 5]
  rw [sig_pow prime117163 2]
  rw [sig_pow prime148727 2]
  decide

private theorem sigma_div117163 : sig (N / 117163) = 256280108111489428029232380590790184822978982585139617213276073127910853120 := by
  rw [show N / 117163 = ((3^31 : ℕ) * ((5^21 : ℕ) * ((17^12 : ℕ) * ((257^6 : ℕ) * ((117163^1 : ℕ) * (148727^2 : ℕ)))))) by decide]
  rw [sig_mul (by decide : Nat.Coprime (3^31 : ℕ) ((5^21 : ℕ) * ((17^12 : ℕ) * ((257^6 : ℕ) * ((117163^1 : ℕ) * (148727^2 : ℕ))))))]
  rw [sig_mul (by decide : Nat.Coprime (5^21 : ℕ) ((17^12 : ℕ) * ((257^6 : ℕ) * ((117163^1 : ℕ) * (148727^2 : ℕ)))))]
  rw [sig_mul (by decide : Nat.Coprime (17^12 : ℕ) ((257^6 : ℕ) * ((117163^1 : ℕ) * (148727^2 : ℕ))))]
  rw [sig_mul (by decide : Nat.Coprime (257^6 : ℕ) ((117163^1 : ℕ) * (148727^2 : ℕ)))]
  rw [sig_mul (by decide : Nat.Coprime (117163^1 : ℕ) (148727^2 : ℕ))]
  rw [sig_pow prime3 31]
  rw [sig_pow prime5 21]
  rw [sig_pow prime17 12]
  rw [sig_pow prime257 6]
  rw [sig_pow prime117163 1]
  rw [sig_pow prime148727 2]
  decide

private theorem sigma_div148727 : sig (N / 148727) = 201890351499703155840558969457875379639347445803811920724165622480891458560 := by
  rw [show N / 148727 = ((3^31 : ℕ) * ((5^21 : ℕ) * ((17^12 : ℕ) * ((257^6 : ℕ) * ((117163^2 : ℕ) * (148727^1 : ℕ)))))) by decide]
  rw [sig_mul (by decide : Nat.Coprime (3^31 : ℕ) ((5^21 : ℕ) * ((17^12 : ℕ) * ((257^6 : ℕ) * ((117163^2 : ℕ) * (148727^1 : ℕ))))))]
  rw [sig_mul (by decide : Nat.Coprime (5^21 : ℕ) ((17^12 : ℕ) * ((257^6 : ℕ) * ((117163^2 : ℕ) * (148727^1 : ℕ)))))]
  rw [sig_mul (by decide : Nat.Coprime (17^12 : ℕ) ((257^6 : ℕ) * ((117163^2 : ℕ) * (148727^1 : ℕ))))]
  rw [sig_mul (by decide : Nat.Coprime (257^6 : ℕ) ((117163^2 : ℕ) * (148727^1 : ℕ)))]
  rw [sig_mul (by decide : Nat.Coprime (117163^2 : ℕ) (148727^1 : ℕ))]
  rw [sig_pow prime3 31]
  rw [sig_pow prime5 21]
  rw [sig_pow prime17 12]
  rw [sig_pow prime257 6]
  rw [sig_pow prime117163 2]
  rw [sig_pow prime148727 1]
  decide

theorem nondeficient : 2*N ≤ N.divisors.sum id := by
  change 2*N ≤ sig N
  rw [sigma_full]
  decide

theorem primitive : isPrimitive N := by
  apply (primitive_iff_prime_deletions N (by decide)).mpr
  intro p hp
  rw [support] at hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
  · apply (deficient_iff_index _ (by decide : 0 < N / 3)).mp
    change sig (N / 3) < 2*(N / 3)
    rw [sigma_div3]
    decide
  · apply (deficient_iff_index _ (by decide : 0 < N / 5)).mp
    change sig (N / 5) < 2*(N / 5)
    rw [sigma_div5]
    decide
  · apply (deficient_iff_index _ (by decide : 0 < N / 17)).mp
    change sig (N / 17) < 2*(N / 17)
    rw [sigma_div17]
    decide
  · apply (deficient_iff_index _ (by decide : 0 < N / 257)).mp
    change sig (N / 257) < 2*(N / 257)
    rw [sigma_div257]
    decide
  · apply (deficient_iff_index _ (by decide : 0 < N / 117163)).mp
    change sig (N / 117163) < 2*(N / 117163)
    rw [sigma_div117163]
    decide
  · apply (deficient_iff_index _ (by decide : 0 < N / 148727)).mp
    change sig (N / 148727) < 2*(N / 148727)
    rw [sigma_div148727]
    decide

theorem all_components (p : ℕ) (hp : p ∈ N.primeFactors) : 1608316251049747 ≤ p^(N.factorization p+1) := by
  rw [support] at hp
  rw [factors]
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num [Finsupp.single_apply]

theorem attained : (117163 : ℕ)^(N.factorization 117163+1) = 1608316251049747 := by
  rw [factors]
  norm_num [Finsupp.single_apply]

theorem second_example : N ≠ 4164647056479 ∧ 0 < N ∧ 2*N ≤ N.divisors.sum id ∧ isPrimitive N ∧
    ∀ p ∈ N.primeFactors, radical N < p^(N.factorization p+1) := by
  refine ⟨by decide, by decide, nondeficient, primitive, ?_⟩
  intro p hp
  rw [radical_N]
  exact lt_of_lt_of_le (by decide : 1141967133868035 < 1608316251049747) (all_components p hp)


theorem previous_component (p : ℕ) (hp : p ∈ N.primeFactors) : p^(N.factorization p) < radical N := by
  rw [support] at hp
  rw [factors, radical_N]
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num [Finsupp.single_apply]

theorem unique_on_support {n : ℕ} (hn : 0 < n) (hs : n.primeFactors = N.primeFactors)
    (hpr : isPrimitive n) (hw : ∀ p ∈ n.primeFactors, radical n ≤ p^(n.factorization p+1)) : n = N := by
  have hr : radical n = radical N := by simp only [radical, hs]
  have hdiv : N ∣ n := by
    apply (Nat.factorization_le_iff_dvd (by decide : N ≠ 0) hn.ne').mp
    intro p
    by_cases h : p ∈ N.primeFactors
    · by_contra! hl
      have hpow := Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors h).pos
        (show n.factorization p + 1 ≤ N.factorization p by omega)
      have hw' := hw p (hs.symm ▸ h)
      rw [hr] at hw'
      exact (not_lt_of_ge (le_trans hw' hpow)) (previous_component p h)
    · have hz : N.factorization p = 0 := by
        by_contra hne
        exact h (by simpa only [← Nat.support_factorization, Finsupp.mem_support_iff] using hne)
      simp [hz]
  by_contra hnneq
  have hlt : N < n := lt_of_le_of_ne (Nat.le_of_dvd hn hdiv) (Ne.symm hnneq)
  exact (not_lt_of_ge nondeficient) (hpr N hdiv hlt)

end PrimitiveComponent.SecondExample
