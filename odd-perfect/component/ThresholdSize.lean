import Threshold
open Finset
namespace PrimitiveComponent

theorem component_product_threshold {n T : ℕ} (hn : 0 < n)
    (h : ∀ p ∈ n.primeFactors, T ≤ p^(n.factorization p+1)) :
    T^n.primeFactors.card ≤ n * radical n := by
  rw [power_product hn.ne']
  simpa using Finset.prod_le_prod (s := n.primeFactors) h

theorem radical_power_le_of_threshold {n : ℕ} (hn : 0 < n) (hk : 0 < n.primeFactors.card)
    (h : ∀ p ∈ n.primeFactors, radical n ≤ p^(n.factorization p+1)) :
    (radical n)^(n.primeFactors.card-1) ≤ n := by
  have hp := component_product_threshold hn h
  have e : n.primeFactors.card = (n.primeFactors.card-1)+1 := by omega
  rw [e,pow_succ] at hp
  exact Nat.le_of_mul_le_mul_right hp (rad_pos n)

theorem multiple_radical_size {n c : ℕ} (hn : 0 < n) (hk : 0 < n.primeFactors.card)
    (h : ∀ p ∈ n.primeFactors, c * radical n ≤ p^(n.factorization p+1)) :
    c^n.primeFactors.card * (radical n)^(n.primeFactors.card-1) ≤ n := by
  have hp := component_product_threshold hn h
  rw [mul_pow] at hp
  have e : (radical n)^n.primeFactors.card =
      (radical n)^(n.primeFactors.card-1) * radical n := by
    have he : (n.primeFactors.card-1)+1=n.primeFactors.card := by omega
    rw [← pow_succ, he]
  rw [e, ← mul_assoc] at hp
  exact Nat.le_of_mul_le_mul_right hp (rad_pos n)
end PrimitiveComponent

