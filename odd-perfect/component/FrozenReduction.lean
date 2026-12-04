import Construction
import Even

open Finset

namespace PrimitiveComponent

def frozen : Prop := by
  classical
  exact
    let sigma := fun n : ℕ => n.divisors.sum id
    ∀ n : ℕ, 0 < n → 2 * n ≤ sigma n →
      (∀ d : ℕ, d ∣ n → d < n → sigma d < 2 * d) →
      ∃ p ∈ n.primeFactors, p ^ (n.factorization p + 1) < 2 * (∏ q ∈ n.primeFactors, q)

theorem frozen_iff_no_counter : frozen ↔ ∀ n : ℕ, ¬counterOn n := by
  classical
  constructor
  · intro h n
    rintro ⟨m,hm,_,hnd,hpr,hbig⟩
    obtain ⟨p,hp,hl⟩ := h m hm hnd hpr
    exact (not_lt_of_ge (hbig p hp)) hl
  · intro h m hm hnd hpr
    by_contra! hx
    exact h m ⟨m,hm,rfl,hnd,hpr,hx⟩

theorem frozen_iff_squarefree_test : frozen ↔
    ∀ R : ℕ, Squarefree R → ¬ 2 ∣ R → 2 * R.totient < R →
      ∃ p ∈ R.primeFactors, 2 ≤ (baseline R / p).abundancyIndex := by
  classical
  rw [frozen_iff_no_counter]
  constructor
  · intro h R hsf _ hpos
    by_contra! hn
    apply h R
    apply (counter_on_iff R).mpr
    have hr : radical R = R := Nat.prod_primeFactors_of_squarefree hsf
    exact ⟨by rwa [hr], hn⟩
  · intro h n
    rintro ⟨m,hm,_,hnd,hpr,hbig⟩
    have hodd : ¬ 2 ∣ m := by
      intro he
      obtain ⟨p,hp,hlt⟩ := even_witness m hm he hnd hpr
      exact (not_lt_of_ge (hbig p hp)) hlt
    have hsf : Squarefree (radical m) := Nat.squarefree_prod_primeFactors m
    have hodd' : ¬ 2 ∣ radical m := fun hd =>
      hodd (dvd_trans hd (Nat.prod_primeFactors_dvd m))
    have hf : (radical m).primeFactors = m.primeFactors := Nat.primeFactors_prod_primeFactors m
    have hc : counterOn (radical m) := ⟨m,hm,hf.symm,hnd,hpr,hbig⟩
    obtain ⟨hgap,hbase⟩ := (counter_on_iff _).mp hc
    have hr : radical (radical m) = radical m := Nat.prod_primeFactors_of_squarefree hsf
    rw [hr] at hgap
    obtain ⟨p,hp,hi⟩ := h (radical m) hsf hodd' hgap
    exact (not_lt_of_ge hi) (hbase p hp)

end PrimitiveComponent
