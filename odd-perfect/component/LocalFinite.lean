import FrozenReduction

open Finset

namespace PrimitiveComponent.LocalFinite

def rad (s : Finset ℕ) : ℕ := ∏ x ∈ s, x

def den (s : Finset ℕ) : ℕ := ∏ x ∈ s, (x - 1)

private theorem den_le (s : Finset ℕ) : den s ≤ rad s :=
  Finset.prod_le_prod fun j _ => Nat.sub_le j 1

theorem tail_product_bound (s : Finset ℕ) (p : ℕ) (hp : 0 < p)
    (h : ∀ x ∈ s, p ≤ x) :
    p * rad s ≤ p * den s + s.card * rad s := by
  induction s using Finset.induction with
  | empty => simp [rad, den]
  | @insert a s ha ih =>
    have hpa := h a (mem_insert_self a s)
    have hq := ih fun x hx => h x (mem_insert_of_mem hx)
    have h1 := Nat.mul_le_mul_left a hq
    have h2 := Nat.mul_le_mul hpa (den_le s)
    have h3 : a - 1 + 1 = a := by omega
    rw [rad, den, prod_insert ha, prod_insert ha, card_insert_of_notMem ha]
    change p * (a * rad s) ≤ p * ((a - 1) * den s) + (s.card + 1) * (a * rad s)
    nlinarith only [h1, h2, congrArg (fun x : ℕ => p*x*den s) h3]

theorem next_prime_bound (s t : Finset ℕ) (p : ℕ) (hp : 0 < p)
    (ht : ∀ q ∈ t, p ≤ q) (hs : 0 < rad s)
    (hpre : rad s < 2 * den s)
    (hfull : (2 * den s) * den t < rad s * rad t) :
    p < 2 * t.card * rad s := by
  let r := rad s
  have hstep : (r+1) * den t < r * rad t :=
    lt_of_le_of_lt (Nat.mul_le_mul_right _ hpre) hfull
  have h1 := Nat.mul_lt_mul_of_pos_left hstep hp
  have h2 := Nat.mul_le_mul_left (r+1) (tail_product_bound t p hp ht)
  have h3 : p * rad t < ((r+1) * t.card) * rad t := by nlinarith only [h1,h2]
  have hh := Nat.lt_of_mul_lt_mul_right h3
  have hr : r + 1 ≤ 2*r := by dsimp [r]; omega
  calc p < (r+1)*t.card := hh
       _ ≤ (2*r)*t.card := Nat.mul_le_mul_right _ hr
       _ = 2*t.card*rad s := by dsimp [r]; ring

theorem prod_le_iterate (s : Finset ℕ) (C : ℕ)
    (h : ∀ p ∈ s, p ≤ C * rad (s.filter (· < p))) :
    rad s ≤ C ^ (2 ^ s.card - 1) := by
  induction s using Finset.induction_on_max with
  | empty => simp [rad]
  | insert a s hl ih =>
    have ha : a ∉ s := fun hm => (lt_irrefl a) (hl a hm)
    have hsmall : ∀ p ∈ s, p ≤ C * rad (s.filter (· < p)) := by
      intro p hp
      simpa [Finset.filter_insert, not_lt_of_ge (hl p hp).le] using
        h p (mem_insert_of_mem hp)
    have hs := ih hsmall
    have had : a ≤ C * rad s := by
      simpa [Finset.filter_insert, Finset.filter_true_of_mem hl] using
        h a (mem_insert_self a s)
    have he : 0 < (2 : ℕ) ^ s.card := by positivity
    have hex : (2 : ℕ)^(s.card+1) - 1 = (2^s.card-1) + (2^s.card-1) + 1 := by
      rw [pow_succ]; omega
    rw [rad, prod_insert ha, card_insert_of_notMem ha, hex, pow_succ, pow_add]
    change a * rad s ≤ (C^(2^s.card-1) * C^(2^s.card-1)) * C
    calc a * rad s ≤ (C * C^(2^s.card-1))*C^(2^s.card-1) :=
          Nat.mul_le_mul (had.trans (Nat.mul_le_mul_left C hs)) hs
         _ = _ := by ring



theorem counter_prefix_lt {m : ℕ} (hm : 0 < m) (hnd : 2*m ≤ m.divisors.sum id)
    (hpr : isPrimitive m)
    (hbig : ∀ p ∈ m.primeFactors, 2*radical m ≤ p^(m.factorization p + 1))
    {p : ℕ} (hp : p ∈ m.primeFactors) :
    rad (m.primeFactors.filter (· < p)) < 2 * den (m.primeFactors.filter (· < p)) := by
  let S := m.primeFactors
  let U := S.filter (· < p)
  let V := S.filter (fun i => ¬ i < p)
  have hS : S.Nonempty := ⟨p,hp⟩
  let q := S.max' hS
  have hq : q ∈ S := S.max'_mem hS
  have hmax (x : ℕ) (hx : x ∈ S) : x ≤ q := S.le_max' x hx
  have hk : S.card ≤ q := by
    have sub : S ⊆ Icc 1 q := fun x hx => mem_Icc.mpr
      ⟨(Nat.prime_of_mem_primeFactors hx).one_le,hmax x hx⟩
    simpa [Nat.card_Icc] using Finset.card_le_card sub
  have hodd : ¬2 ∣ m := by
    intro h
    obtain ⟨a,ha,hh⟩ := even_witness m hm h hnd hpr
    exact (not_lt_of_ge (hbig a ha)) hh
  have hdv : rad U ∣ m := dvd_trans
    (Finset.prod_dvd_prod_of_subset U S _ (Finset.filter_subset _ _))
    (Nat.prod_primeFactors_dvd m)
  have heq : rad U ≠ 2 * den U := by
    intro eq
    apply hodd
    exact dvd_trans (show 2 ∣ rad U from ⟨den U,eq⟩) hdv
  have hr : rad S = rad U * rad V :=
    (Finset.prod_filter_mul_prod_filter_not S (· < p) id).symm
  have hd : den S = den U * den V :=
    (Finset.prod_filter_mul_prod_filter_not S (· < p) (fun i => i-1)).symm
  have hg := necessary_gap hq hpr hbig
  change 2 * rad S + 1 < 4 * den S + S.card + q at hg
  have hlin : rad S < 2*den S + q := by omega
  have hqV : q ∈ V := Finset.mem_filter.mpr ⟨hq,not_lt_of_ge (hmax p hp)⟩
  have hV : 0 < rad V := Finset.prod_pos fun x hx =>
    (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hx).1).pos
  have hqR : q ≤ rad V := Nat.le_of_dvd hV (Finset.dvd_prod_of_mem _ hqV)
  change rad U < 2 * den U
  by_contra! hn
  have hmore : 2 * den U + 1 ≤ rad U := by omega
  have h1 := Nat.mul_le_mul_right (rad V) hmore
  have h2 := Nat.mul_le_mul_left (2 * den U) (den_le V)
  rw [hr,hd] at hlin
  nlinarith only [h1,h2,hlin,hqR]

theorem counter_next_prime {m : ℕ} (hm : 0 < m) (hnd : 2*m ≤ m.divisors.sum id)
    (hpr : isPrimitive m)
    (hbig : ∀ p ∈ m.primeFactors, 2*radical m ≤ p^(m.factorization p + 1))
    {p : ℕ} (hp : p ∈ m.primeFactors) :
    p < 2 * (m.primeFactors.filter (fun q => ¬ q < p)).card *
      rad (m.primeFactors.filter (· < p)) := by
  let S := m.primeFactors
  let U := S.filter (· < p)
  let V := S.filter (fun i => ¬ i < p)
  have hr := Finset.prod_filter_mul_prod_filter_not S (· < p) id
  have hd := Finset.prod_filter_mul_prod_filter_not S (· < p) (fun i => i-1)
  change rad U * rad V = rad S at hr
  change den U * den V = den S at hd
  have hg := positive_gap hp hnd
  change 2 * den S < rad S at hg
  rw [← hr, ← hd, ← Nat.mul_assoc] at hg
  exact next_prime_bound U V p (Nat.prime_of_mem_primeFactors hp).pos
    (fun q hq => le_of_not_gt (Finset.mem_filter.mp hq).2)
    (Finset.prod_pos fun q hq => (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1).pos)
    (counter_prefix_lt hm hnd hpr hbig hp) hg

theorem counter_radical_bound {m : ℕ} (hm : 0 < m) (hnd : 2*m ≤ m.divisors.sum id)
    (hpr : isPrimitive m)
    (hbig : ∀ p ∈ m.primeFactors, 2*radical m ≤ p^(m.factorization p + 1)) :
    radical m ≤ (2*m.primeFactors.card)^(2^m.primeFactors.card-1) := by
  apply prod_le_iterate
  intro p hp
  apply (counter_next_prime hm hnd hpr hbig hp).le.trans
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 (Finset.card_filter_le _ _))

theorem counterOn_radical_bound {n : ℕ} (h : counterOn n) :
    radical n ≤ (2*n.primeFactors.card)^(2^n.primeFactors.card-1) := by
  obtain ⟨m,hm,hS,hnd,hpr,hbig⟩ := h
  have hb := counter_radical_bound hm hnd hpr hbig
  simpa only [(support_invariants hS).1,hS] using hb

theorem finite_counter_radicals (k : ℕ) :
    {R : ℕ | ∃ n : ℕ, counterOn n ∧ n.primeFactors.card = k ∧ radical n = R}.Finite := by
  apply (Finset.finite_toSet (s := Finset.range ((2*k)^(2^k-1)+1))).subset
  rintro R ⟨n,hn,hk,rfl⟩
  have h := counterOn_radical_bound hn
  rw [hk] at h
  exact Finset.mem_range.mpr (by omega)



theorem finite_counter_supports (k : ℕ) :
    {S : Finset ℕ | ∃ n : ℕ, counterOn n ∧ n.primeFactors.card = k ∧ n.primeFactors = S}.Finite := by
  apply ((finite_counter_radicals k).image (fun R : ℕ => R.primeFactors)).subset
  rintro S ⟨n,hn,hk,rfl⟩
  exact ⟨radical n,⟨n,hn,hk,rfl⟩,Nat.primeFactors_prod_primeFactors n⟩

theorem frozen_iff_bounded_squarefree_test :
    frozen ↔ ∀ k R : ℕ, R.primeFactors.card = k → R ≤ (2*k)^(2^k-1) →
      Squarefree R → ¬ 2 ∣ R → 2*R.totient < R →
      ∃ p ∈ R.primeFactors, 2 ≤ (baseline R / p).abundancyIndex := by
  rw [frozen_iff_squarefree_test]
  constructor
  · intro hf k R _ _ hs ho hg
    exact hf R hs ho hg
  · intro hf R hs ho hg
    by_contra! hfail
    have hrad : radical R = R := Nat.prod_primeFactors_of_squarefree hs
    have hc : counterOn R := (counter_on_iff R).mpr ⟨by rwa [hrad],hfail⟩
    have hbound := counterOn_radical_bound hc
    rw [hrad] at hbound
    obtain ⟨p,hp,hw⟩ := hf R.primeFactors.card R rfl hbound hs ho hg
    exact (not_le.mpr (hfail p hp)) hw

end PrimitiveComponent.LocalFinite

#print axioms PrimitiveComponent.LocalFinite.frozen_iff_bounded_squarefree_test
