import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Data.Finset.Powerset
import Mathlib.Order.Filter.Basic

namespace FiniteTuranCertificate

def rank {n : ℕ} (s : Finset (Fin n)) : ℕ :=
  ∑ x ∈ s, x.val.choose (s.filter fun y => y ≤ x).card

def edges (n bits : ℕ) : Finset (Finset (Fin n)) :=
  ((Finset.univ : Finset (Fin n)).powersetCard 3).filter fun s => bits.testBit (rank s)

def noTetra (n bits : ℕ) : Bool :=
  decide (∀ q ∈ (Finset.univ : Finset (Fin n)).powersetCard 4,
    ∃ e ∈ q.powersetCard 3, bits.testBit (rank e) = false)

theorem uniform {n bits : ℕ} {e : Finset (Fin n)} (h : e ∈ edges n bits) : e.card = 3 :=
  (Finset.mem_powersetCard.mp (Finset.mem_filter.mp h).1).2

theorem tetra_free {n bits : ℕ} (hc : noTetra n bits = true)
    (q : Finset (Fin n)) (hq : q.card = 4) : ¬ q.powersetCard 3 ⊆ edges n bits := by
  have hq' : q ∈ (Finset.univ : Finset (Fin n)).powersetCard 4 :=
    Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,hq⟩
  obtain ⟨e,he,hbit⟩ := of_decide_eq_true hc q hq'
  intro h
  have hp := (Finset.mem_filter.mp (h he)).2
  simp [hbit] at hp

def predicted (n : ℕ) :=
  let a := n/3
  let b := (n+1)/3
  let c := (n+2)/3
  a*b*c + a.choose 2*b + b.choose 2*c + c.choose 2*a

def Frozen : Prop := (
open scoped Classical in
letI := Classical.propDecidable;
open Filter in
∀ n : ℕ,
  let a := n/3;
  let b := (n+1)/3;
  let c := (n+2)/3;
  let sizes : Set ℕ := {k | ∃ E : Finset (Finset (Fin n)), (∀ e ∈ E, e.card=3) ∧
    (∀ S : Finset (Fin n), S.card=4 → ¬ S.powersetCard 3 ⊆ E) ∧ E.card=k};
  IsGreatest sizes (a*b*c + a.choose 2 * b + b.choose 2 * c + c.choose 2 * a)
)

theorem refutes {n bits : ℕ} (hs : predicted n < (edges n bits).card)
    (hc : noTetra n bits = true) : ¬ Frozen := by
  intro h
  have hle := (h n).2 (show (edges n bits).card ∈ _ from
    ⟨edges n bits, fun _ he => uniform he, tetra_free hc, rfl⟩)
  exact (Nat.not_le_of_lt hs) hle

end FiniteTuranCertificate
