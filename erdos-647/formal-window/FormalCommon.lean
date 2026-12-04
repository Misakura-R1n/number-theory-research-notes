import P647ContinuousWheel

namespace P647FormalWindow
open P647Reduction

def allowedMask : ℕ := 18093950

private theorem offset_bound : ∀ i : Fin 25, allowedMask.testBit i.val →
    0 < i.val ∧ i.val+2 < 4*i.val.divisors.card := by decide

def checkCode (n code : ℕ) : Bool :=
  let j := code % 32
  let q := code / 32
  let d := j*q
  decide (j < 25 ∧ allowedMask.testBit j ∧ j < q ∧ d^2 < n-j ∧ (n-j) % d = 0)

theorem checkCode_sound {n code : ℕ} (h : checkCode n code = true) : ¬ Good n := by
  intro hg
  let j := code % 32
  let q := code / 32
  change decide (j < 25 ∧ allowedMask.testBit j ∧ j < q ∧ (j*q)^2 < n-j ∧
    (n-j) % (j*q) = 0) = true at h
  obtain ⟨hj, hmask, hq, hs, hm⟩ := of_decide_eq_true h
  obtain ⟨hp, hc⟩ := offset_bound ⟨j, hj⟩ hmask
  change 0 < j at hp
  change j+2 < 4*j.divisors.card at hc
  have h1 := twice_divisors_le hp hq
  have h2 := twice_divisors_le_of_square_lt (Nat.dvd_of_mod_eq_zero hm) hs
  have h3 := (good_iff_offsets (by omega : 0 < n)).mp hg j hp (by omega)
  omega

def Covered (start step length : ℕ) : Prop :=
  ∀ k : ℕ, k < length → ¬ Good (start+step*k)

def block (step : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | k+1, n, data => checkCode n (data % 2097152) &&
      block step k (n+step) (data/2097152)

theorem block_sound {step k n data : ℕ} (h : block step k n data = true) : Covered n step k := by
  induction k generalizing n data with
  | zero => intro i hi; omega
  | succ k ih =>
    obtain ⟨head, tail⟩ := Bool.and_eq_true_iff.mp h
    intro i hi
    cases i with
    | zero => simpa using checkCode_sound head
    | succ i =>
      have he := ih tail i (by omega)
      simpa [Nat.mul_succ, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using he

theorem join {n step a b : ℕ} (ha : Covered n step a)
    (hb : Covered (n+step*a) step b) : Covered n step (a+b) := by
  intro k hk
  by_cases h : k < a
  · exact ha k h
  · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le (by omega : a ≤ k)
    simpa [Nat.mul_add, Nat.add_assoc] using hb i (by omega)

end P647FormalWindow

