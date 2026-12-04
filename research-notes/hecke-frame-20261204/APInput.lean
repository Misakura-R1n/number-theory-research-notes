import FrozenHecke
import Conjectures.Goldbach.CosetLograngeAp

namespace FrozenHecke

open Finset Filter

private noncomputable def apWeight (a p : ℕ) : ℝ :=
  if p % 30 = a then if p.Prime then Real.log p else 0 else 0

private theorem ap_sub_le_sector (n : ℕ) (a : Fin 30) :
    (∑ p ∈ range (2*n/3+1), apWeight a.val p) -
      ∑ p ∈ range (n/3+1), apWeight a.val p ≤
        ∑ p ∈ MomentRepair.sector (primes n) label a, Real.log p := by
  classical
  let I := Ico (n/3+1) (2*n/3+1)
  let T := I.filter (fun p => p % 30 = a.val ∧ p.Prime)
  have hi : n/3+1 ≤ 2*n/3+1 := by omega
  rw [← Finset.sum_Ico_eq_sub _ hi]
  have he : (∑ p ∈ I, apWeight a.val p) = ∑ p ∈ T, Real.log p := by
    unfold T
    rw [sum_filter]
    apply sum_congr rfl
    intro p _
    by_cases hr : p % 30 = a.val <;> by_cases hp : p.Prime <;> simp [apWeight, hr, hp]
  rw [show ∑ p ∈ Ico (n/3+1) (2*n/3+1), apWeight a.val p =
      ∑ p ∈ T, Real.log p from he]
  apply sum_le_sum_of_subset_of_nonneg
  · intro p hp
    obtain ⟨hi, ha, hprime⟩ := mem_filter.mp hp
    obtain ⟨hlo,hhi⟩ := mem_Ico.mp hi
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩, hprime⟩,
      Fin.ext ha⟩
  · intro p hp _
    have hprime : p.Prime := (mem_filter.mp (mem_filter.mp hp).1).2
    exact Real.log_nonneg (by exact_mod_cast hprime.one_le)

private theorem coprime_of_sector (n : ℕ) (hn : 100 ≤ n) (a : Fin 30)
    (hne : (MomentRepair.sector (primes n) label a).Nonempty) : a.val.Coprime 30 := by
  obtain ⟨p,hp⟩ := hne
  obtain ⟨hP, ha⟩ := mem_filter.mp hp
  obtain ⟨hi, hprime⟩ := mem_filter.mp hP
  have hlo := (mem_Icc.mp hi).1
  have hpc : p.Coprime 30 := hprime.coprime_iff_not_dvd.mpr
    (fun hd => by have := Nat.le_of_dvd (by decide : 0 < 30) hd; omega)
  have hval : p % 30 = a.val := congrArg Fin.val ha
  rw [← hval, Nat.coprime_iff_gcd_eq_one, ← Nat.gcd_rec 30 p, Nat.gcd_comm]
  exact hpc

/-- Fixed-modulus prime number theorem on the central window, uniformly over all nonempty sectors. -/
theorem eventually_sector_mass :
    ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ a : Fin 30, (MomentRepair.sector (primes n) label a).Nonempty →
      (n : ℝ) / 32 ≤ ∑ p ∈ MomentRepair.sector (primes n) label a, Real.log p := by
  obtain ⟨C,hC,X,hX⟩ := Conjectures.Goldbach.CosetLograngeAp 1 1
  have hlim := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  obtain ⟨Y,hY⟩ := eventually_atTop.mp (hlim.eventually_ge_atTop (max 30 (512*C)))
  refine ⟨3 * (max X Y + 100), ?_⟩
  intro n hn a hne
  let l := n/3
  let u := 2*n/3
  have hlX : X ≤ l := by dsimp [l]; omega
  have hlY : Y ≤ l := by dsimp [l]; omega
  have hlu : l ≤ u := by dsimp [l,u]; omega
  have hcop := coprime_of_sector n (by omega) a hne
  have error (t : ℕ) (ht : l ≤ t) :
      |(∑ p ∈ range (t+1), apWeight a.val p) - (t : ℝ)/8| ≤ (t : ℝ)/512 := by
    have hlog : max 30 (512*C) ≤ Real.log t := hY t (hlY.trans ht)
    have h30 : 30 ≤ Real.log t := (le_max_left _ _).trans hlog
    have h512 : 512*C ≤ Real.log t := (le_max_right _ _).trans hlog
    have h := hX t (hlX.trans ht) 30 (by decide) (by simpa using h30) a.val a.isLt hcop
    have hphi : (30 : ℕ).totient = 8 := by decide
    simp only [sum_filter, hphi, Nat.cast_ofNat, pow_one] at h
    refine h.trans ?_
    apply (div_le_iff₀ (by linarith : 0 < Real.log t)).mpr
    nlinarith only [mul_nonneg (Nat.cast_nonneg (α := ℝ) t) (sub_nonneg.mpr h512)]
  have hlo := (abs_le.mp (error l le_rfl)).2
  have hup := (abs_le.mp (error u hlu)).1
  apply le_trans _ (ap_sub_le_sector n a)
  have hw : (n : ℝ) ≤ 3*(u:ℝ)-3*(l:ℝ)+2 := by
    have hnat : n + 3*l ≤ 3*u+2 := by dsimp [u,l]; omega
    have hreal : (n:ℝ)+3*(l:ℝ) ≤ 3*(u:ℝ)+2 := by exact_mod_cast hnat
    linarith
  have huN : (u : ℝ) ≤ n := by exact_mod_cast (show u ≤ n by dsimp [u]; omega)
  have hlN : (l : ℝ) ≤ n := by exact_mod_cast (show l ≤ n by dsimp [l]; omega)
  have hn100 : (100 : ℝ) ≤ n := by exact_mod_cast (show 100 ≤ n by omega)
  change (n:ℝ)/32 ≤ (∑ p ∈ range (u+1), apWeight a.val p) -
    ∑ p ∈ range (l+1), apWeight a.val p
  linarith

/-- Each sector lies among the primes up to the full scale. -/
theorem sector_mass_le (n : ℕ) (a : Fin 30) :
    (∑ p ∈ MomentRepair.sector (primes n) label a, Real.log p) ≤ 2*(n:ℝ) := by
  have hs : MomentRepair.sector (primes n) label a ⊆ Nat.primesLE n := by
    intro p hp
    obtain ⟨hi,hp'⟩ := mem_filter.mp (mem_filter.mp hp).1
    have hu := (mem_Icc.mp hi).2
    exact Nat.mem_primesLE.mpr ⟨by omega, hp'⟩
  have hlog : Real.log 4 ≤ 2 := by
    rw [show (4:ℝ) = 2^2 by norm_num, Real.log_pow, Nat.cast_ofNat]
    linarith [Real.log_le_sub_one_of_pos (by norm_num : 0 < (2:ℝ))]
  calc
    _ ≤ ∑ p ∈ Nat.primesLE n, Real.log p :=
      sum_le_sum_of_subset_of_nonneg hs fun p hp _ =>
        Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primesLE hp).one_le)
    _ = Chebyshev.theta n := (Chebyshev.theta_eq_sum_primesLE_log n).symm
    _ ≤ Real.log 4 * n := Chebyshev.theta_le_log4_mul_x (by positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_right hlog (Nat.cast_nonneg _)

end FrozenHecke
