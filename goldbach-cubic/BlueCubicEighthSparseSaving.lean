import Mathlib
import Conjectures.Cuts.Task03400ed3c3aedc6b6eaf1e6b
import Conjectures.Cuts.Task3fe8f4b6a312c7250b2be3b3
import Conjectures.Cuts.Taskfce4f897e7865b76996c44a5

/- Partial results on the cubic eighth moment. The final reduction leaves a count of
octuples with separated cross-side two-term sums and 256 distinct subset sums.
The frozen proposition still requires an upper bound for this count.

The finite count below adapts the Apache-2.0 proof in Taskdda5bdac590d63962e81a07e
by guino-yang. Cauchy–Schwarz is applied on the actual set of index differences.
For the related support-sumset argument see goldbach-proofs Discussion 5542,
Theorem A, and Hughes and Wooley, Discrete restriction for (x,x^3) and related topics,
Section 4. The Fourier identity used below is from Task03400ed3c3aedc6b6eaf1e6b.
The affine-relation estimate is due to p60src in Taskfce4f897e7865b76996c44a5.
The shifted-correlation bound is from Task3fe8f4b6a312c7250b2be3b3 by zsc907. -/

namespace SparseDifferenceSet

open Finset Taskdda5bdAux

def differences (B : Finset ℤ) : Finset ℤ :=
  (B ×ˢ B).image (fun p => p.1 - p.2)

theorem energy_bound (P : Polynomial ℤ) (hP : 3 ≤ P.natDegree) (B : Finset ℤ) (T : ℕ)
    (hT1 : 1 ≤ T)
    (hT : ∀ a ∈ B, ∀ b ∈ B, ∀ c ∈ B, ∀ d ∈ B,
      P.eval c + P.eval d - P.eval a - P.eval b ≠ 0 →
        (sdiv (P.eval c + P.eval d - P.eval a - P.eval b)).card ≤ T) :
    (energy P B).card ≤ (7 * P.natDegree ^ 3 * T ^ 2) * B.card ^ 4 := by
  set D := P.natDegree with hD
  have h4 := four_le P B T hP (by
    intro b hb d hd hne
    have := hT b hb b hb d hd b hb
    rw [show P.eval d + P.eval b - P.eval b - P.eval b = P.eval d - P.eval b by ring] at this
    exact this hne)
  have he := energy_le P B T hP hT
  rw [← hD] at h4 he
  have h4' : (four P B).card ≤ (2 * D ^ 2 * T) * B.card ^ 2 := by
    refine h4.trans (Nat.mul_le_mul_right _ ?_)
    have : D * T ≤ D ^ 2 * T := by
      apply Nat.mul_le_mul_right; nlinarith
    have : D ^ 2 ≤ D ^ 2 * T := Nat.le_mul_of_pos_right _ hT1
    nlinarith
  have he' : (energy P B).card ≤ (7 * D ^ 3 * T ^ 2) * B.card ^ 4 := by
    refine he.trans ?_
    calc
      _ ≤ (2 + D) * ((2 * D ^ 2 * T) * B.card ^ 2 * B.card ^ 2) + D * T ^ 2 * B.card ^ 4 := by
        gcongr
      _ = ((2 + D) * (2 * D ^ 2 * T) + D * T ^ 2) * B.card ^ 4 := by ring
      _ ≤ _ := by
        apply Nat.mul_le_mul_right
        have t : T ≤ T ^ 2 := by nlinarith
        have k1 : (2 + D) * (2 * D ^ 2 * T) ≤ (2 + D) * (2 * D ^ 2 * T ^ 2) := by gcongr
        have k2 : (2 + D) * (2 * D ^ 2) + D ≤ 7 * D ^ 3 := by nlinarith [sq_nonneg D]
        calc
          _ ≤ (2 + D) * (2 * D ^ 2 * T ^ 2) + D * T ^ 2 := by omega
          _ = ((2 + D) * (2 * D ^ 2) + D) * T ^ 2 := by ring
          _ ≤ _ := Nat.mul_le_mul_right _ k2
  exact he'

theorem integer_count (P : Polynomial ℤ) (hP : 3 ≤ P.natDegree) (B : Finset ℤ) (T : ℕ)
    (hT1 : 1 ≤ T)
    (hT : ∀ a ∈ B, ∀ b ∈ B, ∀ c ∈ B, ∀ d ∈ B,
      P.eval c + P.eval d - P.eval a - P.eval b ≠ 0 →
        (sdiv (P.eval c + P.eval d - P.eval a - P.eval b)).card ≤ T) :
    ((quads B ×ˢ quads B).filter (fun p => wt P p.1 = wt P p.2)).card ≤
      (differences B).card * ((7 * P.natDegree ^ 3 * T ^ 2) * B.card ^ 4) := by
  have hcs := cauchy_count (quads B) (wt P) gp (differences B) (by
    intro t ht
    obtain ⟨h1, h2, _, _⟩ := (mem_quads B).mp ht
    exact mem_image.mpr ⟨(t.1, t.2.1), mem_product.mpr ⟨h1, h2⟩, rfl⟩)
  exact hcs.trans (Nat.mul_le_mul_left _ (energy_bound P hP B T hT1 hT))

def indexDifferences (A : Finset ℕ) : Finset ℤ :=
  differences (A.image (fun n : ℕ => (n : ℤ)))

theorem count (P : Polynomial ℤ) (hP : 3 ≤ P.natDegree) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 2 ≤ M → ∀ A ⊆ Icc 1 M,
      ((((Fintype.piFinset fun _ : Fin 4 => A) ×ˢ (Fintype.piFinset fun _ : Fin 4 => A)).filter
        (fun p => ∑ i, P.eval ((p.1 i : ℕ) : ℤ) = ∑ i, P.eval ((p.2 i : ℕ) : ℤ))).card : ℝ) ≤
        C * (M : ℝ) ^ ε * ((indexDifferences A).card : ℝ) * (A.card : ℝ) ^ 4 := by
  classical
  obtain ⟨C, hC, hU⟩ := uniform (4 * (lsum P).natAbs) P.natDegree (ε / 2) (by linarith)
  refine ⟨7 * (P.natDegree : ℝ) ^ 3 * C ^ 2, by
    have : (0 : ℝ) < P.natDegree := by exact_mod_cast (by omega : 0 < P.natDegree)
    positivity, ?_⟩
  intro M hM A hA
  have hM1 : 1 ≤ M := by omega
  have hb : (1 : ℝ) ≤ M := by exact_mod_cast hM1
  set B : Finset ℤ := A.image (fun n : ℕ => (n : ℤ)) with hBdef
  have hBc : B.card = A.card := card_image_of_injective _ Nat.cast_injective
  have hB : ∀ x ∈ B, 1 ≤ x ∧ x ≤ (M : ℤ) := by
    intro x hx
    rw [hBdef, mem_image] at hx
    obtain ⟨n, hn, rfl⟩ := hx
    have := mem_Icc.mp (hA hn)
    exact ⟨by exact_mod_cast this.1, by exact_mod_cast this.2⟩
  have hl : 0 ≤ lsum P := sum_nonneg (fun _ _ => abs_nonneg _)
  set R : ℝ := C * (M : ℝ) ^ (ε / 2) with hR
  have hR1 : 1 ≤ R := by
    have : (1 : ℝ) ≤ (M : ℝ) ^ (ε / 2) := Real.one_le_rpow hb (by linarith)
    rw [hR]; nlinarith
  have hT1 : 1 ≤ ⌊R⌋₊ := Nat.le_floor (by simpa using hR1)
  have key := integer_count P hP B ⌊R⌋₊ hT1 (by
    intro a ha b hb' c hc d hd _
    apply Nat.le_floor
    apply hU M hM1
    have e1 := abs_eval_le P M hM1 a (hB a ha)
    have e2 := abs_eval_le P M hM1 b (hB b hb')
    have e3 := abs_eval_le P M hM1 c (hB c hc)
    have e4 := abs_eval_le P M hM1 d (hB d hd)
    have : |P.eval c + P.eval d - P.eval a - P.eval b| ≤ 4 * (lsum P * (M : ℤ) ^ P.natDegree) := by
      rw [abs_le] at *
      constructor <;> linarith [e1.1, e1.2, e2.1, e2.2, e3.1, e3.2, e4.1, e4.2]
    zify
    rw [abs_of_nonneg hl]
    linarith)
  have hinj : (((Fintype.piFinset fun _ : Fin 4 => A) ×ˢ (Fintype.piFinset fun _ : Fin 4 => A)).filter
        (fun p => ∑ i, P.eval ((p.1 i : ℕ) : ℤ) = ∑ i, P.eval ((p.2 i : ℕ) : ℤ))).card ≤
      ((quads B ×ˢ quads B).filter (fun p => wt P p.1 = wt P p.2)).card := by
    apply card_le_card_of_injOn (fun p : (Fin 4 → ℕ) × (Fin 4 → ℕ) =>
      ((((p.1 0 : ℕ) : ℤ), ((p.2 0 : ℕ) : ℤ), ((p.1 1 : ℕ) : ℤ), ((p.1 2 : ℕ) : ℤ)),
       (((p.2 1 : ℕ) : ℤ), ((p.1 3 : ℕ) : ℤ), ((p.2 2 : ℕ) : ℤ), ((p.2 3 : ℕ) : ℤ))))
    · rintro ⟨y, z⟩ hp
      simp only [coe_filter, mem_product, Fintype.mem_piFinset, Set.mem_ofPred_eq,
        Fin.sum_univ_four] at hp
      have mB : ∀ n ∈ A, ((n : ℕ) : ℤ) ∈ B := fun n hn => mem_image_of_mem _ hn
      refine mem_coe.mpr (mem_filter.mpr ⟨mem_product.mpr ⟨(mem_quads B).mpr
        ⟨mB _ (hp.1.1 0), mB _ (hp.1.2 0), mB _ (hp.1.1 1), mB _ (hp.1.1 2)⟩,
        (mem_quads B).mpr
        ⟨mB _ (hp.1.2 1), mB _ (hp.1.1 3), mB _ (hp.1.2 2), mB _ (hp.1.2 3)⟩⟩, ?_⟩)
      simp only [wt]
      linarith [hp.2]
    · rintro ⟨y, z⟩ _ ⟨y', z'⟩ _ h
      simp only [Prod.mk.injEq, Nat.cast_inj] at h
      obtain ⟨⟨h1, h2, h3, h4⟩, h5, h6, h7, h8⟩ := h
      simp only [Prod.mk.injEq]
      constructor
      · funext i; fin_cases i <;> assumption
      · funext i; fin_cases i <;> assumption
  have hfl : ((⌊R⌋₊ : ℕ) : ℝ) ≤ R := Nat.floor_le (by linarith)
  have hRsq : R ^ 2 = C ^ 2 * (M : ℝ) ^ ε := by
    rw [hR, mul_pow]
    congr 1
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg M)]
    congr 1
    push_cast
    ring
  have hd : (differences B).card = (indexDifferences A).card := rfl
  calc
    _ ≤ ((((differences B).card * ((7 * P.natDegree ^ 3 * ⌊R⌋₊ ^ 2) * B.card ^ 4) : ℕ)) : ℝ) := by
      exact_mod_cast hinj.trans key
    _ = (differences B).card * ((7 * (P.natDegree : ℝ) ^ 3 * ((⌊R⌋₊ : ℕ) : ℝ) ^ 2) * (A.card : ℝ) ^ 4) := by
      rw [hBc]; push_cast; ring
    _ ≤ (differences B).card * ((7 * (P.natDegree : ℝ) ^ 3 * R ^ 2) * (A.card : ℝ) ^ 4) := by
      gcongr
    _ = _ := by rw [hRsq, hd]; ring

end SparseDifferenceSet

namespace BlueCubicSparse

open SparseDifferenceSet

noncomputable def kernel (P : Polynomial ℤ) (A : Finset ℕ) (t : ℝ) : ℂ :=
  ∑ n ∈ A, Complex.exp
    (2 * (Real.pi : ℂ) * Complex.I * ((P.eval (n : ℤ) : ℤ) : ℂ) * (t : ℂ))

lemma eighth_eq_count (P : Polynomial ℤ) (A : Finset ℕ) :
    (∫ t in (0 : ℝ)..1, ‖kernel P A t‖ ^ 8) = (Task0340Aux.cnt P A 4 : ℝ) := by
  have hkernel (t : ℝ) :
      kernel P A t = ∑ n ∈ A, Task0340Aux.e (P.eval (n : ℤ)) t := by
    unfold kernel Task0340Aux.e
    apply Finset.sum_congr rfl
    intro n hn
    congr 1
    ring
  simp_rw [hkernel]
  exact Task0340Aux.moment 4 (fun n => P.eval (n : ℤ)) A

theorem eighth_difference_bound (P : Polynomial ℤ) (hP : P.natDegree = 3)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 2 ≤ M → ∀ A ⊆ Finset.Icc 1 M,
      (∫ t in (0 : ℝ)..1, ‖kernel P A t‖ ^ 8) ≤
        C * (M : ℝ) ^ ε * ((indexDifferences A).card : ℝ) * (A.card : ℝ) ^ 4 := by
  obtain ⟨C, hC, h⟩ := SparseDifferenceSet.count P hP.ge ε hε
  refine ⟨C, hC, fun M hM A hA => ?_⟩
  rw [eighth_eq_count]
  exact h M hM A hA

theorem small_difference_set (P : Polynomial ℤ) (hP : P.natDegree = 3)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 2 ≤ M → ∀ A ⊆ Finset.Icc 1 M,
      ((indexDifferences A).card : ℝ) ≤ (M : ℝ) ^ (7/8 : ℝ) + A.card →
      (∫ t in (0 : ℝ)..1, ‖kernel P A t‖ ^ 8) ≤ C * (M : ℝ) ^ ε *
        ((M : ℝ) ^ (7/8 : ℝ) * (A.card : ℝ) ^ 4 + (A.card : ℝ) ^ 5) := by
  obtain ⟨C, hC, h⟩ := eighth_difference_bound P hP ε hε
  refine ⟨C, hC, fun M hM A hA hD => (h M hM A hA).trans ?_⟩
  calc
    _ ≤ C * (M : ℝ) ^ ε * ((M : ℝ) ^ (7/8 : ℝ) + A.card) * (A.card : ℝ) ^ 4 := by
      gcongr
    _ = _ := by ring

theorem small_card (P : Polynomial ℤ) (hP : P.natDegree = 3) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 2 ≤ M → ∀ A ⊆ Finset.Icc 1 M,
      (A.card : ℝ) ≤ (M : ℝ) ^ (7/16 : ℝ) →
      (∫ t in (0 : ℝ)..1, ‖kernel P A t‖ ^ 8) ≤ C * (M : ℝ) ^ ε *
        ((M : ℝ) ^ (7/8 : ℝ) * (A.card : ℝ) ^ 4 + (A.card : ℝ) ^ 5) := by
  obtain ⟨C, hC, h⟩ := small_difference_set P hP ε hε
  refine ⟨C, hC, fun M hM A hA hZ => h M hM A hA ?_⟩
  have hcard : (indexDifferences A).card ≤ A.card ^ 2 := by
    unfold indexDifferences differences
    refine Finset.card_image_le.trans ?_
    rw [Finset.card_product, Finset.card_image_of_injective _ Nat.cast_injective, pow_two]
  calc
    _ ≤ (A.card : ℝ) ^ 2 := by exact_mod_cast hcard
    _ ≤ ((M : ℝ) ^ (7/16 : ℝ)) ^ 2 := by gcongr
    _ = (M : ℝ) ^ (7/8 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg M)]
      norm_num
    _ ≤ _ := le_add_of_nonneg_right (Nat.cast_nonneg A.card)

theorem absorb_linear_bound (P : Polynomial ℤ) (hP : P.natDegree = 3)
    (η ε : ℝ) (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 2 ≤ M → ∀ A ⊆ Finset.Icc 1 M,
      (M : ℝ) ^ (1 + η - ε) ≤ (M : ℝ) ^ (7/8 : ℝ) + A.card →
      (∫ t in (0 : ℝ)..1, ‖kernel P A t‖ ^ 8) ≤ C * (M : ℝ) ^ ε *
        ((M : ℝ) ^ (7/8 : ℝ) * (A.card : ℝ) ^ 4 + (A.card : ℝ) ^ 5) := by
  obtain ⟨C, hC, h⟩ := Taskdda5bdAux.main P hP.ge (1 + η) (by linarith)
  refine ⟨C, hC, fun M hM A hA hscale => ?_⟩
  have hMpos : (0 : ℝ) < M := by exact_mod_cast (by omega : 0 < M)
  rw [eighth_eq_count]
  refine (h M hM A hA).trans ?_
  have hsplit : (M : ℝ) ^ (1 + η) = (M : ℝ) ^ ε * (M : ℝ) ^ (1 + η - ε) := by
    rw [← Real.rpow_add hMpos]
    congr 1
    ring
  rw [hsplit]
  calc
    _ ≤ C * ((M : ℝ) ^ ε * ((M : ℝ) ^ (7/8 : ℝ) + A.card)) * (A.card : ℝ) ^ 4 := by gcongr
    _ = _ := by ring

theorem large_epsilon (P : Polynomial ℤ) (hP : P.natDegree = 3)
    (ε : ℝ) (hε : 1/8 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 2 ≤ M → ∀ A ⊆ Finset.Icc 1 M,
      (∫ t in (0 : ℝ)..1, ‖kernel P A t‖ ^ 8) ≤ C * (M : ℝ) ^ ε *
        ((M : ℝ) ^ (7/8 : ℝ) * (A.card : ℝ) ^ 4 + (A.card : ℝ) ^ 5) := by
  obtain ⟨C, hC, h⟩ := absorb_linear_bound P hP (ε - 1/8) ε (by linarith)
  refine ⟨C, hC, fun M hM A hA => h M hM A hA ?_⟩
  rw [show 1 + (ε - 1/8) - ε = 7/8 by ring]
  exact le_add_of_nonneg_right (Nat.cast_nonneg A.card)

end BlueCubicSparse


namespace SparseWindow

open Finset

def win (A : Finset ℕ) (H j : ℕ) : Finset ℕ :=
  A.filter (fun n => n / H = j ∨ n / H = j + 1)

def collisions (P : Polynomial ℤ) (A : Finset ℕ) :
    Finset ((Fin 4 → ℕ) × (Fin 4 → ℕ)) :=
  let T := Fintype.piFinset fun _ : Fin 4 => A
  (T ×ˢ T).filter (fun z =>
    ∑ i, P.eval ((z.1 i : ℕ) : ℤ) = ∑ i, P.eval ((z.2 i : ℕ) : ℤ))

def clustered (P : Polynomial ℤ) (A : Finset ℕ) (H : ℕ) :
    Finset ((Fin 4 → ℕ) × (Fin 4 → ℕ)) :=
  (collisions P A).filter fun z =>
    ∃ m ∈ A, ∀ i, (m ≤ z.1 i ∧ z.1 i ≤ m + H) ∧ (m ≤ z.2 i ∧ z.2 i ≤ m + H)

theorem cover (P : Polynomial ℤ) (A : Finset ℕ) (H : ℕ) (hH : 0 < H) :
    clustered P A H ⊆ (A.image (fun n => n / H)).biUnion (fun j => collisions P (win A H j)) := by
  intro z hz
  obtain ⟨hcol, hmspan⟩ := mem_filter.mp hz
  obtain ⟨m,hm,hw⟩ := hmspan
  obtain ⟨hpair, hwt⟩ := mem_filter.mp hcol
  obtain ⟨hx, hy⟩ := mem_product.mp hpair
  refine mem_biUnion.mpr ⟨m / H, mem_image_of_mem _ hm, mem_filter.mpr ⟨mem_product.mpr ⟨?_, ?_⟩, hwt⟩⟩
  all_goals
    apply Fintype.mem_piFinset.mpr
    intro i
  · apply mem_filter.mpr
    refine ⟨Fintype.mem_piFinset.mp hx i, ?_⟩
    have hlo := Nat.div_le_div_right (c := H) (hw i).1.1
    have hhi := Nat.div_le_div_right (c := H) (hw i).1.2
    rw [Nat.add_div_right _ hH] at hhi
    omega
  · apply mem_filter.mpr
    refine ⟨Fintype.mem_piFinset.mp hy i, ?_⟩
    have hlo := Nat.div_le_div_right (c := H) (hw i).2.1
    have hhi := Nat.div_le_div_right (c := H) (hw i).2.2
    rw [Nat.add_div_right _ hH] at hhi
    omega

theorem window_mass (A J : Finset ℕ) (H : ℕ) :
    ∑ j ∈ J, (win A H j).card ≤ 2 * A.card := by
  classical
  calc
    _ = ∑ j ∈ J, ∑ n ∈ A, if n / H = j ∨ n / H = j + 1 then 1 else 0 := by
      simp [win, Finset.sum_boole]
    _ = ∑ n ∈ A, ∑ j ∈ J, if n / H = j ∨ n / H = j + 1 then 1 else 0 := Finset.sum_comm
    _ ≤ ∑ _n ∈ A, 2 := by
      apply Finset.sum_le_sum
      intro n _
      rw [Finset.sum_boole]
      have hsub : J.filter (fun j => n/H = j ∨ n/H = j+1) ⊆ {n/H, n/H-1} := by
        intro j hj
        simp only [mem_insert, mem_singleton]
        obtain ha | ha := (mem_filter.mp hj).2 <;> omega
      exact (card_le_card hsub).trans (by exact Finset.card_le_two)
    _ = _ := by simp [mul_comm]

theorem window_diffs (A : Finset ℕ) (H j : ℕ) (hH : 0 < H) :
    (SparseDifferenceSet.indexDifferences (win A H j)).card ≤ 5*H := by
  have hh {a : ℕ} (ha : a ∈ win A H j) : j*H ≤ a ∧ a < (j+2)*H := by
    have h := (mem_filter.mp ha).2
    exact ⟨(Nat.le_div_iff_mul_le hH).mp (by omega), (Nat.div_lt_iff_lt_mul hH).mp (by omega)⟩
  have hs : SparseDifferenceSet.indexDifferences (win A H j) ⊆ Icc (-(2*(H:ℤ))) (2*(H:ℤ)) := by
    intro d hd
    obtain ⟨⟨u,v⟩, hp, rfl⟩ := mem_image.mp hd
    obtain ⟨hu,hv⟩ := mem_product.mp hp
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hu
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hv
    have h1 := hh ha
    have h2 := hh hb
    rw [Nat.add_mul] at h1 h2
    apply mem_Icc.mpr
    exact ⟨by dsimp; omega, by dsimp; omega⟩
  refine (card_le_card hs).trans ?_
  rw [Int.card_Icc]
  omega

theorem clustered_bound (P : Polynomial ℤ) (hp : 3 ≤ P.natDegree) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 2 ≤ M → ∀ A ⊆ Icc 1 M, ∀ H : ℕ, 0 < H →
       ((clustered P A H).card : ℝ) ≤ C * (M:ℝ)^ε * H * (A.card : ℝ)^4 := by
  classical
  obtain ⟨C,hC,h⟩ := SparseDifferenceSet.count P hp ε hε
  refine ⟨10*C, by positivity, ?_⟩
  intro M hM A hA H hH
  let J := A.image (fun n => n/H)
  have packs : (clustered P A H).card ≤ ∑ j ∈ J, (collisions P (win A H j)).card :=
    (Finset.card_le_card (cover P A H hH)).trans Finset.card_biUnion_le
  have mass : (∑ j ∈ J, ((win A H j).card : ℝ)) ≤ 2*(A.card:ℝ) := by
    exact_mod_cast window_mass A J H
  have shell (j : ℕ) : ((collisions P (win A H j)).card : ℝ) ≤
      (C * (M:ℝ)^ε * (5*H) * (A.card : ℝ)^3) * ((win A H j).card : ℝ) := by
    have hsub : win A H j ⊆ A := filter_subset _ _
    have hcard : ((win A H j).card : ℝ) ≤ (A.card : ℝ) := by exact_mod_cast card_le_card hsub
    have hdiff : ((SparseDifferenceSet.indexDifferences (win A H j)).card : ℝ) ≤ 5*H := by
      exact_mod_cast window_diffs A H j hH
    calc
      _ ≤ _ := h M hM _ (hsub.trans hA)
      _ = C*(M:ℝ)^ε * ((SparseDifferenceSet.indexDifferences (win A H j)).card : ℝ) *
          ((win A H j).card:ℝ)^3 * ((win A H j).card:ℝ) := by ring
      _ ≤ _ := by gcongr
  calc
    _ ≤ ∑ j ∈ J, ((collisions P (win A H j)).card : ℝ) := by exact_mod_cast packs
    _ ≤ ∑ j ∈ J, ((C * (M:ℝ)^ε * (5*H) * (A.card:ℝ)^3) * ((win A H j).card:ℝ)) :=
      sum_le_sum (fun j _ => shell j)
    _ = (C * (M:ℝ)^ε * (5*H) * (A.card:ℝ)^3) * ∑ j ∈ J, ((win A H j).card:ℝ) := by rw [mul_sum]
    _ ≤ (C * (M:ℝ)^ε * (5*H) * (A.card:ℝ)^3) * (2*(A.card:ℝ)) := by gcongr
    _ = _ := by ring

end SparseWindow

namespace SparseResidual

open Finset Task0340Aux GoldbachCubicFiveRelations GoldbachCubicFullAffine

abbrev PairOfQuads := (Fin 4 → ℕ) × (Fin 4 → ℕ)

abbrev collisions := SparseWindow.collisions

def hasDefect (B : Finset ℤ) (q : PairOfQuads) : Prop :=
  ∃ c : Fin 8 → Fin 3, (∃ i, c i ≠ 1) ∧ fullAffine (ternaryCoeff c) (join q) ∈ B

noncomputable def core (P : Polynomial ℤ) (A : Finset ℕ) (B : Finset ℤ) : ℕ := by
  classical
  exact ((collisions P A).filter fun q => ¬hasDefect B q).card

theorem split_count (P : Polynomial ℤ) (A : Finset ℕ) (B : Finset ℤ) :
    letI := Classical.propDecidable
    cnt P A 4 = ((collisions P A).filter (hasDefect B)).card + core P A B := by
  classical
  exact (card_filter_add_card_filter_not (s := collisions P A) (hasDefect B)).symm

theorem count_le_core (P : Polynomial ℤ) (hP : P.natDegree = 3) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 1 ≤ M → ∀ A ⊆ Icc 1 M, ∀ B : Finset ℤ,
      (cnt P A 4 : ℝ) ≤ C * (B.card : ℝ) * (M : ℝ)^ε * (A.card : ℝ)^5 + core P A B := by
  classical
  obtain ⟨C,hC,h⟩ := fixed_height_one_collision_count P hP ε hε
  let H := (univ : Finset (Fin 8 → Fin 3)).filter fun c => ∃ i, c i ≠ 1
  refine ⟨C * ((H.card : ℝ)+1), by positivity, ?_⟩
  intro M hM A hA B
  let X := (collisions P A).filter (hasDefect B)
  let F (p : (Fin 8 → Fin 3) × ℤ) :=
    (collisions P A).filter fun q => fullAffine (ternaryCoeff p.1) (join q) = p.2
  have cover : X ⊆ (H ×ˢ B).biUnion F := by
    intro q hq
    obtain ⟨hq,c,hc,hb⟩ := mem_filter.mp hq
    exact mem_biUnion.mpr ⟨(c,_),mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _,hc⟩,hb⟩,
      mem_filter.mpr ⟨hq,rfl⟩⟩
  have each (p) (hp : p ∈ H ×ˢ B) : ((F p).card : ℝ) ≤ C*(M:ℝ)^ε*(A.card:ℝ)^5 := by
    have hc : ∃ i, p.1 i ≠ 1 := (mem_filter.mp (mem_product.mp hp).1).2
    obtain ⟨i,hi⟩ := hc
    have he := h M hM A hA (ternaryCoeff p.1) (ternaryCoeff_bounds _)
      ⟨i,(ternaryCoeff_ne_zero _ _).mpr hi⟩ p.2 ((F p).image join)
    rw [← card_image_of_injective (F p) join_injective]
    apply he
    intro z hz
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hz
    obtain ⟨hm,hd⟩ := mem_filter.mp hq
    obtain ⟨ht,hw⟩ := mem_filter.mp hm
    obtain ⟨h1,h2⟩ := mem_product.mp ht
    refine ⟨join_mem (Fintype.mem_piFinset.mp h1) (Fintype.mem_piFinset.mp h2), ?_, hd⟩
    rw [join_balance]
    exact sub_eq_zero.mpr hw
  have hbound : (X.card : ℝ) ≤ (C*((H.card : ℝ)+1)) * (B.card:ℝ) * (M:ℝ)^ε * (A.card:ℝ)^5 := by
    calc
      _ ≤ ∑ p ∈ H ×ˢ B, ((F p).card : ℝ) := by
        exact_mod_cast (card_le_card cover).trans card_biUnion_le
      _ ≤ ∑ _p ∈ H ×ˢ B, C*(M:ℝ)^ε*(A.card:ℝ)^5 := sum_le_sum each
      _ = ((H.card : ℝ)*(B.card:ℝ))*(C*(M:ℝ)^ε*(A.card:ℝ)^5) := by
        simp only [sum_const, nsmul_eq_mul, card_product, Nat.cast_mul]
      _ ≤ ((H.card : ℝ)+1)*(B.card:ℝ)*(C*(M:ℝ)^ε*(A.card:ℝ)^5) := by
        gcongr
        linarith
      _ = _ := by ring
  have hsplit : cnt P A 4 = X.card + core P A B := split_count P A B
  rw [hsplit, Nat.cast_add]
  exact add_le_add hbound le_rfl

end SparseResidual

namespace SparseNearPairs

open Finset Taskdda5bdAux GoldbachShiftedFiberCounts

theorem integer_count (P : Polynomial ℤ) (hP : 3 ≤ P.natDegree) (B H : Finset ℤ) (T : ℕ)
    (hT1 : 1 ≤ T)
    (hT : ∀ a ∈ B, ∀ b ∈ B, ∀ c ∈ B, ∀ d ∈ B,
      P.eval c + P.eval d - P.eval a - P.eval b ≠ 0 →
        (sdiv (P.eval c + P.eval d - P.eval a - P.eval b)).card ≤ T) :
    ((quads B ×ˢ quads B).filter (fun p => wt P p.1 = wt P p.2 ∧ gp p.1 - gp p.2 ∈ H)).card ≤
      H.card * ((7 * P.natDegree ^ 3 * T ^ 2) * B.card ^ 4) := by
  have he' := SparseDifferenceSet.energy_bound P hP B T hT1 hT
  let f (q : Q4) : ℤ × ℤ := (wt P q, gp q)
  let S := (quads B ×ˢ quads B).filter (fun p => wt P p.1 = wt P p.2 ∧ gp p.1 - gp p.2 ∈ H)
  have hsub : S ⊆ H.biUnion (fun d => correlation (quads B) f (0,d)) := by
    intro z hz
    obtain ⟨hq,hw,hd⟩ := mem_filter.mp hz
    apply mem_biUnion.mpr
    refine ⟨gp z.1-gp z.2,hd, mem_filter.mpr ⟨hq,Prod.ext ?_ ?_⟩⟩
    · simpa [f] using hw
    · change gp z.1 = gp z.2 + (gp z.1-gp z.2)
      omega
  have eqzero : correlation (quads B) f 0 = energy P B := by
    ext p
    simp [correlation, energy, f, Prod.mk.injEq]
  calc
    _ ≤ _ := (card_le_card hsub).trans card_biUnion_le
    _ ≤ ∑ _d ∈ H, ((7 * P.natDegree ^ 3 * T ^ 2) * B.card ^ 4) := by
      refine sum_le_sum (fun d _ => ?_)
      exact (correlation_card_le_zero (quads B) f (0,d)).trans (by rw [eqzero]; exact he')
    _ = _ := by simp

abbrev QuadPair := (Fin 4 → ℕ) × (Fin 4 → ℕ)

def gap (p : QuadPair) : ℤ := ((p.1 0 : ℕ) : ℤ) - p.2 0 - (((p.2 1 : ℕ) : ℤ) - p.1 3)

theorem count (P : Polynomial ℤ) (hP : 3 ≤ P.natDegree) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 2 ≤ M → ∀ A ⊆ Icc 1 M, ∀ H : Finset ℤ,
      ((((Fintype.piFinset fun _ : Fin 4 => A) ×ˢ (Fintype.piFinset fun _ : Fin 4 => A)).filter
        (fun p => (∑ i, P.eval ((p.1 i : ℕ) : ℤ) = ∑ i, P.eval ((p.2 i : ℕ) : ℤ)) ∧ gap p ∈ H)).card : ℝ) ≤
        C * (M : ℝ) ^ ε * (H.card : ℝ) * (A.card : ℝ) ^ 4 := by
  classical
  obtain ⟨C, hC, hU⟩ := uniform (4 * (lsum P).natAbs) P.natDegree (ε / 2) (by linarith)
  refine ⟨7 * (P.natDegree : ℝ) ^ 3 * C ^ 2, by
    have : (0 : ℝ) < P.natDegree := by exact_mod_cast (by omega : 0 < P.natDegree)
    positivity, ?_⟩
  intro M hM A hA H
  have hM1 : 1 ≤ M := by omega
  have hb : (1 : ℝ) ≤ M := by exact_mod_cast hM1
  set B : Finset ℤ := A.image (fun n : ℕ => (n : ℤ)) with hBdef
  have hBc : B.card = A.card := card_image_of_injective _ Nat.cast_injective
  have hB : ∀ x ∈ B, 1 ≤ x ∧ x ≤ (M : ℤ) := by
    intro x hx
    rw [hBdef, mem_image] at hx
    obtain ⟨n, hn, rfl⟩ := hx
    have := mem_Icc.mp (hA hn)
    exact ⟨by exact_mod_cast this.1, by exact_mod_cast this.2⟩
  have hl : 0 ≤ lsum P := sum_nonneg (fun _ _ => abs_nonneg _)
  set R : ℝ := C * (M : ℝ) ^ (ε / 2) with hR
  have hR1 : 1 ≤ R := by
    have : (1 : ℝ) ≤ (M : ℝ) ^ (ε / 2) := Real.one_le_rpow hb (by linarith)
    rw [hR]; nlinarith
  have hT1 : 1 ≤ ⌊R⌋₊ := Nat.le_floor (by simpa using hR1)
  have key := integer_count P hP B H ⌊R⌋₊ hT1 (by
    intro a ha b hb' c hc d hd _
    apply Nat.le_floor
    apply hU M hM1
    have e1 := abs_eval_le P M hM1 a (hB a ha)
    have e2 := abs_eval_le P M hM1 b (hB b hb')
    have e3 := abs_eval_le P M hM1 c (hB c hc)
    have e4 := abs_eval_le P M hM1 d (hB d hd)
    have : |P.eval c + P.eval d - P.eval a - P.eval b| ≤ 4 * (lsum P * (M : ℤ) ^ P.natDegree) := by
      rw [abs_le] at *
      constructor <;> linarith [e1.1, e1.2, e2.1, e2.2, e3.1, e3.2, e4.1, e4.2]
    zify
    rw [abs_of_nonneg hl]
    linarith)
  have hinj : (((Fintype.piFinset fun _ : Fin 4 => A) ×ˢ (Fintype.piFinset fun _ : Fin 4 => A)).filter
        (fun p => (∑ i, P.eval ((p.1 i : ℕ) : ℤ) = ∑ i, P.eval ((p.2 i : ℕ) : ℤ)) ∧ gap p ∈ H)).card ≤
      ((quads B ×ˢ quads B).filter (fun p => wt P p.1 = wt P p.2 ∧ gp p.1 - gp p.2 ∈ H)).card := by
    apply card_le_card_of_injOn (fun p : (Fin 4 → ℕ) × (Fin 4 → ℕ) =>
      ((((p.1 0 : ℕ) : ℤ), ((p.2 0 : ℕ) : ℤ), ((p.1 1 : ℕ) : ℤ), ((p.1 2 : ℕ) : ℤ)),
       (((p.2 1 : ℕ) : ℤ), ((p.1 3 : ℕ) : ℤ), ((p.2 2 : ℕ) : ℤ), ((p.2 3 : ℕ) : ℤ))))
    · rintro ⟨y, z⟩ hp
      simp only [coe_filter, mem_product, Fintype.mem_piFinset, Set.mem_ofPred_eq,
        Fin.sum_univ_four] at hp
      have mB : ∀ n ∈ A, ((n : ℕ) : ℤ) ∈ B := fun n hn => mem_image_of_mem _ hn
      refine mem_coe.mpr (mem_filter.mpr ⟨mem_product.mpr ⟨(mem_quads B).mpr
        ⟨mB _ (hp.1.1 0), mB _ (hp.1.2 0), mB _ (hp.1.1 1), mB _ (hp.1.1 2)⟩,
        (mem_quads B).mpr
        ⟨mB _ (hp.1.2 1), mB _ (hp.1.1 3), mB _ (hp.1.2 2), mB _ (hp.1.2 3)⟩⟩, ?_, hp.2.2⟩)
      simp only [wt]
      linarith [hp.2.1]
    · rintro ⟨y, z⟩ _ ⟨y', z'⟩ _ h
      simp only [Prod.mk.injEq, Nat.cast_inj] at h
      obtain ⟨⟨h1, h2, h3, h4⟩, h5, h6, h7, h8⟩ := h
      simp only [Prod.mk.injEq]
      constructor
      · funext i; fin_cases i <;> assumption
      · funext i; fin_cases i <;> assumption
  have hfl : ((⌊R⌋₊ : ℕ) : ℝ) ≤ R := Nat.floor_le (by linarith)
  have hRsq : R ^ 2 = C ^ 2 * (M : ℝ) ^ ε := by
    rw [hR, mul_pow]
    congr 1
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg M)]
    congr 1
    push_cast
    ring
  calc
    _ ≤ (((H.card * ((7 * P.natDegree ^ 3 * ⌊R⌋₊ ^ 2) * B.card ^ 4) : ℕ)) : ℝ) := by
      exact_mod_cast hinj.trans key
    _ = H.card * ((7 * (P.natDegree : ℝ) ^ 3 * ((⌊R⌋₊ : ℕ) : ℝ) ^ 2) * (A.card : ℝ) ^ 4) := by
      rw [hBc]; push_cast; ring
    _ ≤ H.card * ((7 * (P.natDegree : ℝ) ^ 3 * R ^ 2) * (A.card : ℝ) ^ 4) := by
      gcongr
    _ = _ := by rw [hRsq]; ring


abbrev Label := Equiv.Perm (Fin 4) × Equiv.Perm (Fin 4)

def permute (l : Label) (z : QuadPair) : QuadPair := (z.1 ∘ l.1, z.2 ∘ l.2)

abbrev raw := SparseWindow.collisions

def anyPairs (P : Polynomial ℤ) (A : Finset ℕ) (H : Finset ℤ) : Finset QuadPair :=
  (raw P A).filter (fun z => ∃ l : Label, gap (permute l z) ∈ H)

theorem permute_inj (l : Label) : Function.Injective (permute l) := by
  intro x y h
  have h1 : x.1 ∘ l.1 = y.1 ∘ l.1 := congrArg Prod.fst h
  have h2 : x.2 ∘ l.2 = y.2 ∘ l.2 := congrArg Prod.snd h
  exact Prod.ext (l.1.surjective.injective_comp_right h1) (l.2.surjective.injective_comp_right h2)

theorem permute_raw (P : Polynomial ℤ) (A : Finset ℕ) (l : Label) (z : QuadPair)
    (hz : z ∈ raw P A) : permute l z ∈ raw P A := by
  obtain ⟨hm,hw⟩ := mem_filter.mp hz
  obtain ⟨hx,hy⟩ := mem_product.mp hm
  apply mem_filter.mpr
  refine ⟨mem_product.mpr ⟨Fintype.mem_piFinset.mpr (fun i => Fintype.mem_piFinset.mp hx (l.1 i)),
    Fintype.mem_piFinset.mpr (fun i => Fintype.mem_piFinset.mp hy (l.2 i))⟩,?_⟩
  exact (Equiv.sum_comp l.1 (fun i => P.eval ((z.1 i : ℕ) : ℤ))).trans
    (hw.trans (Equiv.sum_comp l.2 (fun i => P.eval ((z.2 i : ℕ) : ℤ))).symm)

theorem all_labels (P : Polynomial ℤ) (hP : 3 ≤ P.natDegree) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 2 ≤ M → ∀ A ⊆ Icc 1 M, ∀ H : Finset ℤ,
      ((anyPairs P A H).card : ℝ) ≤ C * (M : ℝ) ^ ε * (H.card : ℝ) * (A.card : ℝ) ^ 4 := by
  classical
  obtain ⟨C,hC,h⟩ := count P hP ε hε
  refine ⟨C * Fintype.card Label, by positivity,?_⟩
  intro M hM A hA H
  let T := raw P A
  let X (l : Label) := T.filter (fun z => gap (permute l z) ∈ H)
  let Y := T.filter (fun z => gap z ∈ H)
  have hy : (Y.card : ℝ) ≤ C * (M : ℝ)^ε * H.card * (A.card : ℝ)^4 := by
    simpa only [Y, T, raw, SparseWindow.collisions, filter_filter] using h M hM A hA H
  have hx (l : Label) : (X l).card ≤ Y.card := by
    apply card_le_card_of_injOn (permute l) _ (permute_inj l).injOn
    intro z hz
    obtain ⟨hm,hp⟩ := mem_filter.mp hz
    exact mem_filter.mpr ⟨permute_raw P A l z hm,hp⟩
  have cover : anyPairs P A H ⊆ univ.biUnion X := by
    intro z hz
    obtain ⟨hm,l,hl⟩ := mem_filter.mp hz
    exact mem_biUnion.mpr ⟨l,mem_univ _,mem_filter.mpr ⟨hm,hl⟩⟩
  have hb : (anyPairs P A H).card ≤ Fintype.card Label * Y.card := by
    calc
      _ ≤ ∑ l : Label, (X l).card := (card_le_card cover).trans card_biUnion_le
      _ ≤ ∑ _l : Label, Y.card := sum_le_sum (fun l _ => hx l)
      _ = _ := by simp
  calc
    _ ≤ (Fintype.card Label : ℝ) * Y.card := by exact_mod_cast hb
    _ ≤ (Fintype.card Label : ℝ) * (C * (M:ℝ)^ε * H.card * (A.card : ℝ)^4) := by gcongr
    _ = _ := by ring

end SparseNearPairs

namespace BlueCubicSparse

open Finset SparseResidual

noncomputable def residualTuples (P : Polynomial ℤ) (A : Finset ℕ) (B D : Finset ℤ) : Finset SparseResidual.PairOfQuads := by
  classical
  exact ((collisions P A).filter fun q => ¬hasDefect B q) \ SparseNearPairs.anyPairs P A D

noncomputable def remaining (P : Polynomial ℤ) (A : Finset ℕ) (B D : Finset ℤ) : ℕ :=
  (residualTuples P A B D).card

theorem reduce_to_remaining (P : Polynomial ℤ) (hP : P.natDegree = 3) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 2 ≤ M → ∀ A ⊆ Icc 1 M, ∀ B D : Finset ℤ,
      (∫ t in (0 : ℝ)..1, ‖kernel P A t‖ ^ 8) ≤
        C * (M : ℝ) ^ ε * ((D.card : ℝ) * (A.card : ℝ) ^ 4 + (B.card : ℝ) * (A.card : ℝ) ^ 5) +
          remaining P A B D := by
  classical
  obtain ⟨C₁, hp₁, h₁⟩ := SparseResidual.count_le_core P hP ε hε
  obtain ⟨C₂, hp₂, h₂⟩ := SparseNearPairs.all_labels P hP.ge ε hε
  refine ⟨max C₁ C₂, lt_of_lt_of_le hp₁ (le_max_left ..), ?_⟩
  intro M hM A hA B D
  let S := (collisions P A).filter fun q => ¬hasDefect B q
  let T := SparseNearPairs.anyPairs P A D
  have hcover : S ⊆ T ∪ (S \ T) := by
    intro x hx
    by_cases ht : x ∈ T
    · exact mem_union_left _ ht
    · exact mem_union_right _ (mem_sdiff.mpr ⟨hx, ht⟩)
  have hsplit : (core P A B : ℝ) ≤ ((SparseNearPairs.anyPairs P A D).card : ℝ) + remaining P A B D := by
    exact_mod_cast (card_le_card hcover).trans (card_union_le _ _)
  rw [eighth_eq_count]
  have hc := h₁ M (by omega) A hA B
  have hw := h₂ M hM A hA D
  calc
    _ ≤ C₁ * (B.card : ℝ) * (M : ℝ)^ε * (A.card : ℝ)^5 +
        (C₂ * (M : ℝ)^ε * (D.card : ℝ) * (A.card : ℝ)^4 + remaining P A B D) := by linarith
    _ ≤ max C₁ C₂ * (B.card : ℝ) * (M : ℝ)^ε * (A.card : ℝ)^5 +
        (max C₁ C₂ * (M : ℝ)^ε * (D.card : ℝ) * (A.card : ℝ)^4 + remaining P A B D) := by
      gcongr <;> first | exact le_max_left .. | exact le_max_right ..
    _ = _ := by ring

end BlueCubicSparse

namespace BlueCubicSparse

noncomputable def offsets (M : ℕ) : Finset ℤ :=
  let h := ⌊(M : ℝ) ^ (7/8 : ℝ)⌋₊
  Finset.Icc (-(h : ℤ)) h

private lemma offsets_card (M : ℕ) (hM : 2 ≤ M) :
    ((offsets M).card : ℝ) ≤ 3 * (M : ℝ) ^ (7/8 : ℝ) := by
  let h := ⌊(M : ℝ) ^ (7/8 : ℝ)⌋₊
  have hc : (offsets M).card = 2*h+1 := by
    change (Finset.Icc (-(h : ℤ)) h).card = _
    rw [Int.card_Icc]
    omega
  have hfloor : (h : ℝ) ≤ (M : ℝ) ^ (7/8 : ℝ) := Nat.floor_le (by positivity)
  have hscale : 1 ≤ (M : ℝ) ^ (7/8 : ℝ) :=
    Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ M)) (by norm_num)
  rw [hc]
  push_cast
  linarith

theorem reduce_at_target_scale (P : Polynomial ℤ) (hP : P.natDegree = 3) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 2 ≤ M → ∀ A ⊆ Finset.Icc 1 M,
      (∫ t in (0 : ℝ)..1, ‖kernel P A t‖ ^ 8) ≤
        C * (M : ℝ)^ε * ((M : ℝ)^(7/8 : ℝ) * (A.card : ℝ)^4 + (A.card : ℝ)^5) +
          remaining P A {0} (offsets M) := by
  obtain ⟨C,hC,h⟩ := reduce_to_remaining P hP ε hε
  refine ⟨3*C,by positivity, fun M hM A hA => ?_⟩
  have hh := h M hM A hA {0} (offsets M)
  simp only [Finset.card_singleton, Nat.cast_one, one_mul] at hh
  refine hh.trans (add_le_add ?_ le_rfl)
  calc
    _ ≤ C * (M : ℝ)^ε * ((3 * (M : ℝ)^(7/8 : ℝ)) * (A.card : ℝ)^4 + 3 * (A.card : ℝ)^5) := by
      gcongr
      · exact offsets_card M hM
      · linarith [show (0 : ℝ) ≤ (A.card : ℝ)^5 by positivity]
    _ = _ := by ring

end BlueCubicSparse

namespace SparseDistinct

open Finset SparseResidual GoldbachCubicFiveRelations GoldbachCubicFullAffine

def support (q : PairOfQuads) : Finset ℕ := univ.image (join q)

noncomputable abbrev residual := BlueCubicSparse.residualTuples

theorem remaining_eq_card (P : Polynomial ℤ) (A : Finset ℕ) (B D : Finset ℤ) :
    BlueCubicSparse.remaining P A B D = (residual P A B D).card := rfl

theorem support_subset_iff (q : PairOfQuads) (A : Finset ℕ) :
    support q ⊆ A ↔ (∀ i, q.1 i ∈ A) ∧ (∀ i, q.2 i ∈ A) := by
  constructor
  · intro hs
    have hjoin (i : Fin 8) : join q i ∈ A := hs (mem_image_of_mem _ (mem_univ i))
    exact ⟨fun i => by simpa only [join, Fin.append_left] using hjoin (Fin.castAdd 4 i),
      fun i => by simpa only [join, Fin.append_right] using hjoin (Fin.natAdd 4 i)⟩
  · intro hs x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact join_mem hs.1 hs.2 i

theorem mem_residual_iff (P : Polynomial ℤ) (A : Finset ℕ) (B D : Finset ℤ) (q : PairOfQuads) :
    q ∈ residual P A B D ↔ support q ⊆ A ∧
      (∑ i, P.eval ((q.1 i : ℕ) : ℤ)) = (∑ i, P.eval ((q.2 i : ℕ) : ℤ)) ∧
      ¬hasDefect B q ∧ ¬∃ l : SparseNearPairs.Label, SparseNearPairs.gap (SparseNearPairs.permute l q) ∈ D := by
  classical
  simp only [residual, BlueCubicSparse.residualTuples, SparseNearPairs.anyPairs, SparseNearPairs.raw, SparseWindow.collisions,
    mem_sdiff, mem_filter, mem_product, Fintype.mem_piFinset, support_subset_iff]
  tauto

theorem residual_restrict (P : Polynomial ℤ) {A U : Finset ℕ} (h : A ⊆ U) (B D : Finset ℤ) :
    residual P A B D = (residual P U B D).filter (fun q => support q ⊆ A) := by
  ext q
  simp only [mem_filter, mem_residual_iff]
  constructor
  · intro hq
    exact ⟨⟨hq.1.trans h, hq.2⟩,hq.1⟩
  · intro hq
    exact ⟨hq.2,hq.1.2⟩

theorem repeated_gives_defect (q : PairOfQuads) {i j : Fin 8} (hij : i ≠ j)
    (h : join q i = join q j) (B : Finset ℤ) (hzero : 0 ∈ B) : hasDefect B q := by
  classical
  let a (k : Fin 8) : ℤ := (if k = i then 1 else 0) - (if k = j then 1 else 0)
  have hrel : hasHeightOneRelation (join q) := by
    refine ⟨a, ?_, ⟨i, ?_⟩, ?_⟩
    · intro k
      simp only [a]
      split_ifs <;> norm_num
    · simp [a, hij]
    · have heq : fullAffine a (join q) = ((join q i : ℕ) : ℤ) - ((join q j : ℕ) : ℤ) := by
        simp [fullAffine, a, sub_mul, ite_mul, sum_sub_distrib]
      rw [heq,h,sub_self]
  obtain ⟨code, hn, he⟩ := (hasHeightOneRelation_iff_finite _).mp hrel
  exact ⟨code,hn,he ▸ hzero⟩

theorem injective_of_mem {P : Polynomial ℤ} {A : Finset ℕ} {B D : Finset ℤ} {q : PairOfQuads}
    (hzero : 0 ∈ B) (hq : q ∈ residual P A B D) : Function.Injective (join q) := by
  have hdef := ((mem_residual_iff P A B D q).mp hq).2.2.1
  intro i j h
  by_contra hij
  exact hdef (repeated_gives_defect q hij h B hzero)

theorem support_card_of_mem {P : Polynomial ℤ} {A : Finset ℕ} {B D : Finset ℤ} {q : PairOfQuads}
    (hzero : 0 ∈ B) (hq : q ∈ residual P A B D) : (support q).card = 8 := by
  rw [support, card_image_of_injective _ (injective_of_mem hzero hq)]
  simp

theorem support_subset_of_mem {P : Polynomial ℤ} {A : Finset ℕ} {B D : Finset ℤ} {q : PairOfQuads}
    (hq : q ∈ residual P A B D) : support q ⊆ A :=
  ((mem_residual_iff P A B D q).mp hq).1

end SparseDistinct

namespace SparseAverage

open Finset

theorem fixed_support_sum {α β : Type*} [DecidableEq β]
    (U : Finset β) (E : Finset α) (supp : α → Finset β) (k n : ℕ)
    (hkn : k ≤ n) (hU : ∀ e ∈ E, supp e ⊆ U) (hk : ∀ e ∈ E, (supp e).card = k) :
    (∑ A ∈ U.powersetCard n, (E.filter (fun e => supp e ⊆ A)).card) =
      E.card * (U.card - k).choose (n - k) := by
  classical
  calc
    _ = ∑ e ∈ E, ((U.powersetCard n).filter (fun A => supp e ⊆ A)).card :=
      sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (fun (A : Finset β) (e : α) => supp e ⊆ A)
    _ = ∑ _e ∈ E, (U.card - k).choose (n - k) := by
      refine sum_congr rfl (fun e he => ?_)
      rw [card_filter_powersetCard_subset (supp e) U n (hU e he) (by simpa [hk e he] using hkn),
        hk e he]
    _ = _ := by simp

end SparseAverage

namespace SparseSampleBound

private theorem falling_weight (M Z k : ℕ) (hZM : Z ≤ M) :
    Z.descFactorial k * M^k ≤ M.descFactorial k * Z^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hfactor : (Z-k)*M ≤ (M-k)*Z := by
      rw [Nat.sub_mul, Nat.sub_mul, Nat.mul_comm Z M]
      have hl := Nat.mul_le_mul_left k hZM
      omega
    rw [Nat.descFactorial_succ, Nat.descFactorial_succ, pow_succ, pow_succ]
    calc
      _ = ((Z-k)*M) * (Z.descFactorial k * M^k) := by ring
      _ ≤ ((M-k)*Z) * (M.descFactorial k * Z^k) := Nat.mul_le_mul hfactor ih
      _ = _ := by ring

theorem sample_choose_bound (M Z k : ℕ) (hk : k ≤ Z) (hZM : Z ≤ M) :
    (M-k).choose (Z-k) * M^k ≤ M.choose Z * Z^k := by
  have hchain : M.descFactorial k * (M-k).choose (Z-k) = M.choose Z * Z.descFactorial k := by
    rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose]
    calc
      _ = k.factorial * (M.choose k * (M-k).choose (Z-k)) := by ring
      _ = k.factorial * (M.choose Z * Z.choose k) := by rw [Nat.choose_mul hk]
      _ = _ := by ring
  have hp : 0 < M.descFactorial k := Nat.descFactorial_pos.mpr (hk.trans hZM)
  refine Nat.le_of_mul_le_mul_left ?_ hp
  calc
    _ = (M.descFactorial k * (M-k).choose (Z-k)) * M^k := by ring
    _ = M.choose Z * (Z.descFactorial k * M^k) := by rw [hchain]; ring
    _ ≤ M.choose Z * (M.descFactorial k * Z^k) := Nat.mul_le_mul_left _ (falling_weight M Z k hZM)
    _ = _ := by ring

theorem eight_sample_bound (M Z : ℕ) (h8 : 8 ≤ Z) (hZM : Z ≤ M) :
    (((M-8).choose (Z-8) : ℕ) : ℝ) * (M:ℝ)^8 ≤ (M.choose Z : ℝ) * (Z:ℝ)^8 := by
  exact_mod_cast sample_choose_bound M Z 8 h8 hZM

end SparseSampleBound

namespace BlueCubicSparse

open Finset SparseDistinct

/-- Sum over all supports of the same size inside any finite ambient set. -/
theorem sum_remaining_exact (P : Polynomial ℤ) (U : Finset ℕ) (B D : Finset ℤ)
    (hzero : 0 ∈ B) (Z : ℕ) (hZ : 8 ≤ Z) :
    ∑ A ∈ U.powersetCard Z, remaining P A B D =
      remaining P U B D * (U.card - 8).choose (Z - 8) := by
  classical
  calc
    _ = ∑ A ∈ U.powersetCard Z, ((residual P U B D).filter (fun q => support q ⊆ A)).card := by
      refine sum_congr rfl fun A hA => ?_
      rw [remaining_eq_card, residual_restrict P (mem_powersetCard.mp hA).1 B D]
    _ = _ := SparseAverage.fixed_support_sum U (residual P U B D) support 8 Z hZ
      (fun _ h => support_subset_of_mem h) (fun _ h => support_card_of_mem hzero h)

lemma remaining_small (P : Polynomial ℤ) (A : Finset ℕ) (B D : Finset ℤ)
    (hzero : 0 ∈ B) (hA : A.card < 8) : remaining P A B D = 0 := by
  rw [remaining_eq_card, card_eq_zero]
  refine eq_empty_iff_forall_notMem.mpr fun q hq => ?_
  have h := card_le_card (support_subset_of_mem hq)
  rw [support_card_of_mem hzero hq] at h
  omega

/-- Sampling a fixed-size support in the full interval gains eight density factors
on the residual. Multiplication by the cube of the interval length clears denominators. -/
theorem residual_sample_bound (P : Polynomial ℤ) (hp : P.natDegree = 3)
    (η : ℝ) (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 2 ≤ M → ∀ Z ≤ M, ∀ B D : Finset ℤ, 0 ∈ B →
      (∑ A ∈ (Icc 1 M).powersetCard Z, (remaining P A B D : ℝ)) * (M : ℝ)^3 ≤
        (M.choose Z : ℝ) * (C * (M : ℝ)^η * (Z : ℝ)^8) := by
  classical
  obtain ⟨C,hC,hfull⟩ := Taskdda5bdAux.main P hp.ge (η+1) (by linarith)
  refine ⟨C,hC,?_⟩
  intro M hM Z hZM B D hzero
  let U := Icc 1 M
  have hu : U.card = M := by simp [U, Nat.card_Icc]
  by_cases h8 : 8 ≤ Z
  · have hsum := sum_remaining_exact P U B D hzero Z h8
    rw [hu] at hsum
    have hsumR : (∑ A ∈ U.powersetCard Z, (remaining P A B D : ℝ)) =
        (remaining P U B D : ℝ) * ((M-8).choose (Z-8) : ℝ) := by exact_mod_cast hsum
    have hb : remaining P U B D ≤ Task0340Aux.cnt P U 4 := by
      exact card_le_card (sdiff_subset.trans (filter_subset _ _))
    have hF : (remaining P U B D : ℝ) ≤ C * (M : ℝ)^η * (M : ℝ)^5 := by
      calc
        _ ≤ (Task0340Aux.cnt P U 4 : ℝ) := by exact_mod_cast hb
        _ ≤ C * (M : ℝ)^(η+1) * (U.card : ℝ)^4 := hfull M hM U (by rfl)
        _ = _ := by rw [hu, Real.rpow_add_one (by positivity : (M : ℝ) ≠ 0)]; ring
    change (∑ A ∈ U.powersetCard Z, (remaining P A B D : ℝ)) * (M : ℝ)^3 ≤ _
    rw [hsumR]
    calc
      _ ≤ C * (M : ℝ)^η * (M : ℝ)^5 * ((M-8).choose (Z-8) : ℝ) * (M : ℝ)^3 := by gcongr
      _ = (C * (M : ℝ)^η) * (((M-8).choose (Z-8) : ℝ) * (M : ℝ)^8) := by ring
      _ ≤ (C * (M : ℝ)^η) * ((M.choose Z : ℝ) * (Z : ℝ)^8) := by
        exact mul_le_mul_of_nonneg_left (SparseSampleBound.eight_sample_bound M Z h8 hZM) (by positivity)
      _ = _ := by ring
  · have hsmall : ∀ A ∈ U.powersetCard Z, remaining P A B D = 0 := by
      intro A hA
      apply remaining_small P A B D hzero
      rw [(mem_powersetCard.mp hA).2]
      omega
    have hz : (∑ A ∈ U.powersetCard Z, (remaining P A B D : ℝ)) = 0 :=
      sum_eq_zero fun A hA => by rw [hsmall A hA, Nat.cast_zero]
    change (∑ A ∈ U.powersetCard Z, (remaining P A B D : ℝ)) * (M : ℝ)^3 ≤ _
    rw [hz, zero_mul]
    positivity

theorem eighth_sample_bound (P : Polynomial ℤ) (hp : P.natDegree = 3)
    (η : ℝ) (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 2 ≤ M → ∀ Z ≤ M,
      (∑ A ∈ (Icc 1 M).powersetCard Z,
          ∫ t in (0 : ℝ)..1, ‖kernel P A t‖ ^ 8) ≤
        (M.choose Z : ℝ) * (C * (M : ℝ)^η * (Z : ℝ)^5) := by
  classical
  obtain ⟨C₁,hp₁,h₁⟩ := reduce_to_remaining P hp η hη
  obtain ⟨C₂,hp₂,h₂⟩ := residual_sample_bound P hp η hη
  refine ⟨C₁+C₂,by positivity,?_⟩
  intro M hM Z hZM
  let L := (Icc 1 M).powersetCard Z
  have hc : L.card = M.choose Z := by simp [L, Nat.card_Icc]
  have point (A : Finset ℕ) (hA : A ∈ L) :
      (∫ t in (0 : ℝ)..1, ‖kernel P A t‖ ^ 8) ≤
        C₁ * (M : ℝ)^η * (Z : ℝ)^5 + remaining P A {0} ∅ := by
    obtain ⟨hsub, hcard⟩ := mem_powersetCard.mp hA
    simpa only [card_empty, card_singleton, Nat.cast_zero, Nat.cast_one, zero_mul, zero_add,
      one_mul, hcard] using h₁ M hM A hsub {0} ∅
  have hres := h₂ M hM Z hZM {0} ∅ (mem_singleton_self _)
  have hmass : (∑ A ∈ L, (remaining P A {0} ∅ : ℝ)) ≤
      (M.choose Z : ℝ) * (C₂ * (M : ℝ)^η * (Z : ℝ)^5) := by
    have hmpos : (0 : ℝ) < M := by exact_mod_cast (by omega : 0 < M)
    apply le_of_mul_le_mul_right (a := (M : ℝ)^3) _ (by positivity)
    refine hres.trans ?_
    have hpow : (Z : ℝ)^3 ≤ (M : ℝ)^3 := by gcongr
    calc
      _ = ((M.choose Z : ℝ) * (C₂ * (M : ℝ)^η * (Z : ℝ)^5)) * (Z : ℝ)^3 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hpow (by positivity)
  calc
    _ ≤ ∑ A ∈ L, (C₁ * (M : ℝ)^η * (Z : ℝ)^5 + remaining P A {0} ∅) := sum_le_sum point
    _ = (M.choose Z : ℝ) * (C₁ * (M : ℝ)^η * (Z : ℝ)^5) +
        ∑ A ∈ L, (remaining P A {0} ∅ : ℝ) := by
      rw [sum_add_distrib, sum_const, nsmul_eq_mul, hc]
    _ ≤ _ := by
      calc
        _ ≤ (M.choose Z : ℝ) * (C₁ * (M : ℝ)^η * (Z : ℝ)^5) +
            (M.choose Z : ℝ) * (C₂ * (M : ℝ)^η * (Z : ℝ)^5) := add_le_add le_rfl hmass
        _ = _ := by ring

end BlueCubicSparse

namespace SparsePeel
open Finset

theorem vertex_peel {V E : Type*} [DecidableEq V] (A : Finset V)
    (R : Finset V → Finset E) (support : E → Finset V)
    (restrict : ∀ S ⊆ A, R S = (R A).filter (fun e => support e ⊆ S))
    (nonempty_support : ∀ e ∈ R A, (support e).Nonempty)
    (c u : ℝ) (hc : 0 ≤ c) (hu : 0 ≤ u)
    (local_bound : ∀ S ⊆ A, S.Nonempty → ∃ v ∈ S,
      (((R S).filter (fun e => v ∈ support e)).card : ℝ) ≤
        c * (u*(S.card : ℝ)^3 + (S.card : ℝ)^4)) :
    ((R A).card : ℝ) ≤ c * (u*(A.card : ℝ)^4 + (A.card : ℝ)^5) := by
  classical
  let K := c * (u*(A.card : ℝ)^3 + (A.card : ℝ)^4)
  have all_sets (S : Finset V) : S ⊆ A → ((R S).card : ℝ) ≤ (S.card : ℝ) * K := by
    induction S using Finset.strongInductionOn with
    | _ S ih =>
      intro hS
      by_cases hn : S.Nonempty
      · obtain ⟨v,hv,hvdeg⟩ := local_bound S hS hn
        let T := S.erase v
        have hTS : T ⊆ S := erase_subset _ _
        have hTA : T ⊆ A := hTS.trans hS
        have hrec := ih T (erase_ssubset hv) hTA
        have hkeep : (R S).filter (fun e => v ∉ support e) = R T := by
          ext e
          rw [restrict T hTA, restrict S hS]
          simp only [mem_filter, T, subset_erase, and_assoc]
        have hsplit : (((R S).filter (fun e => v ∈ support e)).card : ℝ) +
            ((R T).card : ℝ) = ((R S).card : ℝ) := by
          exact_mod_cast (hkeep ▸ card_filter_add_card_filter_not (s := R S) (fun e => v ∈ support e))
        have hsize : (T.card : ℝ) + 1 = (S.card : ℝ) := by exact_mod_cast card_erase_add_one hv
        have hle : (S.card : ℝ) ≤ A.card := by exact_mod_cast card_le_card hS
        have hvertex : (((R S).filter (fun e => v ∈ support e)).card : ℝ) ≤ K := by
          apply hvdeg.trans
          dsimp [K]
          gcongr
        calc
          _ = _ := hsplit.symm
          _ ≤ K + (T.card : ℝ)*K := add_le_add hvertex hrec
          _ = (S.card : ℝ)*K := by rw [← hsize]; ring
      · have he : S = ∅ := not_nonempty_iff_eq_empty.mp hn
        subst S
        have hzero : R ∅ = ∅ := by
          rw [restrict ∅ (empty_subset _)]
          apply eq_empty_iff_forall_notMem.mpr
          intro e he
          obtain ⟨hm,hs⟩ := mem_filter.mp he
          obtain ⟨v,hv⟩ := nonempty_support e hm
          exact notMem_empty v (hs hv)
        simp [hzero]
  calc
    _ ≤ (A.card : ℝ) * K := all_sets A (Subset.rfl)
    _ = _ := by dsimp [K]; ring

end SparsePeel

namespace BlueCubicSparse

open Finset SparseDistinct

/-- Number of remaining collisions incident to a specified index. -/
noncomputable def incident (P : Polynomial ℤ) (M : ℕ) (S : Finset ℕ) (v : ℕ) : ℕ :=
  ((residual P S {0} (offsets M)).filter (fun q => v ∈ support q)).card

lemma incident_sum (P : Polynomial ℤ) (M : ℕ) (S : Finset ℕ) :
    ∑ v ∈ S, incident P M S v = 8 * remaining P S {0} (offsets M) := by
  classical
  let E := residual P S {0} (offsets M)
  calc
    _ = ∑ q ∈ E, (S.filter (fun v => v ∈ support q)).card :=
      sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (fun v q => v ∈ support q)
    _ = ∑ _q ∈ E, 8 := by
      refine sum_congr rfl fun q hq => ?_
      have hs := support_subset_of_mem hq
      have he : S.filter (fun v => v ∈ support q) = support q := by
        ext v
        exact mem_filter.trans ⟨And.right,fun hv => ⟨hs hv,hv⟩⟩
      rw [he]
      exact support_card_of_mem (mem_singleton_self _) hq
    _ = _ := by simp [remaining_eq_card,E,Nat.mul_comm]

theorem bound_of_light_vertex (P : Polynomial ℤ) (hp : P.natDegree = 3)
    (ε : ℝ) (hε : 0 < ε) (L : ℝ) (hL : 0 ≤ L)
    (light : ∀ M : ℕ, 2 ≤ M → ∀ S ⊆ Icc 1 M, S.Nonempty → ∃ v ∈ S,
      (incident P M S v : ℝ) ≤ L * (M : ℝ)^ε * ((M : ℝ)^(7/8 : ℝ) * (S.card : ℝ)^3 + (S.card : ℝ)^4)) :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 2 ≤ M → ∀ A ⊆ Icc 1 M,
      (∫ t in (0 : ℝ)..1, ‖kernel P A t‖^8) ≤ C * (M : ℝ)^ε *
        ((M : ℝ)^(7/8 : ℝ) * (A.card : ℝ)^4 + (A.card : ℝ)^5) := by
  obtain ⟨C,hC,h⟩ := reduce_at_target_scale P hp ε hε
  refine ⟨C+L,by positivity,?_⟩
  intro M hM A hA
  have hrem := SparsePeel.vertex_peel A (fun S => residual P S {0} (offsets M)) support
    (fun S hS => residual_restrict P hS {0} (offsets M))
    (fun q _ => ⟨_, mem_image_of_mem _ (mem_univ (0 : Fin 8))⟩)
    (L * (M : ℝ)^ε) ((M : ℝ)^(7/8 : ℝ)) (by positivity) (by positivity)
    (fun S hS hn => light M hM S (hS.trans hA) hn)
  refine (h M hM A hA).trans ?_
  rw [remaining_eq_card]
  refine (add_le_add le_rfl hrem).trans_eq ?_
  ring

theorem light_vertex_of_bound (P : Polynomial ℤ) (ε C : ℝ)
    (h : ∀ M : ℕ, 2 ≤ M → ∀ A ⊆ Icc 1 M,
      (∫ t in (0 : ℝ)..1, ‖kernel P A t‖^8) ≤ C * (M : ℝ)^ε *
        ((M : ℝ)^(7/8 : ℝ) * (A.card : ℝ)^4 + (A.card : ℝ)^5)) :
    ∀ M : ℕ, 2 ≤ M → ∀ S ⊆ Icc 1 M, S.Nonempty → ∃ v ∈ S,
      (incident P M S v : ℝ) ≤ (8*C) * (M : ℝ)^ε *
        ((M : ℝ)^(7/8 : ℝ) * (S.card : ℝ)^3 + (S.card : ℝ)^4) := by
  classical
  intro M hM S hS hn
  let T := (8*C) * (M : ℝ)^ε * ((M : ℝ)^(7/8 : ℝ) * (S.card : ℝ)^3 + (S.card : ℝ)^4)
  have htotal := h M hM S hS
  rw [eighth_eq_count] at htotal
  have hsub : remaining P S {0} (offsets M) ≤ Task0340Aux.cnt P S 4 :=
    card_le_card (sdiff_subset.trans (filter_subset _ _))
  have hr : (remaining P S {0} (offsets M) : ℝ) ≤ (Task0340Aux.cnt P S 4 : ℝ) := by exact_mod_cast hsub
  have heq : ∑ v ∈ S, (incident P M S v : ℝ) = 8 * (remaining P S {0} (offsets M) : ℝ) := by
    exact_mod_cast incident_sum P M S
  have hcap : ∑ v ∈ S, (incident P M S v : ℝ) ≤ (S.card : ℝ) * T := by
    rw [heq]
    calc
      _ ≤ 8 * (C * (M : ℝ)^ε * ((M : ℝ)^(7/8 : ℝ) * (S.card : ℝ)^4 + (S.card : ℝ)^5)) :=
        mul_le_mul_of_nonneg_left (hr.trans htotal) (by norm_num)
      _ = _ := by dsimp [T]; ring
  by_contra! hall
  have hstrict : ∑ _v ∈ S, T < ∑ v ∈ S, (incident P M S v : ℝ) :=
    sum_lt_sum_of_nonempty hn hall
  rw [sum_const, nsmul_eq_mul] at hstrict
  exact (not_lt_of_ge hcap) hstrict

end BlueCubicSparse

/- Rational frequency grids. The character expansion below follows the proof of
Task0340Aux.moment by guino-yang. Summing over denominators uses the uniform divisor
estimate and the full eighth moment from Taskdda5bdAux. -/

namespace SparseFrequencyGrid

open Finset Task0340Aux

theorem orthogonal (k : ℤ) (q : ℕ) (hq : 0 < q) (β : ℝ) :
    (∑ a ∈ range q, e k (β + (a : ℝ) / q)) =
      if (q : ℤ) ∣ k then (q : ℂ) * e k β else 0 := by
  let z : ℂ := (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) / (q : ℂ)
  have hq' : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  have step (a : ℕ) : e k (β + (a : ℝ) / q) = e k β * (Complex.exp z) ^ a := by
    unfold e
    rw [← Complex.exp_nat_mul, ← Complex.exp_add]
    congr 1
    push_cast
    dsimp [z]
    ring
  simp_rw [step]
  rw [← Finset.mul_sum]
  have hz : Complex.exp z = 1 ↔ (q : ℤ) ∣ k := by
    rw [Complex.exp_eq_one_iff]
    constructor
    · rintro ⟨n, hn⟩
      refine ⟨n, ?_⟩
      have hx : (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) =
          ((q:ℂ) * n) * (2 * (Real.pi : ℂ) * Complex.I) := by
        dsimp [z] at hn
        rw [div_eq_iff hq'] at hn
        rw [hn]
        ring
      have := mul_right_cancel₀ Complex.two_pi_I_ne_zero hx
      exact_mod_cast this
    · rintro ⟨n, hn⟩
      refine ⟨n, ?_⟩
      dsimp [z]
      rw [hn]
      push_cast
      field_simp
  by_cases hd : (q : ℤ) ∣ k
  · rw [ite_eq_left hd, hz.mpr hd]
    simp [mul_comm]
  · rw [ite_eq_right hd]
    have hp : (Complex.exp z) ^ q = 1 := by
      rw [← Complex.exp_nat_mul]
      convert Complex.exp_int_mul_two_pi_mul_I k using 2
      dsimp [z]
      field_simp
    have hs := geom_sum_mul (Complex.exp z) q
    rw [hp, sub_self] at hs
    rw [(mul_eq_zero.mp hs).resolve_right (sub_ne_zero.mpr (mt hz.mp hd)), mul_zero]

theorem norm_e (k : ℤ) (t : ℝ) : ‖e k t‖ = 1 := by
  have h : (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) * (t : ℂ) =
      (((k : ℝ) * (2 * Real.pi) * t : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [e, h, Complex.norm_exp_ofReal_mul_I]

def modCollisions (P : Polynomial ℤ) (A : Finset ℕ) (q : ℕ) :
    Finset ((Fin 4 → ℕ) × (Fin 4 → ℕ)) :=
  let U := Fintype.piFinset fun _ : Fin 4 => A
  (U ×ˢ U).filter fun p => (q : ℤ) ∣
    (∑ i, P.eval ((p.1 i : ℕ) : ℤ)) - ∑ i, P.eval ((p.2 i : ℕ) : ℤ)

theorem eighth_le (P : Polynomial ℤ) (A : Finset ℕ) (q : ℕ) (hq : 0 < q) (β : ℝ) :
    (∑ a ∈ range q, ‖BlueCubicSparse.kernel P A (β + (a : ℝ) / q)‖ ^ 8) ≤
      (q : ℝ) * ((modCollisions P A q).card : ℝ) := by
  classical
  let f : ℕ → ℤ := fun n => P.eval (n : ℤ)
  let U := Fintype.piFinset fun _ : Fin 4 => A
  let K (p : (Fin 4 → ℕ) × (Fin 4 → ℕ)) := (∑ i, f (p.1 i)) - ∑ i, f (p.2 i)
  have hker (t : ℝ) : BlueCubicSparse.kernel P A t = ∑ n ∈ A, e (f n) t := by
    unfold BlueCubicSparse.kernel e
    apply Finset.sum_congr rfl
    intro n hn
    dsimp [f]
    congr 1
    ring
  have h4 (t : ℝ) : (∑ n ∈ A, e (f n) t) ^ 4 = ∑ u ∈ U, e (∑ i, f (u i)) t := by
    have h := Finset.prod_univ_sum (fun _ : Fin 4 => A) (fun _ n => e (f n) t)
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h
    rw [h]
    exact Finset.sum_congr rfl fun u _ => e_sum (fun i => f (u i)) t
  have hpt (t : ℝ) : ((‖BlueCubicSparse.kernel P A t‖ ^ 8 : ℝ) : ℂ) =
      ∑ p ∈ U ×ˢ U, e (K p) t := by
    rw [hker]
    have e8 : ‖∑ n ∈ A, e (f n) t‖ ^ 8 = ‖(∑ n ∈ A, e (f n) t) ^ 4‖ ^ 2 := by
      rw [norm_pow, ← pow_mul]
    rw [e8, h4]
    push_cast
    rw [← Complex.mul_conj', map_sum, Finset.sum_mul_sum, Finset.sum_product]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    rw [e_conj, ← e_add]
    simp only [K, sub_eq_add_neg]
  have hid :
      (((∑ a ∈ range q, ‖BlueCubicSparse.kernel P A (β + (a : ℝ) / q)‖ ^ 8) : ℝ) : ℂ) =
      ∑ p ∈ modCollisions P A q, (q : ℂ) * e (K p) β := by
    rw [Complex.ofReal_sum]
    simp_rw [hpt]
    rw [Finset.sum_comm]
    simp_rw [orthogonal _ q hq β]
    exact (Finset.sum_filter _ _).symm
  have hn : 0 ≤ ∑ a ∈ range q, ‖BlueCubicSparse.kernel P A (β + (a : ℝ) / q)‖ ^ 8 := by
    positivity
  have h := congrArg norm hid
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hn] at h
  rw [h]
  refine (norm_sum_le _ _).trans ?_
  simp [norm_e, mul_comm]

end SparseFrequencyGrid

namespace SparseFareyCount
open Finset

theorem weighted_divisor_sum {α : Type*} (Ω : Finset α) (D : α → ℤ)
    (s : Finset ℕ) (Q B T : ℕ) (hs : ∀ q ∈ s, q ≤ Q)
    (hB : ∀ e ∈ Ω, (D e).natAbs ≤ B)
    (hT : ∀ n : ℕ, n ≤ B → n ≠ 0 → n.divisors.card ≤ T) :
    ∑ q ∈ s, q*(Ω.filter (fun e => (q:ℤ) ∣ D e)).card ≤
      (Ω.filter (fun e => D e = 0)).card * (∑ q ∈ s, q) + Ω.card*(Q*T) := by
  classical
  have point (e : α) (he : e ∈ Ω) :
      (∑ q ∈ s, if (q:ℤ) ∣ D e then q else 0) ≤
        (if D e = 0 then ∑ q ∈ s, q else 0) + Q*T := by
    by_cases hd : D e = 0
    · simp only [hd, dvd_zero, ite_true]
      exact Nat.le_add_right _ _
    · rw [ite_eq_right hd, zero_add, ← Finset.sum_filter]
      let S : Finset ℕ := s.filter fun (q : ℕ) => (q:ℤ) ∣ D e
      have hdiv : S ⊆ (D e).natAbs.divisors := by
        intro q hq
        exact Nat.mem_divisors.mpr ⟨Int.natCast_dvd.mp (mem_filter.mp hq).2, Int.natAbs_ne_zero.mpr hd⟩
      have count : S.card ≤ T := (card_le_card hdiv).trans (hT _ (hB e he) (Int.natAbs_ne_zero.mpr hd))
      calc
        _ ≤ ∑ _q ∈ S, Q := sum_le_sum fun q hq => hs q (mem_filter.mp hq).1
        _ = S.card*Q := by simp
        _ ≤ Q*T := (Nat.mul_comm S.card Q).le.trans (Nat.mul_le_mul_left Q count)
  calc
    _ = ∑ q ∈ s, ∑ e ∈ Ω, if (q:ℤ) ∣ D e then q else 0 := by
      refine sum_congr rfl (fun q _ => ?_)
      rw [← Finset.sum_filter]
      simp [Nat.mul_comm]
    _ = ∑ e ∈ Ω, ∑ q ∈ s, if (q:ℤ) ∣ D e then q else 0 := sum_comm
    _ ≤ ∑ e ∈ Ω, ((if D e = 0 then ∑ q ∈ s, q else 0) + Q*T) := sum_le_sum point
    _ = _ := by rw [sum_add_distrib, ← Finset.sum_filter]; simp

theorem weighted_initial_segment {α : Type*} (Ω : Finset α) (D : α → ℤ) (Q B T : ℕ)
    (hB : ∀ e ∈ Ω, (D e).natAbs ≤ B)
    (hT : ∀ n : ℕ, n ≤ B → n ≠ 0 → n.divisors.card ≤ T) :
    ∑ q ∈ Icc 1 Q, q*(Ω.filter (fun e => (q:ℤ) ∣ D e)).card ≤
      (Ω.filter (fun e => D e = 0)).card * Q^2 + Ω.card*(Q*T) := by
  have hq (q) (h : q ∈ Icc 1 Q) : q ≤ Q := (mem_Icc.mp h).2
  have hsum : ∑ q ∈ Icc 1 Q, q ≤ Q^2 := by
    calc
      _ ≤ ∑ _q ∈ Icc 1 Q, Q := sum_le_sum hq
      _ = Q^2 := by simp [Nat.card_Icc, pow_two]
  exact (weighted_divisor_sum Ω D _ Q B T hq hB hT).trans
    (Nat.add_le_add_right (Nat.mul_le_mul_left _ hsum) _)

end SparseFareyCount

namespace SparseFarey

open Finset Taskdda5bdAux

def tuples (A : Finset ℕ) := Fintype.piFinset fun _ : Fin 4 => A

def defect (P : Polynomial ℤ) (p : (Fin 4 → ℕ) × (Fin 4 → ℕ)) : ℤ :=
  (∑ i, P.eval (p.1 i : ℤ)) - ∑ i, P.eval (p.2 i : ℤ)

theorem defect_height (P : Polynomial ℤ) (M : ℕ) (hM : 1 ≤ M)
    (A : Finset ℕ) (hA : A ⊆ Icc 1 M) (p) (hp : p ∈ tuples A ×ˢ tuples A) :
    (defect P p).natAbs ≤ 8 * (lsum P).natAbs * M ^ P.natDegree := by
  have component (u : Fin 4 → ℕ) (hu : u ∈ tuples A) :
      |∑ i, P.eval (u i : ℤ)| ≤ 4 * (lsum P * (M : ℤ)^P.natDegree) := by
    calc
      _ ≤ ∑ i : Fin 4, |P.eval (u i : ℤ)| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin 4, lsum P * (M : ℤ)^P.natDegree := by
        apply sum_le_sum
        intro i _
        have hi := mem_Icc.mp (hA (Fintype.mem_piFinset.mp hu i))
        exact abs_eval_le P M hM _ ⟨by exact_mod_cast hi.1,by exact_mod_cast hi.2⟩
      _ = _ := by simp
  have hl : 0 ≤ lsum P := sum_nonneg (fun _ _ => abs_nonneg _)
  have h1 := component _ (mem_product.mp hp).1
  have h2 := component _ (mem_product.mp hp).2
  have hh : |defect P p| ≤ 8 * (lsum P * (M : ℤ)^P.natDegree) := by
    unfold defect
    exact (abs_sub _ _).trans (by linarith)
  zify
  rw [abs_of_nonneg hl]
  linarith

theorem tuples_card (A : Finset ℕ) : (tuples A ×ˢ tuples A).card = A.card ^ 8 := by
  simp [tuples, ← pow_add]

noncomputable def grid (P : Polynomial ℤ) (A : Finset ℕ) (Q : ℕ) (β : ℝ) : ℝ :=
  ∑ q ∈ Icc 1 Q, ∑ a ∈ range q, ‖BlueCubicSparse.kernel P A (β + (a : ℝ) / q)‖ ^ 8

theorem grid_continuous (P : Polynomial ℤ) (A : Finset ℕ) (Q : ℕ) :
    Continuous (grid P A Q) := by
  unfold grid BlueCubicSparse.kernel
  fun_prop

theorem integrate_grid (P : Polynomial ℤ) (A : Finset ℕ) (Q : ℕ) (w T : ℝ) (hw : 0 ≤ w)
    (h : ∀ β, grid P A Q β ≤ T) :
    (∫ β in -w..w, grid P A Q β) ≤ 2 * w * T := by
  have hI := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) (show -w ≤ w by linarith)
    ((grid_continuous P A Q).intervalIntegrable (-w) w)
    (continuous_const.intervalIntegrable (-w) w) (fun β _ => h β)
  simpa [intervalIntegral.integral_const,smul_eq_mul, sub_neg_eq_add, two_mul] using hI

theorem target_arcs (P : Polynomial ℤ) (A : Finset ℕ) (M Q : ℕ) (hM : 2 ≤ M)
    (ε C : ℝ) (hC : 0 ≤ C) (hQ : (Q : ℝ) ≤ (M : ℝ)^(11/8 : ℝ))
    (hZ : (A.card : ℝ) ≤ (M : ℝ)^(5/8 : ℝ))
    (h : ∀ β, grid P A Q β ≤ C * (M : ℝ)^ε *
      ((Q : ℝ)^2 * M * (A.card : ℝ)^4 + Q * (A.card : ℝ)^8)) :
    (∫ β in -(1 / (M : ℝ)^3)..(1 / (M : ℝ)^3), grid P A Q β) ≤
      (4*C) * (M : ℝ)^ε * (M : ℝ)^(7/8 : ℝ) * (A.card : ℝ)^4 := by
  have hm : (1 : ℝ) ≤ M := by exact_mod_cast (show 1 ≤ M by omega)
  have hm0 : (0 : ℝ) < M := by linarith
  have hpow (x y : ℝ) (n : ℕ) (he : x*(n : ℝ) = y) :
      ((M : ℝ)^x)^n = (M : ℝ)^y := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hm0.le, he]
  have h1 : (Q : ℝ)^2 * M ≤ (M : ℝ)^(31/8 : ℝ) := by
    calc
      _ ≤ ((M : ℝ)^(11/8 : ℝ))^2 * (M : ℝ) := by gcongr
      _ = (M : ℝ)^(11/4 : ℝ) * (M : ℝ)^((1 : ℝ)) := by rw [hpow _ _ 2 (by norm_num : (11/8 : ℝ)*(2 : ℕ) = 11/4), Real.rpow_one]
      _ ≤ _ := by rw [← Real.rpow_add hm0]; apply Real.rpow_le_rpow_of_exponent_le hm; norm_num
  have h2 : (Q : ℝ) * (A.card : ℝ)^4 ≤ (M : ℝ)^(31/8 : ℝ) := by
    calc
      _ ≤ (M : ℝ)^(11/8 : ℝ) * ((M : ℝ)^(5/8 : ℝ))^4 := by gcongr
      _ = _ := by
        rw [hpow _ _ 4 (by norm_num : (5/8 : ℝ)*(4 : ℕ) = 5/2), ← Real.rpow_add hm0]
        norm_num
  have hB : (Q : ℝ)^2 * M * (A.card : ℝ)^4 + Q * (A.card : ℝ)^8 ≤
      2 * ((M : ℝ)^(31/8 : ℝ) * (A.card : ℝ)^4) := by
    have h3 := mul_le_mul_of_nonneg_right h1 (show 0 ≤ (A.card : ℝ)^4 by positivity)
    have h4 := mul_le_mul_of_nonneg_right h2 (show 0 ≤ (A.card : ℝ)^4 by positivity)
    linarith only [h3,h4]
  have he : (M : ℝ)^(31/8 : ℝ) = (M : ℝ)^3 * (M : ℝ)^(7/8 : ℝ) := by
    rw [← Real.rpow_natCast (M : ℝ) 3, ← Real.rpow_add hm0]
    norm_num
  refine (integrate_grid P A Q _ _ (by positivity) h).trans ?_
  calc
    _ ≤ 2 * (1/(M : ℝ)^3) * (C * (M : ℝ)^ε *
        (2 * ((M : ℝ)^(31/8 : ℝ) * (A.card : ℝ)^4))) := by gcongr
    _ = _ := by rw [he]; field_simp; ring

theorem grid_bound (P : Polynomial ℤ) (hp : P.natDegree = 3) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 2 ≤ M → ∀ A ⊆ Icc 1 M, ∀ Q : ℕ, ∀ β : ℝ,
      grid P A Q β ≤ C*(M:ℝ)^ε*((Q:ℝ)^2*M*(A.card:ℝ)^4 + Q*(A.card:ℝ)^8) := by
  classical
  obtain ⟨C,hC,hcount⟩ := Taskdda5bdAux.main P hp.ge (1+ε) (by linarith)
  obtain ⟨U,hU,hdiv⟩ := uniform (8*(lsum P).natAbs) P.natDegree ε hε
  have hU0 : 0 ≤ U := zero_le_one.trans hU
  refine ⟨max C U,hC.trans_le (le_max_left _ _),?_⟩
  intro M hM A hA Q β
  have hm : 1 ≤ M := by omega
  have hmpos : (0:ℝ) < M := by exact_mod_cast (by omega : 0 < M)
  let Ω := tuples A ×ˢ tuples A
  let B := 8*(lsum P).natAbs*M^P.natDegree
  let T := ⌊U*(M:ℝ)^ε⌋₊
  have hB (e) (he : e ∈ Ω) : (defect P e).natAbs ≤ B := defect_height P M hm A hA e he
  have hT (n : ℕ) (hn : n ≤ B) (_ : n ≠ 0) : n.divisors.card ≤ T := by
    apply Nat.le_floor
    have h := hdiv M hm (n:ℤ) (by simpa only [Int.natAbs_natCast] using hn)
    apply le_trans _ h
    exact_mod_cast show n.divisors.card ≤ (sdiv (n:ℤ)).card by
      rw [sdiv, Int.natAbs_natCast]
      exact (card_image_of_injective _ Nat.cast_injective).ge.trans (card_le_card subset_union_left)
  have hTreal : (T:ℝ) ≤ U*(M:ℝ)^ε := Nat.floor_le (by positivity)
  have hzero : ((Ω.filter (fun e => defect P e = 0)).card : ℝ) ≤
      C*(M:ℝ)*(M:ℝ)^ε*(A.card:ℝ)^4 := by
    have h := hcount M hM A hA
    rw [Real.rpow_add hmpos, Real.rpow_one] at h
    simpa only [Ω, tuples, defect, sub_eq_zero, mul_assoc] using h
  have hd := SparseFareyCount.weighted_initial_segment Ω (defect P) Q B T hB hT
  have hk : (∑ q ∈ Icc 1 Q, (q:ℝ)*((SparseFrequencyGrid.modCollisions P A q).card:ℝ)) ≤
      ((Ω.filter (fun e => defect P e = 0)).card:ℝ)*(Q:ℝ)^2 +
        ((Ω.card:ℝ)*((Q:ℝ)*T)) := by
    exact_mod_cast hd
  have hcard : Ω.card = A.card^8 := tuples_card A
  rw [hcard, Nat.cast_pow] at hk
  calc
    _ ≤ ∑ q ∈ Icc 1 Q, (q:ℝ)*((SparseFrequencyGrid.modCollisions P A q).card:ℝ) :=
      sum_le_sum (fun q hq => SparseFrequencyGrid.eighth_le P A q (mem_Icc.mp hq).1 β)
    _ ≤ _ := hk
    _ ≤ (C*(M:ℝ)*(M:ℝ)^ε*(A.card:ℝ)^4)*(Q:ℝ)^2 +
        (A.card:ℝ)^8*((Q:ℝ)*(U*(M:ℝ)^ε)) := by gcongr
    _ ≤ ((max C U)*(M:ℝ)*(M:ℝ)^ε*(A.card:ℝ)^4)*(Q:ℝ)^2 +
        (A.card:ℝ)^8*((Q:ℝ)*((max C U)*(M:ℝ)^ε)) := by
      gcongr
      · exact le_max_left _ _
      · exact le_max_right _ _
    _ = _ := by ring

/-- Eighth moment on every arc of radius M to the power minus three about a fraction
with denominator at most Q, summed with multiplicity over numerators and denominators. -/
theorem rational_arc_bound (P : Polynomial ℤ) (hp : P.natDegree = 3) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 2 ≤ M → ∀ A ⊆ Icc 1 M,
      (A.card : ℝ) ≤ (M : ℝ)^(5/8 : ℝ) → ∀ Q : ℕ, (Q : ℝ) ≤ (M : ℝ)^(11/8 : ℝ) →
      (∫ β in -(1 / (M : ℝ)^3)..(1 / (M : ℝ)^3), grid P A Q β) ≤
        C * (M : ℝ)^ε * (M : ℝ)^(7/8 : ℝ) * (A.card : ℝ)^4 := by
  obtain ⟨C,hC,h⟩ := grid_bound P hp ε hε
  exact ⟨4*C,by positivity,fun M hM A hA hZ Q hQ =>
    target_arcs P A M Q hM ε C hC.le hQ hZ (h M hM A hA Q)⟩

end SparseFarey

/- Sum of the squares of four-term representation counts, restricted to large counts.
The weighted Cauchy argument uses the sixth moment in Task03400ed3c3aedc6b6eaf1e6b
by guino-yang and the difference-pair bounds in Task3fe8f4b6a312c7250b2be3b3
by zsc907. Related exceptional-set testing for smooth sums appears in Section 3
of Bruedern and Wooley, The Hasse principle for pairs of diagonal cubic forms. -/

namespace SparseMixedCount

open Finset

def count {α β γ : Type*} [DecidableEq γ] (s : Finset α) (t : Finset β)
    (f : α → γ) (g : β → γ) : ℕ :=
  ((s ×ˢ t).filter fun p => f p.1 = g p.2).card

private theorem count_eq_sum {α β γ : Type*} [DecidableEq γ] (s : Finset α) (t : Finset β)
    (f : α → γ) (g : β → γ) (values : Finset γ) (hs : s.image f ⊆ values) :
    count s t f g = ∑ v ∈ values, (s.filter fun a => f a = v).card *
      (t.filter fun b => g b = v).card := by
  classical
  unfold count
  rw [card_eq_sum_card_fiberwise (f := fun p : α × β => f p.1) (t := values) (by
    intro p hp
    exact hs (mem_image_of_mem _ (mem_product.mp (mem_filter.mp hp).1).1))]
  apply sum_congr rfl
  intro v hv
  rw [← card_product]
  apply congrArg Finset.card
  ext p
  simp only [mem_filter, mem_product]
  grind

theorem count_sq_le {α β γ : Type*} [DecidableEq γ] (s : Finset α) (t : Finset β)
    (f : α → γ) (g : β → γ) :
    count s t f g ^ 2 ≤ count s s f f * count t t g g := by
  classical
  let values := s.image f ∪ t.image g
  have hs : s.image f ⊆ values := subset_union_left
  have ht : t.image g ⊆ values := subset_union_right
  rw [count_eq_sum s t f g values hs, count_eq_sum s s f f values hs,
    count_eq_sum t t g g values ht]
  simpa only [sq] using sum_mul_sq_le_sq_mul_sq values
    (fun v => (s.filter fun a => f a = v).card)
    (fun v => (t.filter fun b => g b = v).card)

end SparseMixedCount

namespace BlueRichTriple

open Finset GoldbachPolynomialCollisions

abbrev Triple := Fin 3 → ℕ

def triples (A : Finset ℕ) : Finset Triple := Fintype.piFinset fun _ => A

def signedValue (P : Polynomial ℤ) (u : Triple) : ℤ :=
  P.eval (u 0 : ℤ) + P.eval (u 1 : ℤ) - P.eval (u 2 : ℤ)

private def swapLast (p : Triple × Triple) : Triple × Triple :=
  (fun i => if i = 2 then p.2 i else p.1 i, fun i => if i = 2 then p.1 i else p.2 i)

private theorem swapLast_twice (p : Triple × Triple) : swapLast (swapLast p) = p := by
  apply Prod.ext <;> funext i <;> by_cases hi : i = 2 <;> simp [swapLast, hi]

private theorem swapLast_mem (A : Finset ℕ) (p : Triple × Triple)
    (hp : p ∈ triples A ×ˢ triples A) : swapLast p ∈ triples A ×ˢ triples A := by
  obtain ⟨hx, hy⟩ := mem_product.mp hp
  have hx' := Fintype.mem_piFinset.mp hx
  have hy' := Fintype.mem_piFinset.mp hy
  apply mem_product.mpr
  constructor <;> apply Fintype.mem_piFinset.mpr <;> intro i <;>
    by_cases hi : i = 2 <;> simp only [swapLast, hi, ↓reduceIte] <;> first | apply hx' | apply hy'

theorem signed_energy (P : Polynomial ℤ) (A : Finset ℕ) :
    (((triples A) ×ˢ (triples A)).filter
      (fun p => signedValue P p.1 = signedValue P p.2)).card = Task0340Aux.cnt P A 3 := by
  classical
  unfold Task0340Aux.cnt
  apply Finset.card_bij' (fun p _ => swapLast p) (fun p _ => swapLast p)
  · intro p hp
    obtain ⟨hm, he⟩ := mem_filter.mp hp
    apply mem_filter.mpr
    refine ⟨swapLast_mem A p hm, ?_⟩
    simp [swapLast, Fin.sum_univ_three]
    dsimp [signedValue] at he
    omega
  · intro p hp
    obtain ⟨hm, he⟩ := mem_filter.mp hp
    refine mem_filter.mpr ⟨swapLast_mem A p hm, ?_⟩
    simp only [Fin.sum_univ_three] at he
    simp [signedValue, swapLast]
    omega
  · exact fun p _ => swapLast_twice p
  · exact fun p _ => swapLast_twice p

theorem nonzero_difference_pairs (P : Polynomial ℤ) (hd : 2 ≤ P.natDegree)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 1 ≤ M → ∀ A ⊆ Icc 1 M, ∀ t : ℤ, t ≠ 0 →
      ((differencePairs P A t).card : ℝ) ≤ C * (M : ℝ) ^ ε := by
  obtain ⟨C, hC, hall⟩ := uniformly_bounded_difference_pairs P hd hε
  refine ⟨C, hC, ?_⟩
  intro M hM A hA t ht
  rcases eq_empty_or_nonempty (differencePairs P A t) with he | ⟨p, hp⟩
  · rw [he]
    simp only [card_empty, Nat.cast_zero]
    positivity
  have hh := mem_filter.mp hp
  obtain ⟨hx, hy⟩ := mem_product.mp hh.1
  apply hall M hM A t ht
  have coef : (Taskdda5bdAux.lsum P : ℝ) ≤ coefficientBound P := by
    unfold Taskdda5bdAux.lsum coefficientBound
    push_cast
    simp only [Int.norm_eq_abs]
    linarith
  have hg (x : ℕ) (hx : x ∈ A) :
      ‖P.eval (x : ℤ)‖ ≤ coefficientBound P * (M : ℝ) ^ P.natDegree := by
    have hh' := mem_Icc.mp (hA hx)
    have hu := Taskdda5bdAux.abs_eval_le P M hM (x : ℤ)
      ⟨by exact_mod_cast hh'.1, by exact_mod_cast hh'.2⟩
    rw [Int.norm_eq_abs]
    exact (show |((P.eval (x : ℤ) : ℤ) : ℝ)| ≤
      (Taskdda5bdAux.lsum P : ℝ) * (M : ℝ) ^ P.natDegree by exact_mod_cast hu).trans
        (mul_le_mul_of_nonneg_right coef (by positivity))
  have hpos : 0 ≤ coefficientBound P * (M : ℝ)^P.natDegree := by
    unfold coefficientBound
    positivity
  rw [← hh.2]
  have hu := (norm_sub_le (P.eval (p.1 : ℤ)) (P.eval (p.2 : ℤ))).trans
    (add_le_add (hg _ hx) (hg _ hy))
  linarith

end BlueRichTriple

namespace BlueRichPairs

private theorem zero_pairs_le (P : Polynomial ℤ) (hp : P.natDegree = 3) (A : Finset ℕ) :
    ((A ×ˢ A).filter (fun a => P.eval (a.1 : ℤ) - P.eval (a.2 : ℤ) = 0)).card ≤ 3 * A.card := by
  classical
  have he : ((A ×ˢ A).filter (fun a => P.eval (a.1 : ℤ) - P.eval (a.2 : ℤ) = 0)) =
      GoldbachPolynomialCollisions.differencePairs P A 0 := by
    ext z
    simp [GoldbachPolynomialCollisions.differencePairs]
  rw [he]
  exact (GoldbachPolynomialCollisions.difference_pairs_zero_card_le P (by omega) A).trans_eq
    (by rw [hp, Nat.mul_comm])

theorem shifted_collision_le {γ : Type*} [DecidableEq γ]
    (P : Polynomial ℤ) (hP : P.natDegree = 3)
    (A : Finset ℕ) (W : Finset γ) (g : γ → ℤ) (T : ℕ)
    (hdiff : ∀ k : ℤ, k ≠ 0 →
      ((A ×ˢ A).filter (fun a => P.eval (a.1 : ℤ) - P.eval (a.2 : ℤ) = k)).card ≤ T) :
    let B := A ×ˢ W
    let f := fun p : ℕ × γ => P.eval (p.1 : ℤ) + g p.2
    ((B ×ˢ B).filter (fun z => f z.1 = f z.2)).card ≤
      (3 * A.card) * ((W ×ˢ W).filter (fun z => g z.1 = g z.2)).card + T * W.card ^ 2 := by
  classical
  dsimp only
  let U := W ×ˢ W
  let V := A ×ˢ A
  let d := fun z : ℕ × ℕ => P.eval (z.1 : ℤ) - P.eval (z.2 : ℤ)
  let h := fun z : γ × γ => g z.2 - g z.1
  let C := (U ×ˢ V).filter (fun z => d z.2 = h z.1)
  have hperm :
      (((A ×ˢ W) ×ˢ (A ×ˢ W)).filter (fun z =>
        P.eval (z.1.1 : ℤ) + g z.1.2 = P.eval (z.2.1 : ℤ) + g z.2.2)).card = C.card := by
    apply Finset.card_nbij' (fun z => ((z.1.2, z.2.2), (z.1.1, z.2.1)))
      (fun z => ((z.2.1, z.1.1), (z.2.2, z.1.2)))
    · rintro ⟨⟨x,v⟩,⟨y,w⟩⟩ hz
      simp [C, U, V, d, h, Finset.mem_product] at hz ⊢
      exact ⟨⟨⟨hz.1.1.2,hz.1.2.2⟩,hz.1.1.1,hz.1.2.1⟩, by omega⟩
    · rintro ⟨⟨v,w⟩,⟨x,y⟩⟩ hz
      simp [C, U, V, d, h, Finset.mem_product] at hz ⊢
      exact ⟨⟨⟨hz.1.2.1,hz.1.1.1⟩,hz.1.2.2,hz.1.1.2⟩, by omega⟩
    · intro z hz
      rfl
    · intro z hz
      rfl
  rw [hperm]
  have hcard : C.card = ∑ u ∈ U, (V.filter (fun v => d v = h u)).card := by
    dsimp [C]
    rw [Finset.card_filter, Finset.sum_product]
    simp only [Finset.card_filter]
  rw [hcard]
  calc
    _ ≤ ∑ u ∈ U, ((if g u.1 = g u.2 then 3 * A.card else 0) + T) := by
      apply Finset.sum_le_sum
      intro u hu
      by_cases he : g u.1 = g u.2
      · have hzero : h u = 0 := by simp [h, he]
        simpa [he, hzero, V, d] using (zero_pairs_le P hP A).trans (Nat.le_add_right _ T)
      · have hn : h u ≠ 0 := by simpa [h, sub_ne_zero, ne_comm] using he
        simpa [he, V, d] using hdiff (h u) hn
    _ = _ := by
      rw [Finset.sum_add_distrib]
      simp only [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
        U, Finset.card_product, sq]
      ac_rfl

end BlueRichPairs

namespace BlueRichTotal

open Finset BlueRichTriple

private def pack (p q : Triple × ℕ) : Fin 4 → ℕ :=
  ![p.1 0, p.1 1, q.1 2, q.2]

private def unpack (x y : Fin 4 → ℕ) : Triple × ℕ :=
  (![x 0, x 1, y 2], y 3)

private theorem unpack_pack (p q : Triple × ℕ) : unpack (pack p q) (pack q p) = p := by
  apply Prod.ext
  · funext i
    fin_cases i <;> rfl
  · rfl

private theorem pack_unpack (x y : Fin 4 → ℕ) : pack (unpack x y) (unpack y x) = x := by
  funext i
  fin_cases i <;> rfl

private theorem pack_mem (A : Finset ℕ) {p q : Triple × ℕ}
    (hp : p ∈ triples A ×ˢ A) (hq : q ∈ triples A ×ˢ A) :
    pack p q ∈ Fintype.piFinset fun _ => A := by
  have hp' := Fintype.mem_piFinset.mp (mem_product.mp hp).1
  have hq' := Fintype.mem_piFinset.mp (mem_product.mp hq).1
  apply Fintype.mem_piFinset.mpr
  intro i
  fin_cases i
  · exact hp' 0
  · exact hp' 1
  · exact hq' 2
  · exact (mem_product.mp hq).2

private theorem unpack_mem (A : Finset ℕ) {x y : Fin 4 → ℕ}
    (hx : x ∈ Fintype.piFinset fun _ => A) (hy : y ∈ Fintype.piFinset fun _ => A) :
    unpack x y ∈ triples A ×ˢ A := by
  have hx' := Fintype.mem_piFinset.mp hx
  have hy' := Fintype.mem_piFinset.mp hy
  apply mem_product.mpr
  refine ⟨Fintype.mem_piFinset.mpr ?_, hy' 3⟩
  intro i
  fin_cases i
  · exact hx' 0
  · exact hx' 1
  · exact hy' 2

theorem count_eq (P : Polynomial ℤ) (A : Finset ℕ) :
    SparseMixedCount.count (triples A ×ˢ A) (triples A ×ˢ A)
      (fun p => signedValue P p.1 - P.eval (p.2 : ℤ))
      (fun p => signedValue P p.1 - P.eval (p.2 : ℤ)) = Task0340Aux.cnt P A 4 := by
  classical
  unfold SparseMixedCount.count Task0340Aux.cnt
  apply card_bij' (fun p _ => (pack p.1 p.2, pack p.2 p.1))
    (fun p _ => (unpack p.1 p.2, unpack p.2 p.1))
  · intro p hp
    obtain ⟨hm, he⟩ := mem_filter.mp hp
    obtain ⟨hl, hr⟩ := mem_product.mp hm
    apply mem_filter.mpr
    refine ⟨mem_product.mpr ⟨pack_mem A hl hr, pack_mem A hr hl⟩, ?_⟩
    simp only [Fin.sum_univ_four, pack, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
    dsimp [signedValue] at he
    omega
  · intro p hp
    obtain ⟨hm, he⟩ := mem_filter.mp hp
    obtain ⟨hl, hr⟩ := mem_product.mp hm
    apply mem_filter.mpr
    refine ⟨mem_product.mpr ⟨unpack_mem A hl hr, unpack_mem A hr hl⟩, ?_⟩
    simp only [Fin.sum_univ_four] at he
    simp only [signedValue, unpack, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    omega
  · exact fun p _ => Prod.ext (unpack_pack p.1 p.2) (unpack_pack p.2 p.1)
  · exact fun p _ => Prod.ext (pack_unpack p.1 p.2) (pack_unpack p.2 p.1)

end BlueRichTotal

namespace BlueRichTail

open Finset BlueRichTriple SparseMixedCount

abbrev Row := (Fin 3 → ℕ) × ℕ
def rows (A : Finset ℕ) : Finset Row := triples A ×ˢ A
def value (P : Polynomial ℤ) (r : Row) : ℤ := signedValue P r.1 - P.eval (r.2 : ℤ)
def reps (P : Polynomial ℤ) (A : Finset ℕ) (w : ℤ) : ℕ :=
  ((rows A).filter fun r => value P r = w).card
noncomputable def heavyRows (P : Polynomial ℤ) (A : Finset ℕ) (H : ℝ) :=
  (rows A).filter fun r => H ≤ (reps P A (value P r) : ℝ)
def mass (P : Polynomial ℤ) (A : Finset ℕ) (E : Finset Row) : ℕ :=
  count (rows A) E (value P) (value P)

lemma mass_eq (P : Polynomial ℤ) (A : Finset ℕ) (E : Finset Row) :
    mass P A E = ∑ r ∈ E, reps P A (value P r) := by
  classical
  unfold mass count
  rw [card_eq_sum_card_fiberwise (f := fun p : Row × Row => p.2) (t := E) (by
    intro p hp
    exact (mem_product.mp (mem_filter.mp hp).1).2)]
  refine sum_congr rfl fun r hr => ?_
  have he : (((rows A ×ˢ E).filter fun p => value P p.1 = value P p.2).filter fun p => p.2 = r) =
      ((rows A).filter fun q => value P q = value P r) ×ˢ {r} := by
    ext ⟨x,y⟩
    simp only [mem_filter, mem_product, mem_singleton]
    aesop
  rw [he, card_product, card_singleton, mul_one]
  rfl

lemma square_bound (P : Polynomial ℤ) (hp : P.natDegree = 3) (A : Finset ℕ)
    (E : Finset Row) (hE : E ⊆ rows A) (B : ℕ)
    (hdiff : ∀ k : ℤ, k ≠ 0 → ((A ×ˢ A).filter fun p =>
      P.eval (p.1 : ℤ) - P.eval (p.2 : ℤ) = k).card ≤ B) :
    (mass P A E)^2 ≤ Task0340Aux.cnt P A 3 * (3*A.card*mass P A E + B*E.card^2) := by
  classical
  let shift : ℕ × Row → ℤ := fun p => P.eval (p.1 : ℤ) + value P p.2
  have inj : mass P A E ≤ count (triples A) (A ×ˢ E) (signedValue P) shift := by
    apply card_le_card_of_injOn (fun p : Row × Row => (p.1.1,(p.1.2,p.2)))
    · rintro ⟨⟨x,a⟩,r⟩ hi
      obtain ⟨hpair,hw⟩ := mem_filter.mp hi
      obtain ⟨hx,ha⟩ := mem_product.mp (mem_product.mp hpair).1
      exact mem_filter.mpr ⟨mem_product.mpr ⟨hx,mem_product.mpr ⟨ha,(mem_product.mp hpair).2⟩⟩,
        (sub_eq_iff_eq_add.mp (show signedValue P x - P.eval (a : ℤ) = value P r from hw)).trans (add_comm _ _)⟩
    · rintro ⟨⟨x,a⟩,r⟩ _ ⟨⟨y,b⟩,v⟩ _ h
      simpa [and_assoc] using h
  have hd : count E E (value P) (value P) ≤ mass P A E := by
    apply card_le_card
    intro p h
    obtain ⟨hpair,hw⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨mem_product.mpr ⟨hE (mem_product.mp hpair).1,(mem_product.mp hpair).2⟩, hw⟩
  have cs := count_sq_le (triples A) (A ×ˢ E) (signedValue P) shift
  have h1 : count (triples A) (triples A) (signedValue P) (signedValue P) = _ := signed_energy P A
  have h2 := BlueRichPairs.shifted_collision_le P hp A E (value P) B hdiff
  have h3 : count (A ×ˢ E) (A ×ˢ E) shift shift ≤ 3*A.card*mass P A E + B*E.card^2 :=
    h2.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ hd) _)
  rw [h1] at cs
  exact (Nat.pow_le_pow_left inj 2).trans (cs.trans (Nat.mul_le_mul_left _ h3))

theorem strong_tail (P : Polynomial ℤ) (hp : P.natDegree = 3) (A : Finset ℕ) (B : ℕ)
    (hdiff : ∀ k : ℤ, k ≠ 0 → ((A ×ˢ A).filter fun p =>
      P.eval (p.1 : ℤ) - P.eval (p.2 : ℤ) = k).card ≤ B) (H : ℝ) (hH : 0 < H)
    (hsize : 2 * (B : ℝ) * Task0340Aux.cnt P A 3 ≤ H^2) :
    (mass P A (heavyRows P A H) : ℝ) ≤ 6 * (A.card : ℝ) * Task0340Aux.cnt P A 3 := by
  classical
  let E := heavyRows P A H
  let S : ℝ := mass P A E
  let U : ℝ := Task0340Aux.cnt P A 3
  have hu : 0 ≤ U := Nat.cast_nonneg _
  have hl : (E.card : ℝ) * H ≤ S := by
    dsimp [S]
    rw [mass_eq, Nat.cast_sum]
    simpa only [sum_const, nsmul_eq_mul] using
      (sum_le_sum (s := E) (f := fun _ => H) (g := fun r => (reps P A (value P r) : ℝ))
        (fun r hr => (mem_filter.mp hr).2))
  have hsq : S^2 ≤ U * (3*(A.card : ℝ)*S + (B : ℝ)*(E.card : ℝ)^2) := by
    dsimp only [S,U]
    exact_mod_cast square_bound P hp A E (filter_subset _ _) B hdiff
  have hbig : 2 * U * (B : ℝ) * (E.card : ℝ)^2 ≤ S^2 := by
    calc
      _ ≤ H^2 * (E.card : ℝ)^2 := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        simpa only [U, mul_right_comm] using hsize
      _ = ((E.card : ℝ)*H)^2 := by ring
      _ ≤ S^2 := by gcongr
  change S ≤ 6*(A.card : ℝ)*U
  by_contra! h
  have hs : 0 < S := lt_of_le_of_lt (by positivity) h
  nlinarith only [hsq, hbig, mul_pos (sub_pos.mpr h) hs]
end BlueRichTail

namespace BlueRichTail

open Finset

theorem uniform_tail (P : Polynomial ℤ) (hp : P.natDegree = 3) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 2 ≤ M → ∀ A ⊆ Icc 1 M, ∀ H : ℝ, 0 < H →
      C * (M : ℝ) ^ (1 / 2 + 2 * ε) * (A.card : ℝ) ^ 3 ≤ H ^ 2 →
      (mass P A (heavyRows P A H) : ℝ) ≤ C * (M : ℝ) ^ (1 / 2 + ε) * (A.card : ℝ) ^ 4 := by
  obtain ⟨D, hD, hd⟩ := BlueRichTriple.nonzero_difference_pairs P (by omega) ε hε
  obtain ⟨K, hK, hk⟩ := Task0340Aux.sixth P hp.ge (1 / 2 + ε) (by linarith)
  let C := max (2 * D * K) (6 * K)
  have hc₁ : 2 * D * K ≤ C := le_max_left _ _
  have hc₂ : 6 * K ≤ C := le_max_right _ _
  refine ⟨C, lt_of_lt_of_le (by positivity : 0 < 6 * K) hc₂, ?_⟩
  intro M hM A hA H hH hscale
  have hm : (0 : ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  let B := ⌊D * (M : ℝ) ^ ε⌋₊
  have hB : (B : ℝ) ≤ D * (M : ℝ) ^ ε := Nat.floor_le (by positivity)
  have hdiff (t : ℤ) (ht : t ≠ 0) : ((A ×ˢ A).filter (fun p =>
      P.eval (p.1 : ℤ) - P.eval (p.2 : ℤ) = t)).card ≤ B :=
    Nat.le_floor (hd M (by omega) A hA t ht)
  have hU := hk M hM A hA
  have hpow : (M : ℝ) ^ ε * (M : ℝ) ^ (1 / 2 + ε) = (M : ℝ) ^ (1 / 2 + 2 * ε) := by
    rw [← Real.rpow_add hm]
    congr 1
    ring
  have hsize : 2 * (B : ℝ) * Task0340Aux.cnt P A 3 ≤ H ^ 2 := by
    calc
      _ ≤ 2 * (D * (M : ℝ) ^ ε) * (K * (M : ℝ) ^ (1 / 2 + ε) * (A.card : ℝ) ^ 3) := by
        gcongr
      _ = (2 * D * K) * ((M : ℝ)^ε * (M : ℝ)^(1 / 2 + ε)) * (A.card : ℝ)^3 := by ring
      _ ≤ C * (M : ℝ) ^ (1 / 2 + 2 * ε) * (A.card : ℝ) ^ 3 := by rw [hpow]; gcongr
      _ ≤ H ^ 2 := hscale
  calc
    _ ≤ 6 * (A.card : ℝ) * Task0340Aux.cnt P A 3 := strong_tail P hp A B hdiff H hH hsize
    _ ≤ 6 * (A.card : ℝ) * (K * (M : ℝ) ^ (1 / 2 + ε) * (A.card : ℝ) ^ 3) := by gcongr
    _ = (6 * K) * (M : ℝ) ^ (1 / 2 + ε) * (A.card : ℝ) ^ 4 := by ring
    _ ≤ C * (M : ℝ) ^ (1 / 2 + ε) * (A.card : ℝ) ^ 4 := by gcongr

end BlueRichTail

namespace BlueRichTail

open Finset

noncomputable def middleRows (P : Polynomial ℤ) (A : Finset ℕ) (L H : ℝ) : Finset Row :=
  (rows A).filter fun r => L < (reps P A (value P r) : ℝ) ∧ (reps P A (value P r) : ℝ) < H

theorem middle_reduction (P : Polynomial ℤ) (A : Finset ℕ) (L H : ℝ) (hL : 0 ≤ L) :
    (Task0340Aux.cnt P A 4 : ℝ) ≤ L * (A.card : ℝ)^4 +
      (mass P A (middleRows P A L H) : ℝ) + (mass P A (heavyRows P A H) : ℝ) := by
  classical
  have htotal : mass P A (rows A) = Task0340Aux.cnt P A 4 := BlueRichTotal.count_eq P A
  have hcard : (rows A).card = A.card ^ 4 := by
    simp [rows, BlueRichTriple.triples, Fintype.card_piFinset, pow_succ]
  have hconstant : L * (A.card : ℝ)^4 = ∑ _ ∈ rows A, L := by
    rw [sum_const, nsmul_eq_mul, hcard, Nat.cast_pow, mul_comm]
  rw [← htotal, mass_eq, mass_eq, mass_eq, hconstant]
  simp only [Nat.cast_sum, middleRows, heavyRows, sum_filter, ← sum_add_distrib]
  apply sum_le_sum
  intro r hr
  let R : ℝ := reps P A (value P r)
  by_cases hh : H ≤ R
  · dsimp [R] at hh
    simp [hh, not_lt.mpr hh, hL]
  · have hlt := lt_of_not_ge hh
    by_cases hl : L < R
    · dsimp [R] at hh hlt hl
      simp [hh, hlt, hl, hL]
    · dsimp [R] at hh hl
      simpa [hh, hl] using le_of_not_gt hl

end BlueRichTail

namespace BlueRichTail

open Finset

/-- Outside the indicated range of representation counts, the eighth moment has
the required bound. The remaining term counts only the rows of intermediate multiplicity. -/
theorem eighth_le_middle (P : Polynomial ℤ) (hp : P.natDegree = 3) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 2 ≤ M → ∀ A ⊆ Icc 1 M, ∀ H : ℝ, 0 < H →
      C * (M : ℝ)^(1/2 + 2*ε) * (A.card : ℝ)^3 ≤ H^2 →
      (∫ t in (0 : ℝ)..1, ‖BlueCubicSparse.kernel P A t‖^8) ≤
        ((M : ℝ)^(7/8 : ℝ) + A.card) * (A.card : ℝ)^4 +
        mass P A (middleRows P A ((M : ℝ)^(7/8 : ℝ) + A.card) H) +
        C * (M : ℝ)^(1/2 + ε) * (A.card : ℝ)^4 := by
  obtain ⟨C,hC,ht⟩ := uniform_tail P hp ε hε
  refine ⟨C,hC,?_⟩
  intro M hM A hA H hH hg
  rw [BlueCubicSparse.eighth_eq_count]
  exact (middle_reduction P A _ H (by positivity)).trans
    (add_le_add_right (ht M hM A hA H hH hg) _)

end BlueRichTail

namespace BlueRichTail

open Finset BlueRichTriple SparseMixedCount

/-- A translated polynomial difference set captures at most the sixth moment in four-term representations. -/
theorem translate_first_moment (P : Polynomial ℤ) (A : Finset ℕ)
    (W : Finset ℤ) (c : ℤ)
    (hW : ∀ w ∈ W, ∃ a ∈ A, ∃ b ∈ A, w = c + P.eval (a : ℤ) - P.eval (b : ℤ)) :
    ∑ w ∈ W, reps P A w ≤ Task0340Aux.cnt P A 3 := by
  classical
  let S := triples A
  let f := signedValue P
  let g := fun u : Triple => c + f u
  have hin : ((rows A).filter (fun r => value P r ∈ W)).card ≤ count S S f g := by
    unfold count
    apply Finset.card_le_card_of_surjOn (fun z : Triple × Triple => (z.1, z.2 0))
    rintro ⟨u,x⟩ hr
    obtain ⟨hur,hw⟩ := Finset.mem_filter.mp hr
    obtain ⟨hu,hx⟩ := Finset.mem_product.mp hur
    obtain ⟨a,ha,b,hb,he⟩ := hW _ hw
    let t : Triple := ![x,a,b]
    refine ⟨(u,t), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hu, ?_⟩, ?_⟩, rfl⟩
    · apply Fintype.mem_piFinset.mpr
      intro i
      fin_cases i <;> first | exact hx | exact ha | exact hb
    · change signedValue P u - P.eval (x : ℤ) = c + P.eval (a : ℤ) - P.eval (b : ℤ) at he
      change signedValue P u = c + (P.eval (x : ℤ) + P.eval (a : ℤ) - P.eval (b : ℤ))
      omega
  have hf : count S S f f = Task0340Aux.cnt P A 3 := signed_energy P A
  have hg : count S S g g = count S S f f := by simp [count, g]
  have hcs := count_sq_le S S f g
  rw [hg, hf, ← sq] at hcs
  calc
    ∑ w ∈ W, reps P A w = ((rows A).filter (fun r => value P r ∈ W)).card :=
      Finset.sum_card_fiberwise_eq_card_filter (rows A) W (value P)
    _ ≤ count S S f g := hin
    _ ≤ Task0340Aux.cnt P A 3 := (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp hcs


/-- A center may pay a different amount for the part of the level set it covers.
If the payments at each label cover its multiplicity, the sum of squared
multiplicities is bounded by the total payment times the sixth moment. -/
theorem translate_cover_energy (P : Polynomial ℤ) (A : Finset ℕ)
    (W C : Finset ℤ) (covered : ℤ → Finset ℤ) (budget : ℤ → ℝ)
    (hn : ∀ c ∈ C, 0 ≤ budget c)
    (hd : ∀ c ∈ C, ∀ w ∈ covered c, ∃ a ∈ A, ∃ b ∈ A,
      w = c + P.eval (a : ℤ) - P.eval (b : ℤ))
    (hp : ∀ w ∈ W, (reps P A w : ℝ) ≤
      ∑ c ∈ C, if w ∈ covered c then budget c else 0) :
    ∑ w ∈ W, (reps P A w : ℝ)^2 ≤
      (∑ c ∈ C, budget c) * Task0340Aux.cnt P A 3 := by
  classical
  calc
    _ ≤ ∑ w ∈ W, (reps P A w : ℝ) *
        (∑ c ∈ C, if w ∈ covered c then budget c else 0) := by
      apply sum_le_sum
      intro w hw
      rw [sq]
      exact mul_le_mul_of_nonneg_left (hp w hw) (by positivity)
    _ = ∑ c ∈ C, (∑ w ∈ W.filter (fun w => w ∈ covered c),
        (reps P A w : ℝ)) * budget c := by
      simp_rw [mul_sum, mul_ite, mul_zero]
      rw [sum_comm]
      apply sum_congr rfl
      intro c hc
      rw [sum_mul, sum_filter]
    _ ≤ ∑ c ∈ C, (Task0340Aux.cnt P A 3 : ℝ) * budget c := by
      apply sum_le_sum
      intro c hc
      apply mul_le_mul_of_nonneg_right _ (hn c hc)
      exact_mod_cast translate_first_moment P A _ c
        (fun w hw => hd c hc w (mem_filter.mp hw).2)
    _ = _ := by rw [← mul_sum, mul_comm]


theorem mass_on_labels (P : Polynomial ℤ) (A : Finset ℕ) (W : Finset ℤ) :
    mass P A ((rows A).filter fun r => value P r ∈ W) = ∑ w ∈ W, (reps P A w)^2 := by
  classical
  rw [mass_eq]
  let E := (rows A).filter fun r => value P r ∈ W
  have on : ∀ r ∈ E, value P r ∈ W := fun r hr => (mem_filter.mp hr).2
  change ∑ r ∈ E, reps P A (value P r) = _
  rw [← sum_fiberwise_of_maps_to on]
  apply sum_congr rfl
  intro w hw
  have he : E.filter (fun r => value P r = w) = (rows A).filter (fun r => value P r = w) := by
    ext r
    simp only [E, mem_filter]
    aesop
  rw [he]
  calc
    _ = ∑ _r ∈ (rows A).filter (fun r => value P r = w), reps P A w := by
      apply sum_congr rfl
      intro r hr
      rw [(mem_filter.mp hr).2]
    _ = _ := by simp [reps, sq]

end BlueRichTail

namespace SparsePrimeGrid

open Finset Polynomial SparseFrequencyGrid

theorem prime_fiber_bound (P : Polynomial ℤ) (hP : P.natDegree = 3)
    (q : ℕ) (hq : q.Prime) (hlc : ¬(q : ℤ) ∣ P.leadingCoeff)
    (M : ℕ) (hMq : M ≤ q) (A : Finset ℕ) (hA : A ⊆ Icc 1 M) (t : ℤ) :
    (A.filter (fun n : ℕ => (q : ℤ) ∣ P.eval (n : ℤ) - t)).card ≤ 3 := by
  classical
  let _ : Fact q.Prime := ⟨hq⟩
  let ι := Int.castRingHom (ZMod q)
  let F := P.map ι - Polynomial.C (ι t)
  have hlead : ι P.leadingCoeff ≠ 0 :=
    fun h => hlc ((ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mp h)
  have hF : F.natDegree = 3 := by
    rw [show F = P.map ι - Polynomial.C (ι t) from rfl, Polynomial.natDegree_sub_C,
      Polynomial.natDegree_map_of_leadingCoeff_ne_zero ι hlead, hP]
  have hne : F ≠ 0 := by
    intro he
    simp [he] at hF
  let S := A.filter (fun n : ℕ => (q : ℤ) ∣ P.eval (n : ℤ) - t)
  refine (Finset.card_le_card_of_injOn (s := S) (t := F.roots.toFinset)
    (fun n : ℕ => (n : ZMod q)) ?_ ?_).trans ?_
  · intro n hn
    have he : ι (P.eval (n : ℤ) - t) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mpr (Finset.mem_filter.mp hn).2
    apply Multiset.mem_toFinset.mpr
    apply (Polynomial.mem_roots hne).mpr
    change F.eval (n : ZMod q) = 0
    have hncast : (n : ZMod q) = ι (n : ℤ) := by simp [ι]
    rw [hncast]
    simpa only [F, Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_map_apply, map_sub] using he
  · intro x hx y hy hxy
    have bx := mem_Icc.mp (hA (Finset.mem_filter.mp hx).1)
    have by' := mem_Icc.mp (hA (Finset.mem_filter.mp hy).1)
    cases x with
    | zero => omega
    | succ i =>
      cases y with
      | zero => omega
      | succ j =>
        change ((i + 1 : ℕ) : ZMod q) = ((j + 1 : ℕ) : ZMod q) at hxy
        have hcast : (i : ZMod q) = (j : ZMod q) := by simpa only [Nat.cast_add_one, add_left_inj] using hxy
        have hm := (ZMod.natCast_eq_natCast_iff i j q).mp hcast
        exact congrArg Nat.succ (hm.eq_of_lt_of_lt (by omega) (by omega))
  · exact (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' F).trans_eq hF)


theorem modCollisions_le_of_fiber (P : Polynomial ℤ) (A : Finset ℕ) (q B : ℕ)
    (h : ∀ t : ℤ, (A.filter (fun n : ℕ => (q : ℤ) ∣ P.eval (n : ℤ) - t)).card ≤ B) :
    (modCollisions P A q).card ≤ B * A.card ^ 7 := by
  classical
  let U := Fintype.piFinset fun _ : Fin 3 => A
  let V := Fintype.piFinset fun _ : Fin 4 => A
  let freeze := fun p : (Fin 4 → ℕ) × (Fin 4 → ℕ) =>
    ((fun i : Fin 3 => p.1 i.succ), p.2)
  have hm : ((modCollisions P A q : Finset _) : Set _).MapsTo freeze
      ((U ×ˢ V : Finset _) : Set _) := by
    intro p hp
    obtain ⟨hl, hr⟩ := mem_product.mp (mem_filter.mp hp).1
    exact mem_product.mpr ⟨Fintype.mem_piFinset.mpr
      (fun i : Fin 3 => Fintype.mem_piFinset.mp hl i.succ), hr⟩
  rw [card_eq_sum_card_fiberwise hm]
  calc
    _ ≤ ∑ _ ∈ U ×ˢ V, B := by
      apply sum_le_sum
      intro r hr
      let t := (∑ i, P.eval (r.2 i : ℤ)) - ∑ i, P.eval (r.1 i : ℤ)
      refine (card_le_card_of_injOn (t := A.filter (fun n : ℕ => (q : ℤ) ∣ P.eval (n : ℤ) - t))
        (fun p : (Fin 4 → ℕ) × (Fin 4 → ℕ) => p.1 0) ?_ ?_).trans (h t)
      · intro p hp
        obtain ⟨hp', he⟩ := mem_filter.mp hp
        obtain ⟨hm', hd⟩ := mem_filter.mp hp'
        have hleft := Fintype.mem_piFinset.mp (mem_product.mp hm').1 0
        apply mem_filter.mpr
        refine ⟨hleft, ?_⟩
        subst r
        dsimp only [freeze, t]
        rw [sub_sub_eq_add_sub]
        convert hd using 1
        rw [Fin.sum_univ_succ (fun i : Fin 4 => P.eval (p.1 i : ℤ))]
      · intro p hp v hv he
        have hf : freeze p = freeze v := (mem_filter.mp hp).2.trans (mem_filter.mp hv).2.symm
        apply Prod.ext
        · funext i
          refine Fin.cases he (fun j => ?_) i
          exact congrFun (congrArg Prod.fst hf) j
        · exact congrArg (fun z : (Fin 3 → ℕ) × (Fin 4 → ℕ) => z.2) hf
    _ = B * A.card ^ 7 := by
      simp [U, V, Fintype.card_piFinset, pow_succ]
      ring


noncomputable def shiftedGrids {ι : Type*} (P : Polynomial ℤ) (A : Finset ℕ)
    (I : Finset ι) (den : ι → ℕ) (center : ι → ℝ) (β : ℝ) : ℝ :=
  ∑ j ∈ I, ∑ a ∈ range (den j),
    ‖BlueCubicSparse.kernel P A (center j + β + (a : ℝ) / den j)‖ ^ 8

theorem arc_bound_of_counts {ι : Type*} (P : Polynomial ℤ) (A : Finset ℕ)
    (I : Finset ι) (den : ι → ℕ) (center : ι → ℝ) (w : ℝ) (hw : 0 ≤ w)
    (hq : ∀ j ∈ I, 0 < den j) (B : ℕ)
    (hb : ∀ j ∈ I, (SparseFrequencyGrid.modCollisions P A (den j)).card ≤ B) :
    (∫ β in -w..w, shiftedGrids P A I den center β) ≤
      2 * w * (∑ j ∈ I, (den j : ℝ)) * B := by
  have hc : Continuous (shiftedGrids P A I den center) := by
    unfold shiftedGrids BlueCubicSparse.kernel
    fun_prop
  have hg (β : ℝ) : shiftedGrids P A I den center β ≤
      (∑ j ∈ I, (den j : ℝ)) * B := by
    unfold shiftedGrids
    rw [sum_mul]
    apply sum_le_sum
    intro j hj
    exact (SparseFrequencyGrid.eighth_le P A (den j) (hq j hj) (center j + β)).trans
      (mul_le_mul_of_nonneg_left (by exact_mod_cast hb j hj) (by positivity))
  have hi := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume)
    (show -w ≤ w by linarith) (hc.intervalIntegrable _ _)
    (continuous_const.intervalIntegrable _ _) (fun β _ => hg β)
  rw [intervalIntegral.integral_const, smul_eq_mul] at hi
  convert hi using 1
  ring

/-- At the sparse density, the target exponent holds on translated prime grids whose
total number of sampled frequencies is at most the square of the input length. -/
theorem prime_arcs {ι : Type*} (P : Polynomial ℤ) (hp : P.natDegree = 3) (A : Finset ℕ)
    (I : Finset ι) (den : ι → ℕ) (center : ι → ℝ) (M : ℕ) (hM : 2 ≤ M)
    (hZ : (A.card : ℝ) ≤ (M : ℝ) ^ (5/8 : ℝ))
    (hD : (∑ j ∈ I, (den j : ℝ)) ≤ (M : ℝ)^2)
    (hA : A ⊆ Icc 1 M) (hprime : ∀ j ∈ I, (den j).Prime)
    (hMq : ∀ j ∈ I, M ≤ den j) (hlc : ∀ j ∈ I, ¬ (den j : ℤ) ∣ P.leadingCoeff) :
    (∫ β in -(1/(M : ℝ)^3)..(1/(M : ℝ)^3), shiftedGrids P A I den center β) ≤
      6 * (M : ℝ)^(7/8 : ℝ) * (A.card : ℝ)^4 := by
  have hm : (0 : ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  have hcube : (A.card : ℝ)^3 ≤ (M : ℝ) * (M : ℝ)^(7/8 : ℝ) := by
    calc
      _ ≤ ((M : ℝ)^(5/8 : ℝ))^3 := by gcongr
      _ = (M : ℝ) ^ (15/8 : ℝ) := by
        rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul hm.le]
        norm_num
      _ = _ := by
        conv_rhs => lhs; rw [← Real.rpow_one (M : ℝ)]
        rw [← Real.rpow_add hm]
        norm_num
  have hb (j) (hj : j ∈ I) : (SparseFrequencyGrid.modCollisions P A (den j)).card ≤
      3 * A.card^7 := modCollisions_le_of_fiber P A (den j) 3
        (prime_fiber_bound P hp (den j) (hprime j hj) (hlc j hj) M (hMq j hj) A hA)
  have hi := arc_bound_of_counts P A I den center (1/(M : ℝ)^3) (by positivity)
    (fun j hj => (hprime j hj).pos) _ hb
  push_cast at hi
  refine hi.trans ?_
  calc
    _ ≤ 2 * (1/(M : ℝ)^3) * (M : ℝ)^2 * (3 * (A.card : ℝ)^7) := by gcongr
    _ = 6 * (A.card : ℝ)^3 / M * (A.card : ℝ)^4 := by field_simp; ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      apply (div_le_iff₀ hm).mpr
      linarith only [hcube]

end SparsePrimeGrid

/- The signed divisor estimate and the degree and root bounds for finite
differences used below are from Taskdda5bdac590d63962e81a07e by guino-yang. -/

namespace SparseShiftFiber

open Finset Taskdda5bdAux

def rows (P : Polynomial ℤ) (A : Finset ℤ) (d k : ℤ) : Finset Q4 :=
  (quads A).filter fun p => p.1 + p.2.1 - p.2.2.1 - p.2.2.2 = d ∧
    P.eval p.1 + P.eval p.2.1 - P.eval p.2.2.1 - P.eval p.2.2.2 = k

def residual (P : Polynomial ℤ) (d k x : ℤ) : ℤ :=
  k - P.eval x + P.eval (x-d)

private theorem eval_cubic (P : Polynomial ℤ) (hP : P.natDegree = 3) (x : ℤ) :
    P.eval x = P.coeff 3 * x^3 + P.coeff 2 * x^2 + P.coeff 1 * x + P.coeff 0 := by
  rw [Polynomial.eval_eq_sum_range' (n := 4) (by omega)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, mul_one, pow_one]
  ring

theorem residual_factor (P : Polynomial ℤ) (hP : P.natDegree = 3) (A : Finset ℤ) (d k : ℤ)
    {p : Q4} (hp : p ∈ rows P A d k) :
    residual P d k p.1 = (p.2.2.1 - (p.1-d)) * (p.2.2.2 - (p.1-d)) *
      (3*P.coeff 3*(p.2.2.1+p.2.2.2) + 2*P.coeff 2) := by
  obtain ⟨hl, hk⟩ := (mem_filter.mp hp).2
  have hy : p.2.1 = p.2.2.1 + p.2.2.2 - (p.1-d) := by omega
  simp only [residual, ← hk, hy, eval_cubic P hP]
  ring

private theorem residual_height (P : Polynomial ℤ) (hP : P.natDegree = 3) (M : ℕ)
    (hM : 2 ≤ M) (A : Finset ℤ) (hA : A ⊆ Icc 1 (M : ℤ)) (d k : ℤ)
    {p : Q4} (hp : p ∈ rows P A d k) :
    (residual P d k p.1).natAbs ≤ (6*(P.coeff 3).natAbs + 2*(P.coeff 2).natAbs)*M^3 := by
  obtain ⟨_, hy, hz, hw⟩ := (mem_quads A).mp (mem_filter.mp hp).1
  have hl := (mem_filter.mp hp).2.1
  have hy' := mem_Icc.mp (hA hy)
  have hz' := mem_Icc.mp (hA hz)
  have hw' := mem_Icc.mp (hA hw)
  have h₁ : (p.2.2.1 - (p.1-d)).natAbs ≤ M := by omega
  have h₂ : (p.2.2.2 - (p.1-d)).natAbs ≤ M := by omega
  have hsum : (p.2.2.1 + p.2.2.2).natAbs ≤ 2*M := by omega
  have h₃ : (3*P.coeff 3*(p.2.2.1+p.2.2.2) + 2*P.coeff 2).natAbs ≤
      (6*(P.coeff 3).natAbs + 2*(P.coeff 2).natAbs)*M := by
    calc
      _ ≤ _ := Int.natAbs_add_le _ _
      _ ≤ (3*(P.coeff 3).natAbs)*(2*M)+(2*(P.coeff 2).natAbs)*M := by
        simp only [Int.natAbs_mul]
        change 3 * _ * _ + 2 * _ ≤ _
        exact Nat.add_le_add (Nat.mul_le_mul_left _ hsum)
          (Nat.le_mul_of_pos_right _ (by omega))
      _ = _ := by ring
  rw [residual_factor P hP A d k hp, Int.natAbs_mul, Int.natAbs_mul]
  exact (Nat.mul_le_mul (Nat.mul_le_mul h₁ h₂) h₃).trans_eq (by ring)

private def good (P : Polynomial ℤ) (A : Finset ℤ) (d k : ℤ) :=
  (rows P A d k).filter fun p => residual P d k p.1 ≠ 0

theorem nonzero_count (P : Polynomial ℤ) (hP : P.natDegree = 3) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 2 ≤ M → ∀ A : Finset ℤ, A ⊆ Icc 1 (M : ℤ) →
    ∀ d k : ℤ, ((good P A d k).card : ℝ) ≤ C * (M : ℝ)^ε * A.card := by
  classical
  let K := 6*(P.coeff 3).natAbs + 2*(P.coeff 2).natAbs
  obtain ⟨D, hD, hdiv⟩ := Taskdda5bdAux.uniform K 3 (ε/2) (by positivity)
  have hDp : 0 < D := lt_of_lt_of_le zero_lt_one hD
  let C := D^2
  have hC : 0 < C := sq_pos_of_pos hDp
  refine ⟨C,hC,?_⟩
  intro M hM A hA d k
  let F := good P A d k
  have hmap (p : Q4) (hp : p ∈ F) : p.1 ∈ A :=
    ((mem_quads A).mp (mem_filter.mp (mem_filter.mp hp).1).1).1
  change (F.card : ℝ) ≤ _
  rw [card_eq_sum_card_fiberwise (f := Prod.fst) (t := A) hmap, Nat.cast_sum]
  calc
    _ ≤ ∑ _ ∈ A, C * (M : ℝ)^ε := by
      apply sum_le_sum
      intro x hx
      let S := F.filter fun p : Q4 => p.1 = x
      let V := residual P d k x
      change (S.card : ℝ) ≤ _
      rcases eq_empty_or_nonempty S with he | ⟨r,hr⟩
      · rw [he]
        simp only [card_empty, Nat.cast_zero]
        positivity
      obtain ⟨hrF, hxr⟩ := mem_filter.mp hr
      obtain ⟨hrRows, hn⟩ := mem_filter.mp hrF
      have hV : V ≠ 0 := by simpa only [V, ← hxr] using hn
      have hheight : V.natAbs ≤ K*M^3 := by
        simpa only [V, K, ← hxr] using residual_height P hP M hM A hA d k hrRows
      have hinj : S.card ≤ (sdiv V ×ˢ sdiv V).card := by
        apply card_le_card_of_injOn (fun p : Q4 => (p.2.2.1-(x-d),p.2.2.2-(x-d)))
        · intro p hp
          obtain ⟨hpF, hxp⟩ := mem_filter.mp hp
          have hfac := residual_factor P hP A d k (mem_filter.mp hpF).1
          rw [hxp] at hfac
          apply mem_product.mpr
          constructor <;> apply mem_sdiv hV <;> dsimp only [V] <;> rw [hfac]
          · exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
          · exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
        · rintro ⟨x₁,y₁,z₁,w₁⟩ hp ⟨x₂,y₂,z₂,w₂⟩ hq heq
          obtain ⟨hpF,hx₁⟩ := mem_filter.mp hp
          obtain ⟨hqF,hx₂⟩ := mem_filter.mp hq
          have hl₁ := (mem_filter.mp (mem_filter.mp hpF).1).2.1
          have hl₂ := (mem_filter.mp (mem_filter.mp hqF).1).2.1
          simp only [Prod.mk.injEq] at heq ⊢
          dsimp only at heq hx₁ hx₂ hl₁ hl₂
          omega
      have hs : S.card ≤ (sdiv V).card^2 := by simpa only [card_product, sq] using hinj
      have hh := hdiv M (by omega) V hheight
      calc
        (S.card : ℝ) ≤ ((sdiv V).card : ℝ)^2 := by exact_mod_cast hs
        _ ≤ (D*(M:ℝ)^(ε/2))^2 := by gcongr
        _ = C * (M:ℝ)^ε := by
          rw [mul_pow]
          congr 1
          rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg M)]
          norm_num
    _ = _ := by simp [mul_comm]

private theorem shift_level (P : Polynomial ℤ) (hP : P.natDegree = 3)
    (A : Finset ℤ) (t v : ℤ) (ht : t ≠ 0) :
    (A.filter (fun w => (dif t P).eval w = v)).card ≤ 3 := by
  have hl := le_natDegree_dif (f := P) (n := 2) ht hP
  exact (card_level_le A (dif t P) (by omega) v).trans ((natDegree_dif_le t P).trans_eq hP)

theorem zero_count (P : Polynomial ℤ) (hP : P.natDegree = 3) (A : Finset ℤ)
    (d k : ℤ) (hne : d ≠ 0 ∨ k ≠ 0) :
    ((rows P A d k).filter (fun p => residual P d k p.1 = 0)).card ≤ 12*A.card := by
  classical
  let E := A.filter (fun x => residual P d k x = 0)
  let S := (rows P A d k).filter (fun p => residual P d k p.1 = 0)
  let proj (p : Q4) : ℤ × ℤ := (p.1, p.2.2.1)
  have ecard : E.card ≤ 3 := by
    by_cases hd : d = 0
    · subst d
      have hk : k ≠ 0 := hne.resolve_left (by simp)
      simp [E,residual,hk]
    · apply le_trans (card_le_card (t := A.filter (fun x => (dif (-d) P).eval x = -k)) ?_)
      · exact shift_level P hP A (-d) (-k) (neg_ne_zero.mpr hd)
      · intro x hx
        obtain ⟨ha,hz⟩ := mem_filter.mp hx
        apply mem_filter.mpr ⟨ha, ?_⟩
        rw [eval_dif]
        dsimp only [residual] at hz
        rw [← sub_eq_add_neg]
        omega
  have route (p : Q4) (hp : p ∈ S) :
      p.1 ∈ E ∧ p.2.2.1 ∈ A ∧ p.2.2.2 ∈ A ∧
      p.1 + p.2.1 - p.2.2.1 - p.2.2.2 = d ∧
      P.eval p.1 + P.eval p.2.1 - P.eval p.2.2.1 - P.eval p.2.2.2 = k := by
    obtain ⟨hr,hx⟩ := mem_filter.mp hp
    obtain ⟨hq,hl,hv⟩ := mem_filter.mp hr
    obtain ⟨ha,_,hc,he⟩ := (mem_quads A).mp hq
    exact ⟨mem_filter.mpr ⟨ha,hx⟩,hc,he,hl,hv⟩
  have maps : ∀ p ∈ S, proj p ∈ E ×ˢ A := fun p hp =>
    mem_product.mpr ⟨(route p hp).1,(route p hp).2.1⟩
  have each (x z : ℤ) :
      (S.filter (fun p => proj p = (x,z))).card ≤ if z = x-d then A.card else 3 := by
    let B := S.filter (fun p => proj p = (x,z))
    have label (p : Q4) (hp : p ∈ B) : p.1 = x ∧ p.2.2.1 = z :=
      ⟨congrArg Prod.fst (mem_filter.mp hp).2,congrArg Prod.snd (mem_filter.mp hp).2⟩
    have inj : Set.InjOn (fun p : Q4 => p.2.2.2) (↑B : Set Q4) := by
      rintro ⟨u,v,s,w⟩ hp ⟨u',v',s',w'⟩ hq h
      obtain ⟨rfl,rfl⟩ := label _ hp
      obtain ⟨hu,hs⟩ := label _ hq
      dsimp only at hu hs h
      subst u'
      subst s'
      subst w'
      have hp' := (route _ (mem_filter.mp hp).1).2.2.2.1
      have hq' := (route _ (mem_filter.mp hq).1).2.2.2.1
      dsimp only at hp' hq'
      have : v = v' := by omega
      subst v'
      rfl
    by_cases hz : z = x-d
    · rw [ite_eq_left hz]
      exact card_le_card_of_injOn _ (fun p hp => (route _ (mem_filter.mp hp).1).2.2.1) inj
    · rw [ite_eq_right hz]
      let t := z-x+d
      let v := k-P.eval x+P.eval z
      have ht : t ≠ 0 := by dsimp [t]; omega
      apply le_trans _ (shift_level P hP A t v ht)
      apply card_le_card_of_injOn _ _ inj
      intro p hp
      obtain ⟨_,_,hw,hl,hv⟩ := route _ (mem_filter.mp hp).1
      obtain ⟨hx,hz'⟩ := label _ hp
      rw [hx,hz'] at hl hv
      apply mem_filter.mpr ⟨hw, ?_⟩
      rw [eval_dif,show p.2.2.2 + t = p.2.1 by dsimp [t]; omega]
      dsimp only [v]
      omega
  change S.card ≤ _
  rw [card_eq_sum_card_fiberwise (f := proj) (t := E ×ˢ A) maps, sum_product]
  calc
    _ ≤ ∑ x ∈ E, ∑ z ∈ A, (if z = x-d then A.card else 3) :=
      sum_le_sum fun x _ => sum_le_sum fun z _ => each x z
    _ ≤ ∑ _x ∈ E, (A.card + 3*A.card) := by
      apply sum_le_sum
      intro x hx
      calc
        _ ≤ ∑ z ∈ A, ((if z = x-d then A.card else 0) + 3) := by
          apply sum_le_sum
          intro z hz
          split_ifs <;> omega
        _ ≤ _ := by
          rw [sum_add_distrib]
          simp [Finset.sum_ite_eq',mul_comm]
          split <;> omega
    _ ≤ 12*A.card := by
      simp only [sum_const,nsmul_eq_mul]
      calc
        _ ≤ 3 * (A.card + 3*A.card) := Nat.mul_le_mul_right _ ecard
        _ = _ := by ring

theorem uniform_int (P : Polynomial ℤ) (hP : P.natDegree = 3)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 2 ≤ M → ∀ A : Finset ℤ, A ⊆ Icc 1 (M : ℤ) →
    ∀ d k : ℤ, d ≠ 0 ∨ k ≠ 0 → ((rows P A d k).card : ℝ) ≤ C * (M : ℝ)^ε * A.card := by
  obtain ⟨C,hC,hgood⟩ := nonzero_count P hP ε hε
  refine ⟨C+12, by positivity, ?_⟩
  intro M hM A hA d k hdk
  have hsplit := card_filter_add_card_filter_not
    (s := rows P A d k) (p := fun p => residual P d k p.1 = 0)
  have hz := zero_count P hP A d k hdk
  have hreal : ((rows P A d k).card : ℝ) ≤ 12 * A.card + (good P A d k).card := by
    exact_mod_cast (show (rows P A d k).card ≤ 12*A.card+(good P A d k).card by
      rw [← hsplit]
      exact Nat.add_le_add_right hz _)
  have hpow : 1 ≤ (M : ℝ)^ε := Real.one_le_rpow (by exact_mod_cast (show 1 ≤ M by omega)) hε.le
  have hscale := mul_le_mul_of_nonneg_right hpow (show 0 ≤ 12*(A.card : ℝ) by positivity)
  linarith [hgood M hM A hA d k]

private theorem natural_le_int (P : Polynomial ℤ) (A : Finset ℕ) (d k : ℤ) :
    ((BlueRichTail.rows A).filter (fun r => BlueRichTail.value P r = k ∧
      BlueRichTail.value Polynomial.X r = d)).card ≤ (rows P (A.image Nat.cast) d k).card := by
  classical
  let pack (r : BlueRichTail.Row) : Q4 := (r.1 0, r.1 1, r.1 2, r.2)
  apply card_le_card_of_injOn pack
  · intro r hr
    obtain ⟨hm, hk, hd⟩ := mem_filter.mp hr
    obtain ⟨ht, h4⟩ := mem_product.mp hm
    have h3 := Fintype.mem_piFinset.mp ht
    apply mem_filter.mpr
    refine ⟨(mem_quads _).mpr ⟨mem_image_of_mem _ (h3 0), mem_image_of_mem _ (h3 1),
      mem_image_of_mem _ (h3 2), mem_image_of_mem _ h4⟩, ?_, hk⟩
    simpa only [pack, BlueRichTail.value, BlueRichTriple.signedValue, Polynomial.eval_X] using hd
  · intro r hr s hs he
    dsimp only [pack] at he
    simp only [Prod.mk.injEq, Nat.cast_inj] at he
    apply Prod.ext
    · funext i
      fin_cases i <;> first | exact he.1 | exact he.2.1 | exact he.2.2.1
    · exact he.2.2.2

theorem uniform_natural (P : Polynomial ℤ) (hP : P.natDegree = 3)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 2 ≤ M → ∀ A : Finset ℕ, A ⊆ Icc 1 M →
    ∀ d k : ℤ, k ≠ 0 → (((BlueRichTail.rows A).filter fun r => BlueRichTail.value P r = k ∧
      BlueRichTail.value Polynomial.X r = d).card : ℝ) ≤ C * (M : ℝ)^ε * A.card := by
  obtain ⟨C,hC,hu⟩ := uniform_int P hP ε hε
  refine ⟨C,hC,?_⟩
  intro M hM A hA d k hk
  have hsub : A.image (Nat.cast : ℕ → ℤ) ⊆ Icc 1 (M : ℤ) := by
    intro z hz
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hz
    obtain ⟨h1,h2⟩ := mem_Icc.mp (hA hn)
    exact mem_Icc.mpr ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
  have hu' := hu M hM _ hsub d k (Or.inr hk)
  rw [card_image_of_injective _ Nat.cast_injective] at hu'
  exact (Nat.cast_le.mpr (natural_le_int P A d k)).trans hu'

end SparseShiftFiber

namespace BlueRichTail

open Finset

theorem mass_of_pinned_choices (P : Polynomial ℤ) (A : Finset ℕ) (E : Finset Row)
    (d : Row → ℤ) (D : ℤ → Finset ℤ) (T K : ℝ) (hT : 0 ≤ T)
    (hD : ∀ r ∈ E, d r ∈ D (value P r))
    (hK : ∀ w ∈ (rows A).image (value P), ((D w).card : ℝ) ≤ K)
    (hp : ∀ w ∈ (rows A).image (value P), ∀ j ∈ D w,
      ((E.filter (fun r => value P r = w ∧ d r = j)).card : ℝ) ≤ T) :
    (mass P A E : ℝ) ≤ K * T * (A.card : ℝ)^4 := by
  classical
  have fiber (w : ℤ) (hw : w ∈ (rows A).image (value P)) :
      ((E.filter fun r => w = value P r).card : ℝ) ≤ T * K := by
    let F := E.filter fun r => w = value P r
    have hm : ∀ r ∈ F, d r ∈ D w := by
      intro r hr
      obtain ⟨he, heq⟩ := Finset.mem_filter.mp hr
      simpa only [heq] using hD r he
    change (F.card : ℝ) ≤ T * K
    rw [Finset.card_eq_sum_card_fiberwise hm, Nat.cast_sum]
    calc
      _ ≤ ∑ _ ∈ D w, T := by
        apply Finset.sum_le_sum
        intro j hj
        have he : F.filter (fun r => d r = j) =
            E.filter (fun r => value P r = w ∧ d r = j) := by
          ext r
          simp only [F, Finset.mem_filter]
          tauto
        rw [he]
        exact hp w hw j hj
      _ ≤ T * K := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
        exact mul_le_mul_of_nonneg_left (hK w hw) hT
  have hmass : mass P A E = ∑ r ∈ rows A, (E.filter fun s => value P r = value P s).card := by
    unfold mass SparseMixedCount.count
    rw [Finset.card_filter, Finset.sum_product]
    simp only [Finset.card_filter]
  rw [hmass, Nat.cast_sum]
  calc
    _ ≤ ∑ _ ∈ rows A, T*K := Finset.sum_le_sum fun r hr => fiber _ (Finset.mem_image_of_mem _ hr)
    _ = _ := by
      simp [rows, BlueRichTriple.triples, Fintype.card_piFinset, pow_succ, mul_comm,
        mul_assoc]

end BlueRichTail

namespace BlueRichArithmetic

open Finset Taskdda5bdAux BlueRichTail BlueRichTriple

theorem row_height (P : Polynomial ℤ) (M : ℕ) (hM : 1 ≤ M)
    (A : Finset ℕ) (hA : A ⊆ Icc 1 M) (r : Row) (hr : r ∈ rows A) :
    (value P r).natAbs ≤ 4 * (lsum P).natAbs * M^P.natDegree := by
  have bound (n : ℕ) (hn : n ∈ A) : |P.eval (n : ℤ)| ≤ lsum P * (M : ℤ)^P.natDegree := by
    obtain ⟨hl,hu⟩ := mem_Icc.mp (hA hn)
    exact abs_eval_le P M hM _ ⟨by exact_mod_cast hl, by exact_mod_cast hu⟩
  obtain ⟨hu,hv⟩ := mem_product.mp hr
  have hh := Fintype.mem_piFinset.mp hu
  have h₀ := abs_le.mp (bound _ (hh 0))
  have h₁ := abs_le.mp (bound _ (hh 1))
  have h₂ := abs_le.mp (bound _ (hh 2))
  have h₃ := abs_le.mp (bound _ hv)
  have hl : 0 ≤ lsum P := sum_nonneg (fun _ _ => abs_nonneg _)
  zify
  rw [abs_of_nonneg hl]
  apply abs_le.mpr
  dsimp [value, signedValue]
  constructor <;> linarith

end BlueRichArithmetic

namespace BlueRichArithmetic

open Finset Taskdda5bdAux BlueRichTail

def reducedDefect (d k : ℤ) : ℕ := (d / (Int.gcd d k : ℤ)).natAbs

noncomputable def shortReducedRows (P : Polynomial ℤ) (A : Finset ℕ) (Q : ℕ) : Finset Row :=
  (rows A).filter (fun r => value P r ≠ 0 ∧
    reducedDefect (value Polynomial.X r) (value P r) ≤ Q)

private def candidates (k : ℤ) (Q : ℕ) : Finset ℤ :=
  ((sdiv k) ×ˢ Icc (-(Q : ℤ)) (Q : ℤ)).image (fun p => p.1 * p.2)

private theorem mem_candidates (d k : ℤ) (hk : k ≠ 0) (Q : ℕ)
    (h : reducedDefect d k ≤ Q) : d ∈ candidates k Q := by
  let g : ℤ := Int.gcd d k
  refine mem_image.mpr ⟨(g,d/g), mem_product.mpr
    ⟨mem_sdiv hk (Int.gcd_dvd_right _ _), mem_Icc.mpr ?_⟩, ?_⟩
  · have ha : |d/g| ≤ (Q : ℤ) := by
      change (d/g).natAbs ≤ Q at h
      rw [← Int.natCast_natAbs]
      exact_mod_cast h
    exact abs_le.mp ha
  · change g * (d/g) = d
    rw [mul_comm]
    exact Int.ediv_mul_cancel (Int.gcd_dvd_left _ _)

private theorem candidates_card (k : ℤ) (Q : ℕ) :
    (candidates k Q).card ≤ (sdiv k).card * (2*Q+1) := by
  apply card_image_le.trans
  rw [card_product, Int.card_Icc]
  apply Nat.mul_le_mul_left
  omega

/-- Count the contribution from nonzero labels with a short reduced linear defect. -/
theorem reduced_mass (P : Polynomial ℤ) (hP : P.natDegree = 3) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 2 ≤ M → ∀ A ⊆ Icc 1 M, ∀ Q : ℕ,
      (mass P A (shortReducedRows P A Q) : ℝ) ≤
        C * (M : ℝ)^ε * (2*Q+1) * (A.card : ℝ)^5 := by
  obtain ⟨B,hB,hjoint⟩ := SparseShiftFiber.uniform_natural P hP (ε/2) (by positivity)
  obtain ⟨K,hK,hen⟩ := uniform (4*(lsum P).natAbs) P.natDegree (ε/2) (by positivity)
  have hk0 : 0 < K := lt_of_lt_of_le zero_lt_one hK
  refine ⟨K*B, by positivity, ?_⟩
  intro M hM A hA Q
  have hM1 : 1 ≤ M := by omega
  have hm : (0 : ℝ) < M := by exact_mod_cast (by omega : 0 < M)
  let E := shortReducedRows P A Q
  have hi (r) (hr : r ∈ E) := mem_filter.mp hr
  have hk (w) (hw : w ∈ (rows A).image (value P)) :
      ((candidates w Q).card : ℝ) ≤ K * (M : ℝ)^(ε/2) * (2*Q+1) := by
    obtain ⟨r,hr,rfl⟩ := mem_image.mp hw
    have hp := hen M hM1 _ (row_height P M hM1 A hA r hr)
    have hc := candidates_card (value P r) Q
    calc
      _ ≤ ((sdiv (value P r)).card : ℝ) * (2*(Q:ℝ)+1) := by exact_mod_cast hc
      _ ≤ _ := by gcongr
  have bound := mass_of_pinned_choices P A E (value Polynomial.X) (fun w => candidates w Q)
    (B*(M:ℝ)^(ε/2)*A.card) (K*(M:ℝ)^(ε/2)*(2*Q+1)) (by positivity)
    (fun r hr => mem_candidates _ _ (hi r hr).2.1 Q (hi r hr).2.2) hk
  have hb (w : ℤ) (_ : w ∈ (rows A).image (value P)) (d : ℤ) (_ : d ∈ candidates w Q) :
      ((E.filter (fun r => value P r = w ∧ value Polynomial.X r = d)).card : ℝ) ≤
        B*(M:ℝ)^(ε/2)*A.card := by
    by_cases hw : w = 0
    · have he : E.filter (fun r => value P r = w ∧ value Polynomial.X r = d) = ∅ := by
        apply filter_eq_empty_iff.mpr
        intro r hr hh
        exact (hi r hr).2.1 (hh.1.trans hw)
      rw [he,card_empty,Nat.cast_zero]
      positivity
    · refine le_trans ?_ (hjoint M hM A hA d w hw)
      exact_mod_cast card_le_card (show E.filter (fun r => value P r = w ∧ value Polynomial.X r = d) ⊆
        (rows A).filter (fun r => value P r = w ∧ value Polynomial.X r = d) from
        fun r hr => mem_filter.mpr ⟨(hi r (mem_filter.mp hr).1).1,(mem_filter.mp hr).2⟩)
  have hpow : (M : ℝ)^(ε/2) * (M : ℝ)^(ε/2) = (M : ℝ)^ε := by
    rw [← Real.rpow_add hm]
    ring_nf
  refine (bound hb).trans_eq ?_
  rw [← hpow]
  ring


/-- The selected rows satisfy the requested exponent whenever their reduced
defect cutoff times the support size is at most the first target coefficient. -/
theorem reduced_mass_target (P : Polynomial ℤ) (hP : P.natDegree = 3)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 2 ≤ M → ∀ A ⊆ Icc 1 M, ∀ Q : ℕ,
      (Q : ℝ) * A.card ≤ (M : ℝ)^(7/8 : ℝ) →
      (mass P A (shortReducedRows P A Q) : ℝ) ≤
        C * (M : ℝ)^ε * ((M : ℝ)^(7/8 : ℝ) * (A.card : ℝ)^4 + (A.card : ℝ)^5) := by
  obtain ⟨C,hC,h⟩ := reduced_mass P hP ε hε
  refine ⟨2*C, by positivity, ?_⟩
  intro M hM A hA Q hQ
  refine (h M hM A hA Q).trans ?_
  calc
    _ = C * (M : ℝ)^ε * (2*((Q : ℝ)*A.card)*(A.card : ℝ)^4 + (A.card : ℝ)^5) := by ring
    _ ≤ C * (M : ℝ)^ε * (2*((M : ℝ)^(7/8 : ℝ))*(A.card : ℝ)^4 + (A.card : ℝ)^5) := by gcongr
    _ ≤ _ := by
      have hpos : 0 ≤ C * (M : ℝ)^ε * (A.card : ℝ)^5 := by positivity
      linarith only [hpos]

end BlueRichArithmetic
