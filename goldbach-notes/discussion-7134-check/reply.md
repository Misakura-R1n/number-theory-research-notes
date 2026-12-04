@PrussianBlueCN 我按你贴出的三个定义，在 Lean 4.36.0 中证明了 `¬ LemmaAInput`。反例已经满足新加的 `q ≤ x` 和 `χ.IsPrimitive`，并且给出了一条可以接在加权前缀估计之后的替代引理。

**反例只用到奇偶性。** 取模数 $q=1$ 和主特征 $\chi=1$。这个特征是本原的。取整数 $m\ge2$，令 $x=h=2m$。按代码里的 `Finset.Icc`，`twistedPrimeCount` 数的是 $[2m,4m]$ 中的素数，每个贡献 $1$。这段区间恰有 $m$ 个奇数，所有素数都在其中，所以计数至多为 $m$。另一方面，`twistedMainTerm` 恰为 $2m$。因此

$$\left|\mathrm{twistedPrimeCount}-\mathrm{twistedMainTerm}\right|\ge m=x/2.$$

对任何固定 $C>0$，都有 $C\sqrt{x}(\log x)^3=o(x)$，矛盾。两个端点都是大于 2 的偶数，所以把原来的 `Icc` 改为左开右闭，反例依然成立。这里用不到素数定理或 GRH。

**可直接复用的修正。** 如果下游需要线性的主项，可以把素数项改为 $\chi(p)\log p$。定义 $\Theta_\chi(t)=\sum_{p\le t}\chi(p)\log p$，取 $d=1$ 对应主特征、$d=0$ 对应非主特征。下面的 `theta_window_of_prefix` 已证明：若在 $t=x,x+h$ 两个端点都有 $|\Theta_\chi(t)-dt|\le K\sqrt t\log^2t$，则对 $x\ge2$、$0\le h\le x$ 有

$$\left|\sum_{x<p\le x+h}\chi(p)\log p-dh\right|\le9K\sqrt x\log^2x.$$

这里代码用 `Ioc ⌊x⌋₊ ⌊x+h⌋₊`，恰好对应 $(x,x+h]$。常数 9 来自两端相减、$\sqrt{x+h}\le2\sqrt{x}$ 以及 $\log(x+h)\le2\log x$。两个端点估计是这个引理的明确假设，仍须由解析模块给出。如果下游必须保留每个素数权重为 1，主特征的自然主项应换成 $\int_x^{x+h}dt/\log t$，权重转换可走 Abel 分部求和。

**本地复核**　`lake env lean UnweightedPrimeWindow.lean` 退出码 0，`not_lemmaAInput` 与 `theta_window_of_prefix` 的 `#print axioms` 都只有 `[propext, Classical.choice, Quot.sound]`。文件只需 `import Mathlib`。

<details><summary>完整可编译的 Lean 文件（反例及加权修正）</summary>

```lean
import Mathlib

/-! Checks the revised character-sum interface in goldbach-proofs discussion
7134, comment 20056572. The three definitions below follow the posted code,
including its closed integer interval. -/

namespace Discussion7134

open Filter

noncomputable def twistedPrimeCount (q : ℕ) [NeZero q]
    (χ : DirichletCharacter ℂ q) (x h : ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc (Nat.floor x) (Nat.floor (x + h)),
    if Nat.Prime n then χ (n : ZMod q) else 0

noncomputable def twistedMainTerm (q : ℕ) [NeZero q]
    (χ : DirichletCharacter ℂ q) (h : ℝ) : ℂ :=
  ((Nat.totient q : ℂ))⁻¹ * (∑ a : (ZMod q)ˣ, χ (a : ZMod q)) * (h : ℂ)

def LemmaAInput : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (x h : ℝ),
    2 ≤ x → 0 < h → h ≤ x → (q : ℝ) ≤ x → χ.IsPrimitive →
      ‖twistedPrimeCount q χ x h - twistedMainTerm q χ h‖ ≤ C * Real.sqrt x * (Real.log x)^3

private theorem card_primes_le {m : ℕ} (hm : 2 ≤ m) :
    ((Finset.Icc (2*m) (4*m)).filter Nat.Prime).card ≤ m := by
  let s := (Finset.Icc (2*m) (4*m)).filter Nat.Prime
  have bounds {p : ℕ} (hp : p ∈ s) : 2*m ≤ p ∧ p ≤ 4*m ∧ p % 2 = 1 := by
    obtain ⟨hI, hp'⟩ := Finset.mem_filter.mp hp
    obtain ⟨hl, hu⟩ := Finset.mem_Icc.mp hI
    obtain ⟨k, hk⟩ := hp'.odd_of_ne_two (by omega)
    exact ⟨hl, hu, by omega⟩
  have hc : s.card ≤ (Finset.range m).card := by
    apply Finset.card_le_card_of_injOn (fun p : ℕ => p / 2 - m)
    · intro p hp
      have := bounds hp
      apply Finset.mem_range.mpr
      change p / 2 - m < m
      omega
    · intro p hp r hr he
      have := bounds hp
      have := bounds hr
      change p / 2 - m = r / 2 - m at he
      omega
  simpa [s] using hc

theorem discrepancy_at_even {m : ℕ} (hm : 2 ≤ m) :
    (m : ℝ) ≤ ‖twistedPrimeCount 1 1 (2*m) (2*m) - twistedMainTerm 1 1 (2*m)‖ := by
  have hf : ⌊(2*(m:ℝ))⌋₊ = 2*m := by exact_mod_cast Nat.floor_natCast (2*m)
  have hf' : ⌊(2*(m:ℝ) + 2*m)⌋₊ = 4*m := by
    rw [show 2*(m:ℝ) + 2*m = ((4*m : ℕ) : ℝ) by push_cast; ring, Nat.floor_natCast]
  have hchar (z : ZMod 1) : (1 : DirichletCharacter ℂ 1) z = 1 := by
    rw [Subsingleton.elim z 1, map_one]
  have hcount : twistedPrimeCount 1 1 (2*m) (2*m) =
      ((((Finset.Icc (2*m) (4*m)).filter Nat.Prime).card : ℕ) : ℂ) := by
    simp [twistedPrimeCount, hf, hf', hchar]
  have hmain : twistedMainTerm 1 1 (2*(m:ℝ)) = ((2*(m:ℝ)):ℂ) := by
    simp [twistedMainTerm, hchar]
  have hc : ((((Finset.Icc (2*m) (4*m)).filter Nat.Prime).card : ℕ) : ℝ) ≤ m :=
    by exact_mod_cast card_primes_le hm
  rw [hcount, hmain]
  let n := ((Finset.Icc (2*m) (4*m)).filter Nat.Prime).card
  have heq : (n:ℂ) - 2 * ((m:ℝ):ℂ) = (((n:ℝ) - 2 * (m:ℝ) : ℝ) : ℂ) := by push_cast; ring
  change (m:ℝ) ≤ ‖(n:ℂ) - 2 * ((m:ℝ):ℂ)‖
  change (n:ℝ) ≤ m at hc
  rw [heq,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith)]
  linarith

theorem not_lemmaAInput : ¬ LemmaAInput := by
  rintro ⟨C, hC, h⟩
  have hsmall := (isLittleO_log_rpow_rpow_atTop 3 (show (0:ℝ) < 1/2 by norm_num)).bound
    (show 0 < (4*C)⁻¹ by positivity)
  obtain ⟨b, hb⟩ := eventually_atTop.1 hsmall
  obtain ⟨m, hm⟩ := exists_nat_gt (max b 2)
  have hm2 : 2 ≤ m := by exact_mod_cast (le_max_right b 2 |>.trans hm.le)
  let x : ℝ := 2*m
  have hx : 2 ≤ x := by dsimp [x]; exact_mod_cast (show 2 ≤ 2*m by omega)
  have hbx : b ≤ x := by dsimp [x]; linarith [le_max_left b 2, (Nat.cast_nonneg m : 0 ≤ (m:ℝ))]
  have hlog := Real.log_nonneg (show 1 ≤ x by linarith)
  have hs := hb x hbx
  change ‖Real.log x ^ (3:ℝ)‖ ≤ (4*C)⁻¹ * ‖x ^ (1/2:ℝ)‖ at hs
  rw [Real.rpow_ofNat (Real.log x) 3, ← Real.sqrt_eq_rpow,
      Real.norm_of_nonneg (pow_nonneg hlog _), Real.norm_of_nonneg (Real.sqrt_nonneg _)] at hs
  have herr := h 1 1 x x hx (by linarith) le_rfl (by norm_num; linarith)
    DirichletCharacter.isPrimitive_one_level_one
  have hd := (discrepancy_at_even hm2).trans herr
  have hscale := mul_le_mul_of_nonneg_left hs (show 0 ≤ C * Real.sqrt x by positivity)
  have heq : C * Real.sqrt x * ((4*C)⁻¹ * Real.sqrt x) = x/4 := by
    field_simp [ne_of_gt hC]
    nlinarith [Real.sq_sqrt (show 0 ≤ x by linarith)]
  rw [heq] at hscale
  have := hd.trans hscale
  dsimp [x] at this
  linarith

/-! A replacement for the interval conversion. The hypothesis is a bound on
two endpoints of the log-weighted twisted prime sum. -/

noncomputable def thetaTerm {q : ℕ} (χ : DirichletCharacter ℂ q) (n : ℕ) : ℂ :=
  if n.Prime then χ (n : ZMod q) * (Real.log n : ℂ) else 0

noncomputable def thetaPrefix {q : ℕ} (χ : DirichletCharacter ℂ q) (t : ℝ) : ℂ :=
  ∑ n ∈ Finset.range (⌊t⌋₊ + 1), thetaTerm χ n

theorem theta_window_of_prefix {q : ℕ} (χ : DirichletCharacter ℂ q)
    {x h K : ℝ} {d : ℂ} (hx : 2 ≤ x) (hh : 0 ≤ h) (hhx : h ≤ x) (hK : 0 ≤ K)
    (hleft : ‖thetaPrefix χ x - d * (x : ℂ)‖ ≤ K * Real.sqrt x * (Real.log x)^2)
    (hright : ‖thetaPrefix χ (x+h) - d * ((x+h : ℝ) : ℂ)‖ ≤
      K * Real.sqrt (x+h) * (Real.log (x+h))^2) :
    ‖(∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊x+h⌋₊, thetaTerm χ n) - d * (h : ℂ)‖ ≤
      9 * K * Real.sqrt x * (Real.log x)^2 := by
  have hfl := Nat.floor_mono (show x ≤ x+h by linarith)
  have hs : Finset.Ioc ⌊x⌋₊ ⌊x+h⌋₊ = Finset.Ico (⌊x⌋₊ + 1) (⌊x+h⌋₊ + 1) := by
    ext n
    simp only [Finset.mem_Ioc, Finset.mem_Ico]
    omega
  have hid : (∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊x+h⌋₊, thetaTerm χ n) - d * (h : ℂ) =
      (thetaPrefix χ (x+h) - d * ((x+h : ℝ) : ℂ)) - (thetaPrefix χ x - d * (x : ℂ)) := by
    rw [hs, Finset.sum_Ico_eq_sub _ (by omega)]
    unfold thetaPrefix
    push_cast
    ring
  have hlx : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
  have hlog : Real.log (x+h) ≤ 2 * Real.log x := by
    have hb : x+h ≤ x*x := by nlinarith
    calc
      Real.log (x+h) ≤ Real.log (x*x) := Real.log_le_log (by linarith) hb
      _ = 2 * Real.log x := by rw [Real.log_mul (by linarith) (by linarith)]; ring
  have hsqrt : Real.sqrt (x+h) ≤ 2 * Real.sqrt x := by
    have hx0 : 0 ≤ x := by linarith
    apply (Real.sqrt_le_iff).2
    exact ⟨by positivity, by nlinarith [Real.sq_sqrt hx0]⟩
  have hb : K * Real.sqrt (x+h) * (Real.log (x+h))^2 ≤
      K * (2 * Real.sqrt x) * (2 * Real.log x)^2 := by
    have hlog0 : 0 ≤ Real.log (x+h) := Real.log_nonneg (by linarith)
    gcongr
  rw [hid]
  calc
    _ ≤ _ := norm_sub_le _ _
    _ ≤ _ := add_le_add (hright.trans hb) hleft
    _ = _ := by ring

end Discussion7134

#print axioms Discussion7134.not_lemmaAInput
#print axioms Discussion7134.theta_window_of_prefix
```

</details>