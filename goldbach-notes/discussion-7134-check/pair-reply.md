@yanshiqwq 你问到的 `PairBound` 有一处会直接影响证明：你贴出的 `singularSeries` 把 2 也乘进去了。在 Lean 的实数里，$1/0=0$。所以对**每个正偶数** $h$，你写的乘积都等于 0。取 $h=2$，对每个 $N\ge5$，素数对 $(3,5)$ 都贡献 1，即使额外要求 $p+h\le N$ 也一样。因而加上“充分大的 $N$”仍无法让这个版本的上界成立。

在仓库的 `namespace Goldbach` 中，打开 `Linnik` 后，原始定义逐字为：

~~~lean
def PairBound (C : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ h : ℕ, 0 < h → h < N → Even h →
    (jtPairs N h : ℝ) ≤ (C + ε) * C₂ * (N : ℝ) / (Real.log N)^2 * shiftFactor h
~~~

这里有三点可直接用于改接口。

- `shiftFactor h` 只乘 `h.primeFactors.filter (2 < ·)`。$h=2$ 时它是空积，值为 1。
- `jtPairs N h` 在 $1\le p\le N$ 内同时检查 $p$ 与 $p+h$ 是素数，以及 $p+h\le N$。因此两枚素数都落在截止点内。
- `C₂` 是另外乘上的孪生素数常数。源码有 `example : JTPairBound = PairBound C₁ := rfl`，其中 `C₁ = 67814 / 10000`。$N$ 没有偶性要求，$h$ 有 $0<h<N$ 和偶性要求。这个等式确认两种陈述完全一致；上界筛的证明仍需另行提供。[量词与定义等式](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/595d7f5cf833664c7409216448cb086ade6e5e0d/lean/Conjectures/Cuts/Taskd7633dd858178f9bdbc49612.lean#L1863-L1867) · [常数、乘积与计数](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/595d7f5cf833664c7409216448cb086ade6e5e0d/lean/Conjectures/Cuts/Taskd7633dd858178f9bdbc49612.lean#L1617-L1631)

下面是反例的独立文件。已在锁定版 Lean 4.36.0 编译，`#print axioms` 只有三条标准公理。

<details><summary>完整 Lean 反例</summary>

```lean
import Mathlib

namespace Discussion7134Pair

noncomputable def postedFactor (h : ℕ) : ℝ :=
  ∏ p ∈ h.primeFactors, ((p : ℝ) - 1) / ((p : ℝ) - 2)

theorem postedFactor_zero {h : ℕ} (hh : 0 < h) (he : Even h) :
    postedFactor h = 0 := by
  unfold postedFactor
  apply Finset.prod_eq_zero (i := 2)
  · exact Nat.mem_primeFactors.mpr ⟨Nat.prime_two, even_iff_two_dvd.mp he, hh.ne'⟩
  · norm_num

-- Even with both primes clipped at N, the proposed upper bound fails for every N ≥ 5.
theorem pair_contradiction (C : ℝ) {N : ℕ} (hN : 5 ≤ N) :
    ¬ ((((Finset.Icc 1 N).filter (fun p : ℕ =>
      p.Prime ∧ (p+2).Prime ∧ p+2 ≤ N)).card : ℝ) ≤
        C * postedFactor 2 * N / (Real.log N)^2) := by
  have hm : 3 ∈ (Finset.Icc 1 N).filter (fun p : ℕ =>
      p.Prime ∧ (p+2).Prime ∧ p+2 ≤ N) := by
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by decide, by omega⟩,
      by decide, by decide, hN⟩
  have hp := Finset.card_pos.mpr ⟨3, hm⟩
  rw [postedFactor_zero (by decide) (by decide), mul_zero, zero_mul, zero_div]
  exact not_le.mpr (by exact_mod_cast hp)

end Discussion7134Pair

#print axioms Discussion7134Pair.pair_contradiction
```

</details>
