import Mathlib

namespace GridAsymptotic

theorem grid_capacity (n : ℕ) :
    n + 1 ≤ (Nat.sqrt n + 1)^2 :=
  Nat.lt_succ_sqrt' n

theorem distance_margin {n d : ℕ} (hn : 90000 ≤ n)
    (hd : 2 * d + 2 * ((Nat.sqrt n + 1) / 12)^2 ≤
      (Nat.sqrt n + 1) * ((Nat.sqrt n + 1) + 1)) :
    2 * d + 4 < n := by
  let s := Nat.sqrt n
  let k := (s + 1) / 12
  have hs : 300 ≤ s := Nat.le_sqrt'.mpr (by norm_num; exact hn)
  have hk : 25 ≤ k := by dsimp [k]; omega
  have hstep : s + 1 < 12 * (k + 1) := by dsimp [k]; omega
  have hk2 : 25 * k ≤ k * k := Nat.mul_le_mul_right k hk
  have hgap : 3 * s + 6 < 2 * k^2 := by nlinarith only [hk, hstep, hk2]
  have hs2 : s^2 ≤ n := Nat.sqrt_le' n
  change 2 * d + 2 * k^2 ≤ (s + 1) * ((s + 1) + 1) at hd
  nlinarith only [hs2, hgap, hd]

end GridAsymptotic
