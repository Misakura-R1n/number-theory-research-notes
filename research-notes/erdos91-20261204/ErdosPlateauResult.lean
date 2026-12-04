import Plateau
import GridSavings
import GridConfiguration
import GridAsymptotic

open Filter
open scoped Classical

namespace DistanceConfigurations

theorem minimum_margin {n : ℕ} (hn : 90000 ≤ n) : 2 * minimum (n+1) + 4 < n := by
  let m := Nat.sqrt n + 1
  obtain ⟨A,hA,hcount⟩ := GridConfiguration.exists_points_le_squareSums m (n+1)
    (GridAsymptotic.grid_capacity n)
  have hm : minimum (n+1) ≤ (GridConfiguration.squareSums m).card :=
    (minimum_le hA).trans hcount
  have hb := GridSavings.image_card_bound m
  change (GridConfiguration.squareSums m).card + (m / 12)^2 ≤ m * (m+1)/2 at hb
  apply GridAsymptotic.distance_margin hn
  change 2 * minimum (n+1) + 2 * (m/12)^2 ≤ m * (m+1)
  omega

theorem explicit_plateau {n : ℕ} (hn : 90000 ≤ n) (hflat : minimum n = minimum (n+1)) :
    ∃ A B : Finset Plane, Optimal A n ∧ Optimal B n ∧ ¬ Similar A B :=
  nonsimilar_at_plateau n hflat (minimum_margin hn)

theorem exists_plateau_in_block {N : ℕ} (hN : 90000 ≤ N) :
    ∃ n : ℕ, N ≤ n ∧ n < 2*N ∧ minimum n = minimum (n+1) := by
  have hm := minimum_margin (n := 2*N) (by omega)
  have hmono := minimum_mono (show 2*N ≤ 2*N+1 by omega)
  by_contra! hh
  have hs (j : ℕ) (hj : j ≤ N) : j ≤ minimum (N+j) := by
    induction j with
    | zero => omega
    | succ j ih =>
      have hne := hh (N+j) (by omega) (by omega)
      have hle := minimum_mono (show N+j ≤ (N+j)+1 by omega)
      have hprev := ih (by omega)
      change j + 1 ≤ minimum ((N+j)+1)
      omega
  have hc := hs N (by omega)
  rw [← two_mul] at hc
  omega

theorem nonsimilar_in_block {N : ℕ} (hN : 90000 ≤ N) :
    ∃ n : ℕ, N ≤ n ∧ n < 2*N ∧
      ∃ A B : Finset Plane, Optimal A n ∧ Optimal B n ∧ ¬ Similar A B := by
  obtain ⟨n,hlo,hhi,hflat⟩ := exists_plateau_in_block hN
  exact ⟨n,hlo,hhi,explicit_plateau (hN.trans hlo) hflat⟩

theorem frequently_nonsimilar :
    ∃ᶠ n : ℕ in atTop, ∃ A B : Finset Plane, Optimal A n ∧ Optimal B n ∧ ¬ Similar A B := by
  apply Filter.frequently_atTop.2
  intro N
  obtain ⟨n,hlo,_,hgood⟩ := nonsimilar_in_block (N := max N 90000) (le_max_right _ _)
  exact ⟨n,(le_max_left _ _).trans hlo,hgood⟩

end DistanceConfigurations
