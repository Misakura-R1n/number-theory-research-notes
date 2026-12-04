import P647Reduction

namespace P647Wheel
open P647Reduction

private theorem mirror_obstruction {n d j : ℕ} (hg : Good n)
    (hj : 0 < j) (hd : d ∣ n-j) (hs : d^2 < n-j)
    (hc : j+2 < 2*d.divisors.card) : False := by
  have hlt : j < n := by omega
  have h1 := (good_iff_offsets (by omega : 0 < n)).mp hg j hj hlt.le
  have h2 := twice_divisors_le_of_square_lt hd hs
  omega

private theorem divisor_obstruction {n d j : ℕ} (hg : Good n)
    (hj : 0 < j) (hjn : j < n) (hd : d ∣ n-j)
    (hc : j+2 < d.divisors.card) : False := by
  have h1 := (good_iff_offsets (by omega : 0 < n)).mp hg j hj hjn.le
  have h2 := Finset.card_le_card (Nat.divisors_subset_of_dvd (by omega : n-j ≠ 0) hd)
  omega

private theorem lift_24_3 {n : ℕ} (_hn : 24 < n) (hg : Good n) (hm : 24 ∣ n) : 72 ∣ n := by
  obtain ⟨k, hk⟩ := hm
  have hbound := Nat.mod_lt k (by decide : 0 < 3)
  have hsplit := Nat.mod_add_div k 3
  have hr : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
  rcases hr with hr | hr | hr
  · exact ⟨k/3, by omega⟩
  · have hd : 18 ∣ n-6 := by
      refine ⟨4 * (k/3) + 1, ?_⟩
      omega
    exfalso
    by_cases hs : 324 < n-6
    · exact mirror_obstruction hg (j := 6) (by decide) hd (by simpa using hs) (by decide)
    · have he : n = 96 ∨ n = 168 ∨ n = 240 ∨ n = 312 := by omega
      rcases he with h | h | h | h
      · rw [h] at hg
        exact divisor_obstruction hg (d := 90) (j := 6) (by decide) (by decide) (by decide) (by decide)
      · rw [h] at hg
        exact divisor_obstruction hg (d := 160) (j := 8) (by decide) (by decide) (by decide) (by decide)
      · rw [h] at hg
        exact divisor_obstruction hg (d := 234) (j := 6) (by decide) (by decide) (by decide) (by decide)
      · rw [h] at hg
        exact divisor_obstruction hg (d := 154) (j := 4) (by decide) (by decide) (by decide) (by decide)
  · have hd : 9 ∣ n-3 := by
      refine ⟨8 * (k/3) + 5, ?_⟩
      omega
    exfalso
    by_cases hs : 81 < n-3
    · exact mirror_obstruction hg (j := 3) (by decide) hd (by simpa using hs) (by decide)
    · have he : n = 48 := by omega
      rw [he] at hg
      exact divisor_obstruction hg (d := 45) (j := 3) (by decide) (by decide) (by decide) (by decide)

private theorem lift_72_5 {n : ℕ} (_hn : 24 < n) (hg : Good n) (hm : 72 ∣ n) : 360 ∣ n := by
  obtain ⟨k, hk⟩ := hm
  have hbound := Nat.mod_lt k (by decide : 0 < 5)
  have hsplit := Nat.mod_add_div k 5
  have hr : k % 5 = 0 ∨ k % 5 = 1 ∨ k % 5 = 2 ∨ k % 5 = 3 ∨ k % 5 = 4 := by omega
  rcases hr with hr | hr | hr | hr | hr
  · exact ⟨k/5, by omega⟩
  · have hd : 10 ∣ n-2 := by
      refine ⟨36 * (k/5) + 7, ?_⟩
      omega
    exfalso
    by_cases hs : 100 < n-2
    · exact mirror_obstruction hg (j := 2) (by decide) hd (by simpa using hs) (by decide)
    · have he : n = 72 := by omega
      rw [he] at hg
      exact divisor_obstruction hg (d := 70) (j := 2) (by decide) (by decide) (by decide) (by decide)
  · have hd : 10 ∣ n-4 := by
      refine ⟨36 * (k/5) + 14, ?_⟩
      omega
    exfalso
    by_cases hs : 100 < n-4
    · exact mirror_obstruction hg (j := 4) (by decide) hd (by simpa using hs) (by decide)
    · omega
  · have hd : 5 ∣ n-1 := by
      refine ⟨72 * (k/5) + 43, ?_⟩
      omega
    exfalso
    by_cases hs : 25 < n-1
    · exact mirror_obstruction hg (j := 1) (by decide) hd (by simpa using hs) (by decide)
    · omega
  · have hd : 15 ∣ n-3 := by
      refine ⟨24 * (k/5) + 19, ?_⟩
      omega
    exfalso
    by_cases hs : 225 < n-3
    · exact mirror_obstruction hg (j := 3) (by decide) hd (by simpa using hs) (by decide)
    · omega

private theorem lift_360_7 {n : ℕ} (_hn : 24 < n) (hg : Good n) (hm : 360 ∣ n) : 2520 ∣ n := by
  obtain ⟨k, hk⟩ := hm
  have hbound := Nat.mod_lt k (by decide : 0 < 7)
  have hsplit := Nat.mod_add_div k 7
  have hr : k % 7 = 0 ∨ k % 7 = 1 ∨ k % 7 = 2 ∨ k % 7 = 3 ∨ k % 7 = 4 ∨ k % 7 = 5 ∨ k % 7 = 6 := by omega
  rcases hr with hr | hr | hr | hr | hr | hr | hr
  · exact ⟨k/7, by omega⟩
  · have hd : 21 ∣ n-3 := by
      refine ⟨120 * (k/7) + 17, ?_⟩
      omega
    exfalso
    by_cases hs : 441 < n-3
    · exact mirror_obstruction hg (j := 3) (by decide) hd (by simpa using hs) (by decide)
    · have he : n = 360 := by omega
      rw [he] at hg
      exact divisor_obstruction hg (d := 352) (j := 8) (by decide) (by decide) (by decide) (by decide)
  · have hd : 42 ∣ n-6 := by
      refine ⟨60 * (k/7) + 17, ?_⟩
      omega
    exfalso
    by_cases hs : 1764 < n-6
    · exact mirror_obstruction hg (j := 6) (by decide) hd (by simpa using hs) (by decide)
    · have he : n = 720 := by omega
      rw [he] at hg
      exact divisor_obstruction hg (d := 714) (j := 6) (by decide) (by decide) (by decide) (by decide)
  · have hd : 14 ∣ n-2 := by
      refine ⟨180 * (k/7) + 77, ?_⟩
      omega
    exfalso
    by_cases hs : 196 < n-2
    · exact mirror_obstruction hg (j := 2) (by decide) hd (by simpa using hs) (by decide)
    · omega
  · have hd : 35 ∣ n-5 := by
      refine ⟨72 * (k/7) + 41, ?_⟩
      omega
    exfalso
    by_cases hs : 1225 < n-5
    · exact mirror_obstruction hg (j := 5) (by decide) hd (by simpa using hs) (by decide)
    · omega
  · have hd : 7 ∣ n-1 := by
      refine ⟨360 * (k/7) + 257, ?_⟩
      omega
    exfalso
    by_cases hs : 49 < n-1
    · exact mirror_obstruction hg (j := 1) (by decide) hd (by simpa using hs) (by decide)
    · omega
  · have hd : 14 ∣ n-4 := by
      refine ⟨180 * (k/7) + 154, ?_⟩
      omega
    exfalso
    by_cases hs : 196 < n-4
    · exact mirror_obstruction hg (j := 4) (by decide) hd (by simpa using hs) (by decide)
    · omega

private theorem lift_2520_11 {n : ℕ} (_hn : 24 < n) (hg : Good n) (hm : 2520 ∣ n) : 27720 ∣ n := by
  obtain ⟨k, hk⟩ := hm
  have hbound := Nat.mod_lt k (by decide : 0 < 11)
  have hsplit := Nat.mod_add_div k 11
  have hr : k % 11 = 0 ∨ k % 11 = 1 ∨ k % 11 = 2 ∨ k % 11 = 3 ∨ k % 11 = 4 ∨ k % 11 = 5 ∨ k % 11 = 6 ∨ k % 11 = 7 ∨ k % 11 = 8 ∨ k % 11 = 9 ∨ k % 11 = 10 := by omega
  rcases hr with hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr
  · exact ⟨k/11, by omega⟩
  · have hd : 11 ∣ n-1 := by
      refine ⟨2520 * (k/11) + 229, ?_⟩
      omega
    exfalso
    by_cases hs : 121 < n-1
    · exact mirror_obstruction hg (j := 1) (by decide) hd (by simpa using hs) (by decide)
    · omega
  · have hd : 22 ∣ n-2 := by
      refine ⟨1260 * (k/11) + 229, ?_⟩
      omega
    exfalso
    by_cases hs : 484 < n-2
    · exact mirror_obstruction hg (j := 2) (by decide) hd (by simpa using hs) (by decide)
    · omega
  · have hd : 33 ∣ n-3 := by
      refine ⟨840 * (k/11) + 229, ?_⟩
      omega
    exfalso
    by_cases hs : 1089 < n-3
    · exact mirror_obstruction hg (j := 3) (by decide) hd (by simpa using hs) (by decide)
    · omega
  · have hd : 22 ∣ n-4 := by
      refine ⟨1260 * (k/11) + 458, ?_⟩
      omega
    exfalso
    by_cases hs : 484 < n-4
    · exact mirror_obstruction hg (j := 4) (by decide) hd (by simpa using hs) (by decide)
    · omega
  · have hd : 55 ∣ n-5 := by
      refine ⟨504 * (k/11) + 229, ?_⟩
      omega
    exfalso
    by_cases hs : 3025 < n-5
    · exact mirror_obstruction hg (j := 5) (by decide) hd (by simpa using hs) (by decide)
    · omega
  · have hd : 66 ∣ n-6 := by
      refine ⟨420 * (k/11) + 229, ?_⟩
      omega
    exfalso
    by_cases hs : 4356 < n-6
    · exact mirror_obstruction hg (j := 6) (by decide) hd (by simpa using hs) (by decide)
    · omega
  · have hd : 198 ∣ n-18 := by
      refine ⟨140 * (k/11) + 89, ?_⟩
      omega
    exfalso
    by_cases hs : 39204 < n-18
    · exact mirror_obstruction hg (j := 18) (by decide) hd (by simpa using hs) (by decide)
    · have he : n = 17640 := by omega
      rw [he] at hg
      exact divisor_obstruction hg (d := 608) (j := 8) (by decide) (by decide) (by decide) (by decide)
  · have hd : 44 ∣ n-8 := by
      refine ⟨630 * (k/11) + 458, ?_⟩
      omega
    exfalso
    by_cases hs : 1936 < n-8
    · exact mirror_obstruction hg (j := 8) (by decide) hd (by simpa using hs) (by decide)
    · omega
  · have hd : 99 ∣ n-9 := by
      refine ⟨280 * (k/11) + 229, ?_⟩
      omega
    exfalso
    by_cases hs : 9801 < n-9
    · exact mirror_obstruction hg (j := 9) (by decide) hd (by simpa using hs) (by decide)
    · omega
  · have hd : 110 ∣ n-10 := by
      refine ⟨252 * (k/11) + 229, ?_⟩
      omega
    exfalso
    by_cases hs : 12100 < n-10
    · exact mirror_obstruction hg (j := 10) (by decide) hd (by simpa using hs) (by decide)
    · omega

private theorem lift_27720_13 {n : ℕ} (_hn : 24 < n) (hg : Good n) (hm : 27720 ∣ n) : 360360 ∣ n := by
  obtain ⟨k, hk⟩ := hm
  have hbound := Nat.mod_lt k (by decide : 0 < 13)
  have hsplit := Nat.mod_add_div k 13
  have hr : k % 13 = 0 ∨ k % 13 = 1 ∨ k % 13 = 2 ∨ k % 13 = 3 ∨ k % 13 = 4 ∨ k % 13 = 5 ∨ k % 13 = 6 ∨ k % 13 = 7 ∨ k % 13 = 8 ∨ k % 13 = 9 ∨ k % 13 = 10 ∨ k % 13 = 11 ∨ k % 13 = 12 := by omega
  rcases hr with hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr
  · exact ⟨k/13, by omega⟩
  · have hd : 26 ∣ n-4 := by
      refine ⟨13860 * (k/13) + 1066, ?_⟩
      omega
    exfalso
    by_cases hs : 676 < n-4
    · exact mirror_obstruction hg (j := 4) (by decide) hd (by simpa using hs) (by decide)
    · omega
  · have hd : 52 ∣ n-8 := by
      refine ⟨6930 * (k/13) + 1066, ?_⟩
      omega
    exfalso
    by_cases hs : 2704 < n-8
    · exact mirror_obstruction hg (j := 8) (by decide) hd (by simpa using hs) (by decide)
    · omega
  · have hd : 78 ∣ n-12 := by
      refine ⟨4620 * (k/13) + 1066, ?_⟩
      omega
    exfalso
    by_cases hs : 6084 < n-12
    · exact mirror_obstruction hg (j := 12) (by decide) hd (by simpa using hs) (by decide)
    · omega
  · have hd : 39 ∣ n-3 := by
      refine ⟨9240 * (k/13) + 2843, ?_⟩
      omega
    exfalso
    by_cases hs : 1521 < n-3
    · exact mirror_obstruction hg (j := 3) (by decide) hd (by simpa using hs) (by decide)
    · omega
  · have hd : 260 ∣ n-20 := by
      refine ⟨1386 * (k/13) + 533, ?_⟩
      omega
    exfalso
    by_cases hs : 67600 < n-20
    · exact mirror_obstruction hg (j := 20) (by decide) hd (by simpa using hs) (by decide)
    · omega
  · have hd : 312 ∣ n-24 := by
      refine ⟨1155 * (k/13) + 533, ?_⟩
      omega
    exfalso
    by_cases hs : 97344 < n-24
    · exact mirror_obstruction hg (j := 24) (by decide) hd (by simpa using hs) (by decide)
    · omega
  · have hd : 26 ∣ n-2 := by
      refine ⟨13860 * (k/13) + 7463, ?_⟩
      omega
    exfalso
    by_cases hs : 676 < n-2
    · exact mirror_obstruction hg (j := 2) (by decide) hd (by simpa using hs) (by decide)
    · omega
  · have hd : 78 ∣ n-6 := by
      refine ⟨4620 * (k/13) + 2843, ?_⟩
      omega
    exfalso
    by_cases hs : 6084 < n-6
    · exact mirror_obstruction hg (j := 6) (by decide) hd (by simpa using hs) (by decide)
    · omega
  · have hd : 130 ∣ n-10 := by
      refine ⟨2772 * (k/13) + 1919, ?_⟩
      omega
    exfalso
    by_cases hs : 16900 < n-10
    · exact mirror_obstruction hg (j := 10) (by decide) hd (by simpa using hs) (by decide)
    · omega
  · have hd : 13 ∣ n-1 := by
      refine ⟨27720 * (k/13) + 21323, ?_⟩
      omega
    exfalso
    by_cases hs : 169 < n-1
    · exact mirror_obstruction hg (j := 1) (by decide) hd (by simpa using hs) (by decide)
    · omega
  · have hd : 65 ∣ n-5 := by
      refine ⟨5544 * (k/13) + 4691, ?_⟩
      omega
    exfalso
    by_cases hs : 4225 < n-5
    · exact mirror_obstruction hg (j := 5) (by decide) hd (by simpa using hs) (by decide)
    · omega
  · have hd : 117 ∣ n-9 := by
      refine ⟨3080 * (k/13) + 2843, ?_⟩
      omega
    exfalso
    by_cases hs : 13689 < n-9
    · exact mirror_obstruction hg (j := 9) (by decide) hd (by simpa using hs) (by decide)
    · omega

theorem necessary_modulus {n : ℕ} (hn : 24 < n) (hg : Good n) : 360360 ∣ n := by
  have h0 := twentyfour_dvd_of_good hn hg
  have h1 := lift_24_3 hn hg h0
  have h2 := lift_72_5 hn hg h1
  have h3 := lift_360_7 hn hg h2
  have h4 := lift_2520_11 hn hg h3
  have h5 := lift_27720_13 hn hg h4
  exact h5

end P647Wheel
