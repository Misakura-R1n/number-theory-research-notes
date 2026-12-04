import P647Wheel

namespace P647Interval
open P647Reduction P647Wheel

private structure Witness where
  divisor : ℕ
  count : ℕ
  count_le : count ≤ divisor.divisors.card

private def test (n : ℕ) (w : Witness) : Bool :=
  let j := n % w.divisor
  decide (0 < j ∧ j + 2 < 2*w.count ∧ w.divisor^2 < n-j)

private theorem test_sound {n : ℕ} {w : Witness} (h : test n w = true) : ¬ Good n := by
  intro hg
  have hh : 0 < n % w.divisor ∧ n % w.divisor + 2 < 2*w.count ∧
      w.divisor^2 < n - n % w.divisor := of_decide_eq_true h
  obtain ⟨hj, hc, hs⟩ := hh
  have he := Nat.mod_add_div n w.divisor
  have hd : w.divisor ∣ n - n % w.divisor := ⟨n/w.divisor, by omega⟩
  have h1 := twice_divisors_le_of_square_lt hd hs
  have h2 := (good_iff_offsets (by omega : 0<n)).mp hg (n % w.divisor) hj (by omega)
  have h3 := w.count_le
  omega

private def run (t : ℕ) : List Witness → Bool
  | [] => true
  | w :: ws => test (360360*t) w && run (t+1) ws

private theorem run_sound {t k : ℕ} {ws : List Witness} (h : run t ws = true)
    (hk : k < ws.length) : ¬ Good (360360*(t+k)) := by
  induction ws generalizing t k with
  | nil => simp at hk
  | cons w ws ih =>
    obtain ⟨hw, hws⟩ := Bool.and_eq_true_iff.mp h
    cases k with
    | zero => simpa using test_sound hw
    | succ k =>
      have hl : k < ws.length := by simpa using hk
      simpa only [show t + (k+1) = t+1+k by omega] using ih hws hl

private def numEntries : List (List Witness) → ℕ
  | [] => 0
  | ws :: rest => ws.length + numEntries rest

private def batches (t : ℕ) : List (List Witness) → Bool
  | [] => true
  | ws :: rest => run t ws && batches (t+ws.length) rest

private theorem batches_sound {blocks : List (List Witness)} {t k : ℕ}
    (h : batches t blocks = true) (hk : k < numEntries blocks) :
    ¬ Good (360360*(t+k)) := by
  induction blocks generalizing t k with
  | nil => simp [numEntries] at hk
  | cons ws rest ih =>
    obtain ⟨hws, hrest⟩ := Bool.and_eq_true_iff.mp h
    by_cases hlt : k < ws.length
    · exact run_sound hws hlt
    · change k < ws.length + numEntries rest at hk
      have hr := ih hrest (k := k-ws.length) (by omega)
      rwa [show t + ws.length + (k-ws.length) = t+k by omega] at hr

private def w17 : Witness := ⟨17, 2, by decide⟩
private def w19 : Witness := ⟨19, 2, by decide⟩
private def w23 : Witness := ⟨23, 2, by decide⟩
private def w29 : Witness := ⟨29, 2, by decide⟩
private def w31 : Witness := ⟨31, 2, by decide⟩
private def w32 : Witness := ⟨32, 6, by decide⟩
private def w34 : Witness := ⟨34, 4, by decide⟩
private def w37 : Witness := ⟨37, 2, by decide⟩
private def w38 : Witness := ⟨38, 4, by decide⟩
private def w41 : Witness := ⟨41, 2, by decide⟩
private def w43 : Witness := ⟨43, 2, by decide⟩
private def w46 : Witness := ⟨46, 4, by decide⟩
private def w47 : Witness := ⟨47, 2, by decide⟩
private def w51 : Witness := ⟨51, 4, by decide⟩
private def w53 : Witness := ⟨53, 2, by decide⟩
private def w57 : Witness := ⟨57, 4, by decide⟩
private def w58 : Witness := ⟨58, 4, by decide⟩
private def w59 : Witness := ⟨59, 2, by decide⟩
private def w61 : Witness := ⟨61, 2, by decide⟩
private def w62 : Witness := ⟨62, 4, by decide⟩
private def w67 : Witness := ⟨67, 2, by decide⟩
private def w68 : Witness := ⟨68, 6, by decide⟩
private def w69 : Witness := ⟨69, 4, by decide⟩
private def w71 : Witness := ⟨71, 2, by decide⟩
private def w73 : Witness := ⟨73, 2, by decide⟩
private def w74 : Witness := ⟨74, 4, by decide⟩
private def w76 : Witness := ⟨76, 6, by decide⟩
private def w79 : Witness := ⟨79, 2, by decide⟩
private def w82 : Witness := ⟨82, 4, by decide⟩
private def w83 : Witness := ⟨83, 2, by decide⟩
private def w85 : Witness := ⟨85, 4, by decide⟩
private def w86 : Witness := ⟨86, 4, by decide⟩
private def w87 : Witness := ⟨87, 4, by decide⟩
private def w89 : Witness := ⟨89, 2, by decide⟩
private def w92 : Witness := ⟨92, 6, by decide⟩
private def w93 : Witness := ⟨93, 4, by decide⟩
private def w94 : Witness := ⟨94, 4, by decide⟩
private def w95 : Witness := ⟨95, 4, by decide⟩
private def w97 : Witness := ⟨97, 2, by decide⟩
private def w101 : Witness := ⟨101, 2, by decide⟩
private def w102 : Witness := ⟨102, 8, by decide⟩
private def w103 : Witness := ⟨103, 2, by decide⟩
private def w106 : Witness := ⟨106, 4, by decide⟩
private def w107 : Witness := ⟨107, 2, by decide⟩
private def w109 : Witness := ⟨109, 2, by decide⟩
private def w111 : Witness := ⟨111, 4, by decide⟩
private def w113 : Witness := ⟨113, 2, by decide⟩
private def w114 : Witness := ⟨114, 8, by decide⟩
private def w115 : Witness := ⟨115, 4, by decide⟩
private def w116 : Witness := ⟨116, 6, by decide⟩
private def w118 : Witness := ⟨118, 4, by decide⟩
private def w122 : Witness := ⟨122, 4, by decide⟩
private def w123 : Witness := ⟨123, 4, by decide⟩
private def w124 : Witness := ⟨124, 6, by decide⟩
private def w125 : Witness := ⟨125, 4, by decide⟩
private def w127 : Witness := ⟨127, 2, by decide⟩
private def w129 : Witness := ⟨129, 4, by decide⟩
private def w131 : Witness := ⟨131, 2, by decide⟩
private def w134 : Witness := ⟨134, 4, by decide⟩
private def w138 : Witness := ⟨138, 8, by decide⟩
private def w139 : Witness := ⟨139, 2, by decide⟩
private def w141 : Witness := ⟨141, 4, by decide⟩
private def w142 : Witness := ⟨142, 4, by decide⟩
private def w145 : Witness := ⟨145, 4, by decide⟩
private def w146 : Witness := ⟨146, 4, by decide⟩
private def w148 : Witness := ⟨148, 6, by decide⟩
private def w149 : Witness := ⟨149, 2, by decide⟩
private def w151 : Witness := ⟨151, 2, by decide⟩
private def w153 : Witness := ⟨153, 6, by decide⟩
private def w155 : Witness := ⟨155, 4, by decide⟩
private def w157 : Witness := ⟨157, 2, by decide⟩
private def w158 : Witness := ⟨158, 4, by decide⟩
private def w159 : Witness := ⟨159, 4, by decide⟩
private def w163 : Witness := ⟨163, 2, by decide⟩
private def w164 : Witness := ⟨164, 6, by decide⟩
private def w166 : Witness := ⟨166, 4, by decide⟩
private def w170 : Witness := ⟨170, 8, by decide⟩
private def w171 : Witness := ⟨171, 6, by decide⟩
private def w174 : Witness := ⟨174, 8, by decide⟩
private def w177 : Witness := ⟨177, 4, by decide⟩
private def w179 : Witness := ⟨179, 2, by decide⟩
private def w185 : Witness := ⟨185, 4, by decide⟩
private def w186 : Witness := ⟨186, 8, by decide⟩
private def w190 : Witness := ⟨190, 8, by decide⟩
private def w192 : Witness := ⟨192, 14, by decide⟩
private def w202 : Witness := ⟨202, 4, by decide⟩
private def w205 : Witness := ⟨205, 4, by decide⟩
private def w207 : Witness := ⟨207, 6, by decide⟩
private def w212 : Witness := ⟨212, 6, by decide⟩
private def w214 : Witness := ⟨214, 4, by decide⟩
private def w215 : Witness := ⟨215, 4, by decide⟩
private def w235 : Witness := ⟨235, 4, by decide⟩
private def w236 : Witness := ⟨236, 6, by decide⟩
private def w246 : Witness := ⟨246, 8, by decide⟩
private def w250 : Witness := ⟨250, 8, by decide⟩
private def w254 : Witness := ⟨254, 4, by decide⟩
private def w258 : Witness := ⟨258, 8, by decide⟩
private def w261 : Witness := ⟨261, 6, by decide⟩
private def w269 : Witness := ⟨269, 2, by decide⟩
private def w272 : Witness := ⟨272, 10, by decide⟩
private def w279 : Witness := ⟨279, 6, by decide⟩
private def w282 : Witness := ⟨282, 8, by decide⟩
private def w295 : Witness := ⟨295, 4, by decide⟩
private def w304 : Witness := ⟨304, 10, by decide⟩
private def w305 : Witness := ⟨305, 4, by decide⟩
private def w310 : Witness := ⟨310, 8, by decide⟩
private def w342 : Witness := ⟨342, 12, by decide⟩
private def w358 : Witness := ⟨358, 4, by decide⟩
private def w381 : Witness := ⟨381, 4, by decide⟩
private def w387 : Witness := ⟨387, 6, by decide⟩
private def w478 : Witness := ⟨478, 4, by decide⟩
private def w498 : Witness := ⟨498, 8, by decide⟩
private def w590 : Witness := ⟨590, 8, by decide⟩
private def w604 : Witness := ⟨604, 6, by decide⟩
private def b0 : List Witness := [w46, w93, w32, w58, w106, w51, w23, w68, w34, w57, w32, w17, w38, w76, w32, w19, w53, w29, w32, w34, w114, w74, w32, w37, w68, w34, w32, w82, w17, w23, w32, w38]
private def b1 : List Witness := [w43, w85, w19, w164, w34, w145, w32, w51, w69, w68, w32, w148, w38, w17, w29, w57, w171, w202, w32, w58, w23, w19, w32, w138, w51, w46, w32, w31, w37, w58, w17, w38]
private def b2 : List Witness := [w102, w62, w32, w85, w82, w38, w32, w111, w19, w51, w32, w23, w34, w114, w32, w17, w46, w102, w32, w123, w74, w57, w32, w34, w38, w76, w31, w19, w46, w34, w32, w67]
private def b3 : List Witness := [w17, w37, w23, w142, w61, w38, w32, w46, w29, w71, w32, w38, w76, w58, w19, w177, w186, w17, w32, w46, w86, w95, w32, w58, w38, w23, w32, w57, w51, w47, w32, w34]
private def b4 : List Witness := [w192, w19, w17, w102, w69, w29, w32, w41, w95, w122, w32, w38, w153, w51, w32, w68, w23, w38, w32, w17, w19, w46, w32, w235, w31, w114, w32, w34, w93, w125, w32, w86]
private def b5 : List Witness := [w68, w34, w29, w106, w17, w76, w32, w19, w94, w74, w32, w37, w34, w261, w32, w51, w41, w38, w32, w304, w57, w17, w32, w31, w46, w62, w19, w93, w101, w34, w23, w29]
private def b6 : List Witness := [w51, w95, w32, w34, w38, w116, w17, w57, w102, w69, w32, w76, w43, w19, w32, w46, w37, w51, w32, w68, w34, w23, w31, w17, w62, w41, w32, w47, w29, w38, w32, w34]
private def b7 : List Witness := [w19, w58, w32, w498, w53, w34, w32, w95, w17, w102, w32, w58, w23, w57, w32, w59, w34, w46, w32, w19, w179, w31, w32, w43, w114, w17, w32, w62, w138, w38, w32, w116]
private def b8 : List Witness := [w57, w34, w32, w23, w51, w279, w19, w34, w46, w148, w17, w102, w102, w74, w32, w85, w38, w82, w32, w57, w31, w51, w29, w68, w34, w19, w23, w17, w102, w73, w32, w46]
private def b9 : List Witness := [w85, w101, w32, w34, w190, w58, w32, w171, w67, w34, w32, w41, w17, w102, w32, w82, w114, w23, w32, w29, w34, w62, w32, w51, w58, w47, w32, w155, w38, w17, w32, w19]
private def b10 : List Witness := [w122, w89, w32, w114, w114, w34, w32, w115, w23, w38, w32, w34, w57, w43, w17, w38, w29, w295, w19, w69, w41, w58, w32, w74, w61, w46, w32, w68, w34, w190, w32, w17]
private def b11 : List Witness := [w102, w102, w32, w76, w37, w19, w32, w34, w47, w86, w32, w67, w68, w29, w32, w38, w17, w31, w32, w62, w207, w38, w23, w62, w19, w138, w32, w46, w58, w41, w32, w95]
private def b12 : List Witness := [w97, w17, w32, w53, w381, w57, w32, w46, w38, w34, w29, w19, w51, w23, w32, w34, w31, w92, w17, w94, w86, w38, w32, w47, w57, w58, w32, w38, w76, w51, w19, w68]
private def b13 : List Witness := [w34, w74, w32, w17, w23, w95, w32, w29, w38, w46, w32, w34, w58, w116, w32, w31, w68, w19, w32, w93, w17, w46, w32, w155, w53, w85, w32, w23, w34, w124, w32, w51]
private def b14 : List Witness := [w46, w38, w32, w604, w19, w17, w32, w102, w114, w58, w32, w95, w46, w34, w31, w41, w51, w57, w23, w34, w38, w76, w17, w19, w102, w83, w32, w59, w114, w69, w32, w146]
private def b15 : List Witness := [w153, w29, w32, w46, w34, w159, w32, w17, w76, w23, w19, w74, w85, w31, w32, w34, w58, w67, w32, w62, w38, w34, w32, w57, w17, w43, w32, w76, w82, w19, w29, w115]
private def b16 : List Witness := [w23, w114, w32, w51, w92, w46, w32, w38, w87, w17, w32, w69, w31, w38, w32, w61, w19, w34, w32, w71, w51, w86, w32, w23, w174, w358, w17, w29, w46, w37, w32, w85]
private def b17 : List Witness := [w38, w41, w32, w19, w43, w51, w32, w68, w34, w305, w32, w17, w83, w38, w23, w93, w57, w62, w32, w34, w67, w74, w19, w158, w29, w34, w32, w114, w17, w58, w32, w46]
private def b18 : List Witness := [w38, w73, w32, w57, w34, w23, w32, w51, w138, w19, w31, w106, w61, w17, w32, w43, w62, w59, w32, w38, w142, w29, w32, w53, w51, w38, w32, w34, w19, w205, w17, w87]
private def b19 : List Witness := [w92, w46, w32, w85, w58, w74, w32, w37, w123, w31, w32, w62, w34, w46, w32, w17, w102, w94, w29, w23, w85, w272, w32, w34, w46, w38, w32, w148, w57, w34, w32, w38]
private def b20 : List Witness := [w17, w58, w19, w138, w46, w85, w32, w114, w31, w61, w23, w51, w37, w68, w32, w29, w155, w17, w32, w76, w58, w19, w32, w111, w170, w34, w32, w46, w41, w139, w32, w34]
private def b21 : List Witness := [w82, w23, w17, w86, w74, w38, w32, w31, w19, w62, w32, w82, w29, w51, w32, w68, w34, w37, w32, w17, w102, w57, w32, w115, w23, w76, w32, w19, w92, w46, w32, w114]
private def b22 : List Witness := [w68, w34, w32, w69, w17, w38, w31, w59, w57, w29, w32, w38, w34, w207, w19, w23, w43, w68, w32, w73, w46, w17, w32, w102, w38, w190, w32, w57, w94, w34, w32, w76]
private def b23 : List Witness := [w46, w19, w32, w34, w207, w31, w17, w62, w71, w93, w32, w38, w86, w141, w32, w171, w87, w38, w32, w68, w19, w58, w32, w17, w102, w74, w32, w37, w85, w23, w32, w34]
private def b24 : List Witness := [w138, w57, w32, w29, w31, w34, w32, w19, w17, w102, w32, w94, w114, w85, w32, w47, w34, w38, w32, w51, w23, w68, w32, w38, w76, w17, w19, w82, w73, w174, w32, w69]
private def b25 : List Witness := [w29, w34, w32, w31, w38, w46, w32, w34, w122, w62, w17, w23, w102, w19, w32, w58, w46, w114, w32, w129, w95, w51, w32, w38, w34, w174, w32, w17, w46, w29, w32, w282]
private def b26 : List Witness := [w19, w115, w23, w34, w62, w37, w32, w46, w62, w34, w32, w113, w17, w57, w32, w82, w38, w43, w32, w19, w34, w236, w32, w51, w114, w23, w29, w185, w94, w17, w32, w58]
private def b27 : List Witness := [w53, w31, w32, w38, w69, w34, w19, w62, w51, w41, w32, w34, w342, w47, w17, w102, w23, w79, w32, w57, w92, w46, w32, w29, w59, w19, w32, w68, w34, w61, w32, w17]
private def b28 : List Witness := [w31, w46, w32, w38, w85, w134, w32, w23, w155, w38, w32, w92, w19, w34, w32, w37, w17, w102, w32, w95, w29, w53, w32, w138, w34, w57, w32, w51, w38, w68, w23, w19]
private def b29 : List Witness := [w192, w17, w32, w46, w114, w62, w32, w43, w145, w34, w32, w153, w51, w124, w32, w34, w76, w29, w17, w59, w37, w23, w32, w85, w138, w92, w32, w41, w38, w51, w31, w57]
private def b30 : List Witness := [w34, w215, w32, w17, w62, w19, w32, w94, w85, w114, w32, w34, w23, w127, w29, w38, w68, w34, w32, w58, w17, w38, w32, w69, w19, w37, w32, w158, w34, w31, w32, w51]
private def b31 : List Witness := [w192, w68, w32, w23, w41, w17, w32, w92, w38, w76, w32, w19, w122, w34, w32, w114, w51, w74, w32, w34, w46, w38, w17, w61, w57, w115, w23, w38, w31, w43, w19, w46]
private def b32 : List Witness := [w93, w51, w32, w68, w34, w69, w32, w17, w29, w67, w32, w46, w85, w41, w32, w34, w115, w19, w32, w103, w68, w34, w32, w58, w17, w86, w32, w31, w69, w62, w32, w93]
private def b33 : List Witness := [w34, w38, w32, w37, w19, w29, w32, w97, w23, w17, w32, w95, w92, w46, w32, w87, w106, w34, w32, w69, w38, w76, w32, w19, w138, w46, w17, w74, w62, w207, w32, w23]
private def b34 : List Witness := [w62, w38, w29, w92, w46, w51, w32, w38, w34, w101, w19, w17, w67, w102, w32, w114, w46, w58, w32, w34, w38, w115, w23, w57, w47, w31, w32, w46, w17, w19, w32, w29]
private def b35 : List Witness := [w74, w69, w32, w82, w34, w106, w32, w38, w131, w53, w32, w74, w115, w17, w32, w86, w19, w61, w32, w145, w114, w34, w32, w95, w31, w158, w32, w34, w29, w57, w17, w102]
private def b36 : List Witness := [w38, w58, w32, w19, w23, w74, w32, w47, w41, w46, w32, w58, w34, w38, w32, w17, w57, w102, w32, w38, w76, w46, w19, w31, w192, w29, w32, w23, w68, w34, w32, w59]
private def b37 : List Witness := [w17, w102, w32, w57, w171, w85, w32, w76, w34, w19, w32, w51, w46, w68, w32, w158, w95, w17, w23, w38, w166, w74, w29, w37, w62, w34, w32, w58, w19, w69, w32, w34]
private def b38 : List Witness := [w82, w114, w17, w46, w83, w58, w32, w85, w115, w23, w32, w118, w38, w51, w32, w19, w34, w269, w32, w17, w43, w31, w32, w62, w58, w38, w32, w34, w37, w87, w32, w38]
private def b39 : List Witness := [w23, w34, w19, w124, w17, w46, w32, w111, w109, w82, w32, w61, w34, w151, w32, w51, w29, w46, w32, w76, w31, w17, w32, w23, w93, w114, w32, w92, w46, w34, w32, w38]
private def b40 : List Witness := [w51, w37, w32, w34, w106, w38, w17, w82, w19, w174, w32, w85, w107, w29, w23, w95, w94, w51, w32, w31, w34, w57, w32, w17, w38, w62, w32, w19, w58, w122, w32, w34]
private def b41 : List Witness := [w71, w123, w32, w207, w68, w23, w32, w174, w17, w92, w29, w38, w41, w85, w19, w58, w34, w106, w31, w51, w62, w68, w32, w129, w38, w17, w32, w57, w23, w53, w32, w76]
private def b42 : List Witness := [w92, w19, w32, w47, w51, w114, w32, w29, w95, w74, w17, w37, w58, w46, w32, w85, w59, w31, w32, w23, w19, w41, w32, w62, w34, w82, w32, w17, w102, w102, w32, w124]
private def b43 : List Witness := [w85, w57, w32, w34, w29, w61, w32, w19, w68, w34, w23, w114, w17, w89, w32, w46, w31, w38, w32, w58, w34, w69, w32, w38, w76, w68, w19, w46, w118, w17, w32, w102]
private def b44 : List Witness := [w43, w23, w32, w272, w38, w34, w32, w57, w51, w387, w32, w34, w69, w19, w17, w31, w58, w62, w32, w74, w95, w37, w32, w38, w23, w51, w32, w67, w34, w38, w29, w17]
private def b45 : List Witness := [w19, w47, w32, w58, w85, w114, w32, w34, w87, w46, w32, w43, w68, w34, w31, w23, w17, w76, w32, w19, w46, w85, w32, w114, w34, w250, w32, w29, w124, w38, w32, w94]
private def b46 : List Witness := [w46, w17, w32, w38, w76, w87, w19, w86, w170, w34, w32, w46, w51, w31, w32, w34, w38, w69, w17, w57, w82, w155, w32, w46, w29, w19, w32, w124, w53, w23, w32, w37]
private def b47 : List Witness := [w34, w92, w32, w17, w102, w102, w32, w58, w69, w38, w32, w34, w19, w138, w32, w142, w68, w34, w32, w95, w17, w29, w32, w74, w92, w41, w32, w94, w34, w76, w32, w19]
private def b48 : List Witness := [w166, w43, w32, w114, w37, w17, w32, w102, w82, w38, w32, w23, w57, w34, w32, w38, w46, w53, w19, w34, w254, w125, w17, w58, w102, w95, w32, w85, w38, w86, w32, w57]
private def b49 : List Witness := [w153, w51, w23, w68, w34, w19, w32, w17, w102, w37, w31, w174, w43, w69, w32, w29, w62, w82, w32, w46, w58, w34, w32, w118, w17, w23, w32, w141, w59, w85, w32, w73]
private def b50 : List Witness := [w34, w74, w32, w51, w69, w57, w32, w125, w38, w17, w32, w19, w29, w93, w32, w62, w23, w34, w32, w138, w51, w38, w32, w34, w57, w61, w17, w38, w76, w47, w19, w85]
private def b51 : List Witness := [w125, w46, w32, w83, w67, w51, w32, w23, w31, w29, w32, w17, w46, w97, w32, w76, w85, w19, w32, w34, w41, w114, w32, w59, w46, w34, w32, w38, w17, w102, w23, w171]
private def b52 : List Witness := [w86, w38, w32, w46, w19, w590, w29, w31, w73, w62, w32, w58, w47, w17, w32, w46, w87, w57, w32, w163, w38, w23, w32, w19, w37, w92, w32, w34, w109, w41, w17, w102]
private def b53 : List Witness := [w69, w38, w32, w29, w57, w138, w31, w38, w58, w51, w19, w68, w23, w43, w32, w17, w53, w46, w32, w250, w38, w190, w32, w34, w107, w153, w32, w47, w68, w19, w32, w246]
private def b54 : List Witness := [w17, w102, w32, w23, w95, w31, w32, w38, w34, w86, w32, w51, w214, w38, w32, w58, w19, w17, w32, w61, w46, w74, w32, w95, w43, w34, w23, w153, w51, w29, w32, w34]
private def b55 : List Witness := [w38, w76, w17, w19, w31, w53, w32, w85, w93, w170, w32, w46, w58, w38, w32, w41, w34, w23, w32, w17, w76, w92, w19, w131, w85, w166, w29, w34, w69, w95, w32, w58]
private def b56 : List Witness := [w38, w34, w32, w31, w17, w62, w32, w37, w23, w19, w32, w138, w34, w46, w32, w51, w61, w68, w32, w38, w174, w17, w32, w29, w41, w38, w32, w148, w19, w34, w32, w23]
private def b57 : List Witness := [w51, w87, w31, w34, w46, w79, w17, w82, w59, w57, w32, w85, w37, w67, w32, w19, w46, w51, w32, w68, w29, w115, w23, w17, w102, w38, w32, w46, w57, w171, w32, w34]
private def b58 : List Witness := [w76, w31, w19, w58, w68, w34, w32, w46, w17, w95, w32, w103, w38, w23, w32, w53, w34, w29, w32, w51, w118, w19, w32, w86, w69, w17, w32, w87, w83, w138, w32, w38]
private def b59 : List Witness := [w31, w34, w32, w59, w23, w38, w32, w34, w19, w46, w17, w102, w102, w114, w29, w69, w67, w101, w32, w58, w74, w46, w32, w47, w34, w76, w32, w17, w102, w58, w32, w31]
private def b60 : List Witness := [w46, w62, w32, w34, w43, w38, w32, w155, w57, w34, w32, w29, w17, w102, w19, w118, w58, w85, w23, w41, w34, w87, w32, w46, w38, w68, w32, w37, w171, w17, w31, w71]
private def b61 : List Witness := [w62, w19, w32, w46, w62, w34, w32, w153, w29, w23, w32, w34, w73, w58, w17, w43, w102, w38, w32, w67, w19, w106, w32, w58, w114, w51, w32, w68, w34, w31, w32, w17]
private def b62 : List Witness := [w23, w57, w32, w62, w38, w29, w32, w19, w192, w153, w32, w69, w68, w34, w32, w87, w17, w38, w32, w164, w57, w47, w32, w23, w34, w59, w19, w51, w31, w68, w32, w114]
private def b63 : List Witness := [w93, w17, w29, w74, w38, w37, w32, w57, w46, w34, w32, w76, w51, w19, w23, w34, w111, w58, w17, w46, w82, w73, w32, w38, w134, w69, w32, w31, w134, w38, w32, w29]
private def b64 : List Witness := [w19, w62, w32, w17, w47, w23, w32, w95, w74, w87, w32, w34, w258, w57, w32, w118, w38, w34, w32, w19, w17, w102, w32, w106, w114, w85, w31, w115, w23, w38, w32, w51]
private def b65 : List Witness := [w57, w46, w32, w38, w76, w17, w19, w69, w124, w122, w32, w58, w123, w34, w32, w37, w38, w190, w32, w23, w171, w89, w17, w41, w46, w19, w32, w62, w212, w93, w32, w62]
private def b66 : List Witness := [w95, w51, w32, w38, w34, w166, w32, w17, w58, w38, w23, w310, w19, w138, w32, w34, w109, w94, w32, w95, w37, w34, w29, w190, w17, w57, w32, w43, w38, w76, w32, w19]
private def b67 : List Witness := [w34, w23, w32, w51, w82, w58, w32, w236, w129, w17, w32, w102, w57, w125, w32, w38, w76, w34, w19, w29, w51, w215, w32, w31, w23, w37, w17, w93, w38, w46, w32, w57]
private def b68 : List Witness := [w94, w106, w32, w69, w86, w19, w32, w68, w34, w41, w32, w17, w95, w53, w32, w23, w29, w47, w32, w34, w46, w38, w31, w113, w19, w34, w32, w157, w17, w102, w32, w58]
private def b69 : List Witness := [w46, w85, w32, w122, w34, w57, w23, w51, w38, w68, w32, w19, w186, w17, w32, w86, w79, w43, w32, w97, w170, w31, w32, w46, w51, w93, w32, w34, w58, w23, w17, w67]
private def b70 : List Witness := [w47, w74, w32, w37, w342, w59, w32, w174, w38, w51, w29, w57, w34, w86, w32, w17, w73, w19, w32, w115, w23, w114, w32, w34, w92, w46, w32, w38, w43, w34, w32, w69]
private def b71 : List Witness := [w17, w38, w32, w174, w19, w46, w32, w29, w34, w114, w32, w23, w58, w68, w32, w47, w46, w17, w32, w31, w38, w62, w32, w19, w61, w34, w32, w83, w46, w186, w32, w34]
private def b72 : List Witness := [w59, w38, w17, w102, w29, w86, w32, w38, w76, w58, w19, w74, w153, w37, w32, w68, w34, w95, w31, w17, w38, w102, w32, w57, w62, w23, w32, w34, w125, w19, w32, w163]
private def b73 : List Witness := [w68, w29, w32, w86, w17, w74, w32, w38, w106, w85, w32, w87, w34, w38, w32, w51, w19, w31, w32, w62, w92, w17, w32, w62, w149, w155, w32, w59, w82, w34, w29, w124]
private def b74 : List Witness := [w38, w46, w32, w19, w116, w67, w17, w23, w87, w71, w32, w85, w46, w38, w32, w246, w31, w51, w32, w38, w34, w74, w19, w17, w46, w102, w32, w29, w85, w43, w23, w34]
private def b75 : List Witness := [w38, w53, w32, w46, w68, w34, w32, w76, w17, w19, w32, w94, w177, w85, w32, w31, w34, w62, w32, w38, w115, w23, w32, w155, w29, w17, w32, w102, w19, w58, w32, w41]
private def b76 : List Witness := [w69, w34, w32, w82, w51, w138, w32, w34, w43, w57, w17, w102, w23, w76, w31, w19, w62, w46, w32, w114, w62, w29, w32, w68, w34, w38, w32, w17, w57, w46, w32, w38]
private def b77 : List Witness := [w76, w37, w19, w23, w58, w107, w32, w92, w41, w34, w32, w47, w17, w31, w32, w57, w171, w59, w29, w43, w34, w19, w32, w51, w116, w68, w23, w124, w87, w17, w32, w38]
private def b78 : List Witness := [w129, w58, w32, w159, w74, w34, w32, w106, w19, w94, w32, w34, w31, w114, w17, w29, w93, w23, w32, w85, w58, w57, w32, w71, w38, w51, w32, w19, w34, w118, w32, w17]
private def b79 : List Witness := [w82, w102, w32, w145, w85, w38, w32, w34, w23, w74, w32, w31, w29, w34, w19, w93, w17, w58, w32, w69, w73, w85, w32, w170, w34, w46, w32, w51, w106, w68, w32, w23]
private def b80 : List Witness := [w53, w17, w32, w74, w46, w94, w32, w86, w95, w29, w31, w38, w51, w205, w32, w34, w37, w38, w17, w87, w19, w115, w23, w85, w58, w114, w32, w46, w103, w51, w32, w68]
private def b81 : List Witness := [w34, w57, w32, w17, w38, w76, w29, w19, w74, w31, w32, w34, w114, w23, w32, w62, w68, w34, w32, w74, w17, w37, w32, w38, w47, w85, w19, w79, w34, w73, w32, w51]
private def b82 : List Witness := [w111, w68, w32, w29, w23, w17, w32, w57, w31, w46, w32, w76, w41, w19, w32, w69, w51, w67, w32, w34, w95, w46, w17, w38, w74, w207, w32, w23, w174, w38, w32, w43]
private def b83 : List Witness := [w19, w51, w32, w68, w34, w58, w32, w17, w102, w62, w32, w93, w46, w57, w32, w34, w38, w76, w23, w19, w68, w34, w32, w46, w17, w82, w32, w86, w478, w29, w32, w37]
private def b84 : List Witness := [w34, w171, w32, w38, w76, w68, w19, w87, w62, w17, w32, w102, w58, w92, w32, w214, w38, w34, w32, w57, w51, w185, w32, w34, w97, w19, w17, w102, w102, w59, w32, w53]
private def b85 : List Witness := [w23, w170, w32, w38, w37, w31, w32, w62, w34, w38, w32, w17, w19, w82, w32, w111, w85, w46, w32, w34, w94, w43, w32, w23, w68, w34, w32, w92, w17, w76, w32, w19]
private def b86 : List Witness := [w192, w85, w32, w114, w31, w47, w32, w41, w46, w37, w32, w82, w57, w17, w23, w38, w76, w86, w19, w46, w29, w34, w32]
private def blocks : List (List Witness) := [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31, b32, b33, b34, b35, b36, b37, b38, b39, b40, b41, b42, b43, b44, b45, b46, b47, b48, b49, b50, b51, b52, b53, b54, b55, b56, b57, b58, b59, b60, b61, b62, b63, b64, b65, b66, b67, b68, b69, b70, b71, b72, b73, b74, b75, b76, b77, b78, b79, b80, b81, b82, b83, b84, b85, b86]
private theorem verified : batches 27750027750027751 blocks = true := by decide
private theorem entry_count : numEntries blocks = 2775 := by decide
theorem excluded_interval {n : ℕ} (hl : 10000000000000000000000 < n) (hu : n ≤ 10000000000001000000000) : ¬ Good n := by
  intro hg
  obtain ⟨t, ht⟩ := necessary_modulus (by omega) hg
  have hbound : t - 27750027750027751 < numEntries blocks := by rw [entry_count]; omega
  have h := batches_sound verified hbound
  apply h
  rwa [show 27750027750027751+(t-27750027750027751)=t by omega, ← ht]

end P647Interval
