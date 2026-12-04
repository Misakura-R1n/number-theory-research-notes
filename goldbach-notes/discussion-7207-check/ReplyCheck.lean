import ElevenPowerLocal
theorem old_near_one_conclusion {z : ℂ} {u : ℝ}
    (hu : |u| ≤ 2) (hx0 : 0 ≤ 1-z.re)
    (hx : 1-z.re ≤ (270/100000)*u^2)
    (hy : |z.im| ≤ (1361/100000)*|u|) :
    1 - (62/1000)*u^2 ≤ (ElevenPowerLocal.P z).re := by
  apply le_trans _ (ElevenPowerLocal.near_one_real hu hx0
    (hx.trans (mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg u)))
    (hy.trans (mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg u))))
  nlinarith [sq_nonneg u]
#print axioms old_near_one_conclusion