import FiniteTuranCertificate

open FiniteTuranCertificate

def cyclicMask : ℕ := 261091

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1500000 in
theorem control_card : (edges 6 cyclicMask).card = 14 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2500000 in
theorem control_free : noTetra 6 cyclicMask = true := by decide +kernel

theorem control_tetra : noTetra 4 15 = false := by decide +kernel
