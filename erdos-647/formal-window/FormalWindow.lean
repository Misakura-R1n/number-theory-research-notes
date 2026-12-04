import FormalGroup0
import FormalGroup1
import FormalGroup2

namespace P647FormalWindow
open P647Reduction P647Wheel

private theorem cover_lanes (r : ℕ) (hr : r ∈ P647ContinuousWheel.remaining) :
    Covered (360360*r + 116396280*85913398606897) 116396280 8592 := by
  simp [P647ContinuousWheel.remaining] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact FormalLane000.lane
  · exact FormalLane006.lane
  · exact FormalLane009.lane
  · exact FormalLane012.lane
  · exact FormalLane017.lane
  · exact FormalLane018.lane
  · exact FormalLane034.lane
  · exact FormalLane037.lane
  · exact FormalLane043.lane
  · exact FormalLane057.lane
  · exact FormalLane063.lane
  · exact FormalLane069.lane
  · exact FormalLane074.lane
  · exact FormalLane085.lane
  · exact FormalLane088.lane
  · exact FormalLane091.lane
  · exact FormalLane094.lane
  · exact FormalLane114.lane
  · exact FormalLane119.lane
  · exact FormalLane120.lane
  · exact FormalLane131.lane
  · exact FormalLane139.lane
  · exact FormalLane142.lane
  · exact FormalLane145.lane
  · exact FormalLane148.lane
  · exact FormalLane170.lane
  · exact FormalLane171.lane
  · exact FormalLane176.lane
  · exact FormalLane190.lane
  · exact FormalLane196.lane
  · exact FormalLane199.lane
  · exact FormalLane205.lane
  · exact FormalLane207.lane
  · exact FormalLane221.lane
  · exact FormalLane224.lane
  · exact FormalLane227.lane
  · exact FormalLane247.lane
  · exact FormalLane256.lane
  · exact FormalLane264.lane
  · exact FormalLane272.lane
  · exact FormalLane309.lane

theorem excluded_interval {n : ℕ} (hl : 10000000000000000000000 ≤ n) (hu : n ≤ 10000000001000000000000) :
    ¬ P647Reduction.Good n := by
  intro h
  obtain ⟨k, hk⟩ := necessary_modulus (by omega) h
  have hr := P647ContinuousWheel.remaining_of_good (n := n) (by omega) h
  have hq : n/360360 = k := by omega
  rw [hq] at hr
  have hsplit := Nat.mod_add_div k 323
  have hrbd := Nat.mod_lt k (by decide : 0 < 323)
  have hmin : 85913398606897 ≤ k/323 := by omega
  have hmax : k/323-85913398606897 < 8592 := by omega
  have himpossible := cover_lanes (k%323) hr _ hmax
  have he : 360360*(k%323)+116396280*85913398606897+116396280*(k/323-85913398606897) = n := by omega
  exact himpossible (he.symm ▸ h)

#print axioms P647FormalWindow.excluded_interval

end P647FormalWindow
