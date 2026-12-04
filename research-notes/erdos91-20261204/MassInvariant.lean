import Plateau

open Finset
open scoped Classical

namespace DistanceConfigurations

theorem invariant_of_similar {A B : Finset Plane} (hA : 1 < A.card)
    (hd : Metric.diam (A : Set Plane) = Metric.diam (B : Set Plane))
    (hs : Similar A B) : DeletionMoment.pairMass A = DeletionMoment.pairMass B := by
  obtain ⟨x,_,y,_,hxy,hm⟩ := diam_endpoints A hA
  obtain ⟨f,hf⟩ := equal_diam_isometry (hm ▸ dist_pos.mpr hxy) hd hs
  have hAB : A.image f = B := by
    apply Finset.coe_injective
    simpa only [Finset.coe_image] using hf
  rw [← hAB]
  simp [DeletionMoment.pairMass, DeletionMoment.total, Finset.sum_image f.injective.injOn,
    f.dist_eq]

end DistanceConfigurations

