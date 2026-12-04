import OAI.Computability.BorderVNP.DiagonalPaidColumns
import OAI.LinearAlgebra.SpectralBooks.CompanionBorderSize
import OAI.LinearAlgebra.SpectralBooks.CompanionProfileScalarExtension
import OAI.LinearAlgebra.SpectralBooks.IndependentSetGraph.CompanionPstarGrid
import OAI.LinearAlgebra.SpectralBooks.TreeGridCompression
import OAI.LinearAlgebra.SpectralBooks.TreeProfileShortening

/-!
Adapted from OpenAI, math, revision 3344da59991ed94f9ba711217b29c1d760badfa6,
EveryField and FinitePlaneCriterion, Apache License 2.0.
Only a complex spectral placement on the Euclidean plane is needed for sunflowers.
-/

namespace OAI.LinearAlgebra.SpectralBooks

open OAI.MatrixMultiplication

theorem sunflower_complex_plane :
    Nonempty (SpectralPlacementPrices ℂ (EuclideanSpace ℝ (Fin 2))) := by
  have witness : HasNonTreeWireMetric ℂ := by
    by_contra tree
    have short := hasProfileShortening_of_tree tree
    obtain ⟨ε, hε, hard⟩ := OAI.Computability.BorderVNP.ProvedStretch.profile ℂ 0
      (CompanionBridge.companionProfile_algebraicClosure (D := 2) le_rfl short)
    obtain ⟨δ, hδ, grids⟩ := IndependentSetGraph.hardSubcubicGrids_of_companionPstar
      (F := ℂ) hε (hard.mono fun n hn =>
        degreeBorderSizeAtLeast_intCast_of_companion (K := ℂ) 0 n _ _ hn)
    exact tree (hasNonTreeWireMetric_of_hardSubcubicGrids hδ grids)
  obtain ⟨J, _, _, φ, a, b, z, w, hbad⟩ := witness
  obtain ⟨Y, _, P, p, _, hg, hdist, _⟩ :=
    SpectralPlacementPrices.realize_finite_point_geodesic φ 1 zero_le_one
  exact spectralPlane_of_fourPointDefect P (P.catZero hg) (p a) (p b) (p z) (p w)
    (by simpa only [hdist] using hbad)

end OAI.LinearAlgebra.SpectralBooks
