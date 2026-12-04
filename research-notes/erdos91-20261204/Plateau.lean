import Private91
import CircleBound
import DeletionMoment

open Finset Filter
open scoped Classical

namespace DistanceConfigurations

noncomputable def rep (n : ℕ) : Finset Plane := (exists_optimal n).choose
theorem rep_optimal (n : ℕ) : Optimal (rep n) n := (exists_optimal n).choose_spec

noncomputable def minimum (n : ℕ) := (lengths (rep n)).card

theorem minimum_le {n : ℕ} {A : Finset Plane} (hA : A.card = n) :
    minimum n ≤ (lengths A).card := (rep_optimal n).2 A hA

theorem minimum_mono : Monotone minimum := by
  intro m n hmn
  obtain ⟨X,hX,hm⟩ := Finset.exists_subset_card_eq (s := rep n) (n := m)
    (by simpa only [(rep_optimal n).1] using hmn)
  exact (minimum_le hm).trans (Finset.card_le_card (lengths_mono hX))

theorem erase_optimal {n : ℕ} (X : Finset Plane) (hX : Optimal X (n+1))
    (hflat : minimum n = (lengths X).card) (x : Plane) (hx : x ∈ X) :
    Optimal (X.erase x) n := by
  refine ⟨by rw [Finset.card_erase_of_mem hx,hX.1]; omega, ?_⟩
  intro T hT
  exact (Finset.card_le_card (lengths_mono (Finset.erase_subset x X))).trans
    (hflat ▸ minimum_le hT)

noncomputable def radius (X : Finset Plane) (x : Plane) := dist x (DeletionMoment.center X)

theorem deletion_labels (X : Finset Plane) (hX : 1 < X.card) :
    ∃ R : Finset Plane, R ⊆ X ∧ R.card = X.card - 2 ∧
    R.card ≤ (2 * (lengths X).card + 1) * (R.image (radius X)).card ∧
    ∀ x ∈ R, ∀ z ∈ R, Similar (X.erase x) (X.erase z) → radius X x = radius X z := by
  obtain ⟨u,hu,v,hv,huv,hmax⟩ := diam_endpoints X hX
  let R := (X.erase u).erase v
  have hRX : R ⊆ X := (Finset.erase_subset v _).trans (Finset.erase_subset u X)
  have hc : R.card = X.card - 2 := by
    rw [show R = (X.erase u).erase v from rfl, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨huv.symm,hv⟩),
      Finset.card_erase_of_mem hu]
    omega
  refine ⟨R,hRX,hc,?_,?_⟩
  · apply Finset.card_le_mul_card_image_of_maps_to (f := radius X)
      (fun x hx => Finset.mem_image_of_mem _ hx)
    intro r _
    exact PlanarCircleBound.circle_subset_card_le X _
      ((Finset.filter_subset _ R).trans hRX) (DeletionMoment.center X) r
      (fun y hy => (Finset.mem_filter.mp hy).2)
  · intro x hx z hz hsim
    have hd (w : Plane) (hw : w ∈ R) :
        Metric.diam (↑(X.erase w) : Set Plane) = Metric.diam (X : Set Plane) := by
      obtain ⟨hwv,ht⟩ := Finset.mem_erase.mp hw
      exact diam_erase hu hv hmax (Finset.mem_erase.mp ht).1.symm hwv.symm
    have hpos : 0 < Metric.diam (↑(X.erase x) : Set Plane) := by rw [hd x hx,←hmax]; exact dist_pos.mpr huv
    have he (w : Plane) :
        @Finset.erase Plane (fun a b => Classical.propDecidable (a = b)) X w = X.erase w := by
      ext t
      simp only [Finset.mem_erase]
    apply DeletionMoment.dist_center_eq_of_similar_erase (hRX hx) (hRX hz)
    · simpa only [he] using hpos
    · simpa only [he] using (hd x hx).trans (hd z hz).symm
    · simpa only [Similar,he] using hsim

theorem nonsimilar_at_plateau (n : ℕ) (hflat : minimum n = minimum (n+1))
    (hsize : 2 * minimum (n+1) + 4 < n) :
    ∃ A B : Finset Plane, Optimal A n ∧ Optimal B n ∧ ¬ Similar A B := by
  let X := rep (n+1)
  have hX : Optimal X (n+1) := rep_optimal _
  have hcount : (lengths X).card = minimum (n+1) := rfl
  obtain ⟨R,hRX,hR,hb,hs⟩ := deletion_labels X (by rw [hX.1]; omega)
  have ht : 1 < (R.image (radius X)).card := by
    by_contra! he
    have hsmall := (Nat.mul_le_mul_left (2 * (lengths X).card + 1) he)
    rw [Nat.mul_one] at hsmall
    have hc := hX.1
    omega
  obtain ⟨a,ha,b,hb',hab⟩ := Finset.one_lt_card.mp ht
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hb'
  refine ⟨X.erase x,X.erase z,erase_optimal X hX hflat x (hRX hx),
    erase_optimal X hX hflat z (hRX hz),?_⟩
  exact fun h => hab (hs x hx z hz h)

end DistanceConfigurations
