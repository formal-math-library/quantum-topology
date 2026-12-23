import Canon.Bridge.Proofs.Surgery.ZeroSurgeryIrreducible
import Canon.Surgery.ZeroSurgery.Statements

/-!
# Property R: proof

A knot whose zero surgery is reducible is trivial.

## Main results

* `Knot.isotopic_unknot_of_isDehnSurgery_proved`
-/

noncomputable section

open Metric Set
open scoped Manifold

namespace Knot

/-- Property R: a knot whose zero surgery is `S¹ × S²` is the unknot.

Route: from the irreducibility of zero surgery on non-trivial knots
(`Manifold3.IsDehnSurgery.isIrreducible_other`, proved by thin position and graphs rather than
by Gabai's foliations), as `S¹ × S²` is reducible
(`Canon.not_isIrreducible_of_homeomorph_circle_prod_sphere`). -/
theorem isotopic_unknot_of_isDehnSurgery_proved
    (K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (T : Tube K)
    (hT : T.IsZeroFramed) (W : Type*) [TopologicalSpace W]
    (hW : Manifold3.IsDehnSurgery T (fun _ => 0) (fun _ => 1) W)
    (h : Nonempty (W ≃ₜ Circle × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) :
    K.IsotopicB unknot.toSphere := by
  by_contra hK
  obtain ⟨e⟩ := h
  exact Canon.not_isIrreducible_of_homeomorph_circle_prod_sphere e (hW.isIrreducible_other hT hK)

end Knot
