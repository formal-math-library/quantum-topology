/-
The vectors of the skeins of a handlebody.
-/
import Canon.Lemmas.WRT.PointStateSpace.Empty
import Canon.WRT.IntegralLattice.Statements
import Canon.WRT.TQFT.Proofs

/-!
# Skeins of a handlebody and their vectors

The skein module of a handlebody maps onto the space `V_p` of its boundary: a skein goes to its
vector.

## Main results

* `WRT.PointStateSpace.exists_isSkeinVectorMap`.
-/

open scoped Manifold ContDiff
open BordismB

noncomputable section

namespace WRT.PointStateSpace

/-- A handlebody with boundary `S` has a map sending its skeins to their vectors.

Route: the quotient of the skein module of a handlebody onto the state space
(`WRT.exists_tqft_proved`) and the identification of the space without banded points
(`WRT.PointStateSpace.exists_linearEquiv_stateSpace`). -/
theorem exists_isSkeinVectorMap {p : ℕ} (hp : 3 ≤ p) {A : ℂˣ} (hA : orderOf A = 2 * p) {g : ℕ}
    {S E : ExtendedSurface} [IsEmpty E.surface.carrier] (H : ExtendedBordismB E S)
    (hH : Nonempty (H.toBordismB.carrier ≃ₜ Manifold3.handlebody g)) :
    ∃ Φ : Skein.SkeinModule H.toBordismB.orientation ℂ A →ₗ[ℂ]
      PointStateSpace p A (BandedPoints.empty S), IsSkeinVectorMap H Φ := by
  obtain ⟨-, -, -, hquot, -⟩ := exists_tqft_proved p hp A hA
  obtain ⟨f, -, hf⟩ := hquot S E H g hH
  obtain ⟨e, he⟩ := exists_linearEquiv_stateSpace (S := S) p A
  refine ⟨e.toLinearMap.comp f, rfl, fun L hL => ?_⟩
  rw [LinearMap.comp_apply, hf, LinearEquiv.coe_coe, he E ‹_› H L]

end WRT.PointStateSpace
