import Canon.TangleGeneral.Continuous.Proofs.LabelHomotopy
import Canon.TangleGeneral.FramedFunctions.Proofs.FrameChanges
import Canon.TangleGeneral.Higher.Proofs.Classes.FrameSub
import Canon.TangleGeneral.Labels.Proofs.Framed
import Canon.TangleGeneral.Labels.Proofs.LabelMap

/-!
# Forgetting the frames and labels of continuous families

The labels of a family with frames are a vector space times the contractible space of changes of
frames, so forgetting them is seen as an equivalence by every target.

## Main definitions

* `TangleGeneral.FramedFunctions.forgetFrames k n L`: forgetting frames and labels.

## Main results

* `TangleGeneral.FramedFunctions.isLocal_forgetFrames`
-/

open CategoryTheory Simplicial Opposite Set Canon.Bordism HigherBord CobordismGeneral
open TangleGeneral.Continuous
open TangleGeneral.Higher (frameModel)
open TangleGeneral.Labels (labelModel baseMap mapPointModel)
open scoped unitInterval

noncomputable section

namespace TangleGeneral.FramedFunctions

/-- Forgetting the frames and the labels. -/
def forgetFrames (k n : ℕ) (L : Type) [TopologicalSpace L] :
    frameModel k n L ⟶ (labelModel (baseMap 0 k (n + 1))).diagram :=
  mapPointModel (ContinuousMap.const _ PUnit.unit) fun _ ↦ rfl

variable {k n : ℕ} {L : Type} [AddCommGroup L] [Module ℝ L] [TopologicalSpace L]
  [ContinuousSMul ℝ L]

/-- **Forgetting frames and labels is local**, as they form a contractible space. -/
theorem isLocal_forgetFrames : Local.IsLocal (forgetFrames k n L) :=
  Local.isLocal_of_levelwise fun d ↦
    isWeakEquivalence_contMapPoint (π := frameLabelPlane k n L) (π' := baseMap 0 k (n + 1))
      (ContinuousMap.const _ PUnit.unit) (fun _ ↦ rfl)
      ⟨fun _ ↦ (0, FrameChange.refl (n + 1)), continuous_const⟩ (fun _ ↦ rfl) (fun _ ↦ rfl)
      ⟨fun q ↦ ((q.1 : ℝ) • q.2.1, shrinkChange (n + 1) (q.1, q.2.2)), by fun_prop⟩
      (fun _ _ ↦ rfl) (fun x ↦ Prod.ext (zero_smul ℝ x.1) (shrinkChange_zero x.2))
      (fun x ↦ Prod.ext (one_smul ℝ x.1) (shrinkChange_one x.2)) fun i ↦ (d.unop i).len

end TangleGeneral.FramedFunctions
