import Canon.TangleGeneral.Higher.Proofs.StepLocal.MarkedLocal
import Canon.TangleGeneral.Higher.Proofs.StepLocal.OneMinimum

/-!
# Marked members with one extremum are local, in every dimension

For an open condition on marks under which the height has stable extrema, the families each
member of which has one extremum of a sign include locally in all families of marked members: the
thinning motion keeps the condition and makes every member trimmable.

## Main results

* `TangleGeneral.Higher.isLocal_oneExtremumSub_markedCutModel`.
-/

open CategoryTheory Simplicial Opposite
open TangleGeneral.Continuous TangleGeneral.Excision TangleGeneral.Excision.CutModel
open TangleGeneral.Local (IsLocal)

attribute [local instance] RealGrassmannian.topology

noncomputable section

namespace TangleGeneral.Higher

variable {k n : ℕ} {V : Type} [TopologicalSpace V] {X : Type} [TopologicalSpace X]
  {π : C(X, Plane k (n + 1))} {G : MarkCondition k (n + 1) V} {ε : ℝ}

/-- **Marked members with one extremum are local.** -/
theorem isLocal_oneExtremumSub_markedCutModel (hG : G.IsOpenCondition)
    (hM : (markedCutModel G π : CutModel (n + 1) (k + n + 1)).HasStableExtrema)
    (hε : ε = 1 ∨ ε = -1) :
    IsLocal ((markedCutModel G π : CutModel (n + 1) (k + n + 1)).oneExtremumSub ε).ι :=
  isLocal_oneExtremumSub_ι hM hε (fun hv s ↦ injOn_snd_markedCutModel hv s 0)
    (kanComplex_markedCutModel hG) fun hthin _ _ x hx ↦
      exists_marked_trimming_motion hG
        (isLocalInParameter_stageTower isLocalInParameter_smallBase _)
        (hasMargin_lastStage_oneExtremumSub hM hε) hthin x hx

end TangleGeneral.Higher
