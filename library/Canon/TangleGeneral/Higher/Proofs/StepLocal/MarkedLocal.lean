import Canon.TangleGeneral.Continuous.Proofs.Marked.CutModel
import Canon.TangleGeneral.Continuous.Proofs.Marked.Model
import Canon.TangleGeneral.Continuous.Proofs.Marked.ThinMotion
import Canon.TangleGeneral.Higher.Proofs.StepLocal.Trimmable

/-!
# Marked members with at most one new point are local

The continuous families of the members marked by an open condition form Kan complexes and the
times determine the points of their members.  So for sparse new points the families with at most
one new point include locally in all: the thinning motion moves families with robust boundary to
trimmable members.

## Main results

* `TangleGeneral.Continuous.kanComplex_markedCutModel`.
* `TangleGeneral.Continuous.isLocal_atMostOneSub_markedCutModel`.
-/

open CategoryTheory Simplicial Opposite Canon.Bordism HigherBord
open TangleGeneral.Excision TangleGeneral.Excision.CutModel
open TangleGeneral.Local (IsLocal)
open scoped unitInterval

attribute [local instance] RealGrassmannian.topology

noncomputable section

namespace TangleGeneral.Continuous

variable {k n : ℕ} {V : Type} [TopologicalSpace V] {X : Type} [TopologicalSpace X]
  {π : C(X, Plane k n)} {G : MarkCondition k n V}

/-- The families of members marked by an open condition form Kan complexes. -/
theorem kanComplex_markedCutModel (hG : G.IsOpenCondition)
    (K : (Fin (k + n) → SimplexCategory)ᵒᵖ) :
    SSet.KanComplex ((markedCutModel G π).diagram.obj K) :=
  (markedModel G hG π fun i ↦ (K.unop i).len).kanComplex_cont

/-- **Marked members with at most one new point are local.** -/
theorem isLocal_atMostOneSub_markedCutModel (hG : G.IsOpenCondition)
    {S : ∀ {K : Fin (k + n) → ℕ},
      (markedCutModel G π).Member K → Canon.Bordism.Ambient (k + n) → Prop}
    (hS : (markedCutModel G π).IsRegridInvariant S) (hsp : (markedCutModel G π).IsSparse S) :
    IsLocal ((markedCutModel G π).atMostOneSub S hS).ι :=
  isLocal_atMostOneSub_ι hS hsp (fun hv s ↦ injOn_snd_markedCutModel hv s 0)
    (kanComplex_markedCutModel hG) fun hthin _ _ x hx ↦
      exists_marked_trimming_motion hG
        (isLocalInParameter_stageTower isLocalInParameter_smallBase _)
        (hasMargin_stageTower_atMostOneSub hS hsp) hthin x hx

end TangleGeneral.Continuous
