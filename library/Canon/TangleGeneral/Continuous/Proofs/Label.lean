import Canon.TangleGeneral.Continuous.Proofs.Path
import Canon.TangleGeneral.Labels.Proofs.Invariance

/-!
# Labels carried along changes of tangles

A label is a point `x` of a space over the planes with a path of planes ending at its plane.  It
follows a rescaling and a change of tangent spaces with the point kept, as the changed paths keep
their ends.

## Main definitions

* `TangleGeneral.Continuous.scaleLabel a z`: the label rescaled.
* `TangleGeneral.Continuous.followLabel z L h`: the label following a map of tangent spaces.
-/

open HigherBord Filter ContinuousLinearMap
open TangleGeneral.Labels (PathSpace)
open scoped Topology unitInterval

attribute [local instance] RealGrassmannian.topology

noncomputable section

namespace TangleGeneral.Continuous

variable {k n : ℕ} {X : Type} [TopologicalSpace X] {π : C(X, Plane k n)}

/-- A label with its path rescaled. -/
def scaleLabel (a : Fin (k + n) → ℝ) (z : PathSpace π) : PathSpace π :=
  ⟨(z.1.1, scalePath a z.1.2), (scalePath_end a z.1.2).trans z.2⟩

/-- Rescaling a label by one changes nothing. -/
theorem scaleLabel_one (z : PathSpace π) : scaleLabel 1 z = z :=
  Subtype.ext (Prod.ext rfl (scalePath_one _))

/-- Rescalings of labels are jointly continuous where the factors are positive. -/
theorem continuous_scaleLabel {Y : Type*} [TopologicalSpace Y] {a : Y → Fin (k + n) → ℝ}
    {z : Y → PathSpace π} (hac : Continuous a) (ha : ∀ y i, 0 < a y i) (hz : Continuous z) :
    Continuous fun y ↦ scaleLabel (a y) (z y) :=
  ((continuous_fst.comp (continuous_subtype_val.comp hz)).prodMk (continuous_scalePath hac ha
    (continuous_snd.comp (continuous_subtype_val.comp hz)))).subtype_mk _

/-- A label following an idempotent map of tangent spaces, injective on the one of its start. -/
def followLabel (z : PathSpace π) (L : EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + n)) →L[ℝ]
    EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + n))) (hL : IsIdempotentElem L)
    (h : ∀ v, (z.1.2 0).1 v = 0 → L v = 0 → v = 0) : PathSpace π :=
  ⟨(z.1.1, followPath z.1.2 L hL h), (followPath_end hL h).trans z.2⟩

/-- Where the map fixes the tangent space, the label is kept. -/
theorem followLabel_of_fixed (z : PathSpace π) {L : EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + n)) →L[ℝ]
    EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + n))} (hL : IsIdempotentElem L)
    (h : ∀ v, (z.1.2 0).1 v = 0 → L v = 0 → v = 0) (hfix : ∀ v, (z.1.2 0).1 v = 0 → L v = v) :
    followLabel z L hL h = z :=
  Subtype.ext (Prod.ext rfl (followPath_of_fixed hL h hfix))

/-- Followed labels are jointly continuous. -/
theorem continuous_followLabel {Y : Type*} [TopologicalSpace Y] {z : Y → PathSpace π}
    {L : Y → EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + n)) →L[ℝ] EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + n))}
    (hz : Continuous z) (hLc : Continuous L) (hL : ∀ y, IsIdempotentElem (L y))
    (h : ∀ y v, ((z y).1.2 0).1 v = 0 → L y v = 0 → v = 0) :
    Continuous fun y ↦ followLabel (z y) (L y) (hL y) (h y) :=
  ((continuous_fst.comp (continuous_subtype_val.comp hz)).prodMk (continuous_followPath
    (continuous_snd.comp (continuous_subtype_val.comp hz)) hLc hL h)).subtype_mk _

end TangleGeneral.Continuous
