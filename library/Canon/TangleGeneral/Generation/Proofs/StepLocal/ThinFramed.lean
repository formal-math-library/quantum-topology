import Canon.TangleGeneral.Generation.Proofs.StepLocal.FramedIsolated
import Canon.TangleGeneral.Generation.Proofs.StepLocal.Models
import Canon.TangleGeneral.Generation.Proofs.StepLocal.SmallPieces

/-!
# Members with framed heights are thin

In the cut model of marked members with framed height no other point near a point of a member is
horizontal or has its height.  So every member is thin over its box trimmed by one half.

## Main results

* `TangleGeneral.Continuous.eventually_eq_framedCondition`: the isolation in the model.
* `TangleGeneral.Continuous.isThinWindow_half_framedCondition`: thinness.
-/

open CategoryTheory Simplicial Opposite Set Filter Canon.Bordism HigherBord
open TangleGeneral.Excision (CutModel)
open TangleGeneral.Generation (IsHorizontalIn timeHeight)
open scoped Topology

attribute [local instance] RealGrassmannian.topology

noncomputable section

namespace TangleGeneral.Continuous

variable {k : ℕ} {X : Type} [TopologicalSpace X] {π : C(X, Plane k 1)} {K : Fin (k + 1) → ℕ}

/-- In a family of members with framed height, near a point of a member no other point is
horizontal or has the same height. -/
theorem eventually_eq_framedCondition {P : Type} [TopologicalSpace P]
    {v : P → (markedCutModel (framedCondition k) π).Member K}
    (hv : (markedCutModel (framedCondition k) π).IsFamily v) {s : P}
    {e : Canon.Bordism.Ambient (k + 1)}
    (he : e ∈ ((markedCutModel (framedCondition k) π).base (v s)).part 0) :
    ∀ᶠ y in 𝓝 e, y ∈ ((markedCutModel (framedCondition k) π).base (v s)).part 0 →
      (IsHorizontalIn ((markedCutModel (framedCondition k) π).base (v s)) y → y = e) ∧
        (timeHeight y = timeHeight e → y = e) := by
  have hu : ∀ {q : P} {y : Canon.Bordism.Ambient (k + 1)},
      y ∈ ((markedCutModel (framedCondition k) π).base (v q)).part 0 →
        y ∈ (v q).base.union := fun hy ↦ mem_iUnion.2 ⟨0, hy⟩
  obtain ⟨z, -, hz⟩ := (isFamily_markedCutModel_iff.1 hv).exists_good (hu he)
  refine Generation.eventually_eq_of_isFramedAt
    ((markedCutModel (framedCondition k) π).isMemberFamily hv)
    (fun q y hy ↦ hv.1.fst_eq_zero q y (hu hy)) he (w := z.1.1.2) ?_
  refine hz.congr_nhds (Eventually.of_forall fun y hy ↦ ?_)
  change (e.1, y) ∈ (v s).base.union
  rw [hv.1.fst_eq_zero s e (hu he)]
  exact hu hy

/-- **Every member with framed height is thin** over its box trimmed by one half. -/
theorem isThinWindow_half_framedCondition
    (v : ((markedCutModel (framedCondition k) π).level K) _⦋0⦌) :
    CutModel.IsThinWindow (L := op ⦋0⦌) v (stdSimplex.vertex 0) (CutModel.halfLo v)
      (CutModel.halfHi v) :=
  CutModel.isThinWindow_half_of_isolated v fun _ he ↦ eventually_eq_framedCondition v.2 he

end TangleGeneral.Continuous
