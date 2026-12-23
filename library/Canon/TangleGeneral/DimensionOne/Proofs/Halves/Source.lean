import Canon.HigherCat.Cell
import Canon.TangleGeneral.DimensionOne.Proofs.BaseValues.TimedSlices
import Canon.TangleGeneral.DimensionOne.Proofs.Halves.Margins

/-!
# The halves of zigzags as configurations with margins

A half of a zigzag is drawn in one cell of the last time from points in the space: a point of
colour `inl b` is a strand labelled by the end on the side `b` of a turn, one of colour `inr up` an
extremum, a minimum for `up = true`, with its radius.  The configurations of these points with
margins, times the selections of the cell of the time, are the source of the halves.  Their faces
are those over the ends of the time and those with strands alone.

## Main definitions

* `TangleGeneral.DimensionOne.HalfColour`: the colours of the points.
* `TangleGeneral.DimensionOne.halfSource k`: the configurations times the cell of the time.
* `TangleGeneral.DimensionOne.halfFaces k`: those at an end of the time or with strands alone.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherBord HigherTangle
open TangleGeneral.Slices (forgetTime)
open TangleGeneral.Local (Diagram Sub)

attribute [local instance] RealGrassmannian.topology

noncomputable section

namespace TangleGeneral.DimensionOne

/-- The colours: strands of either end, `inl b`, and extrema, `inr up`. -/
abbrev HalfColour : Type :=
  Bool ⊕ Bool

variable (k : ℕ)

/-- The one plane of dimension zero over the colours of the halves. -/
abbrev halfPlanes :
    C(HalfColour, RealGrassmannian (0 + k) (EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + 0)))) :=
  ContinuousMap.const _ (basePoint 0 k 0)

/-- The selections of the interval of the time. -/
abbrev timeCell : SimplexCategoryᵒᵖ ⥤ SSet.{0} :=
  (yoneda.obj ⦋1⦌ ⋙ uliftFunctor.{0, 0}) ⋙ SimplicialObject.const (Type 0)

/-- **The source of the halves.** -/
abbrev halfSource : Diagram (k + (0 + 1)) :=
  (forgetTime k 0 ⋙ (marginSub (halfPlanes k)).toDiagram) ⊗ (lastTime k 0 ⋙ timeCell)

variable {k}

/-- A configuration has strands alone. -/
def HasStrandsAlone {K : Fin (k + 0) → ℕ} {l : ℕ}
    (σ : Labels.LabelledSimplex (withRadius (halfPlanes k)) K l) : Prop :=
  ∀ q, (σ.label q).1.isLeft = true

variable (k) in
/-- **The faces of the source**: a selection missing an end of the time, or strands alone. -/
def halfFaces : Sub (halfSource k) :=
  Sub.ofMem (fun z ↦ ¬ Function.Surjective z.2.down.toOrderHom ∨ HasStrandsAlone z.1.1)
    (fun _ _ h ↦ h.imp id fun h _ ↦ h _)
    fun a _ _ h ↦ h.imp
      (fun h hs ↦ h fun y ↦ let ⟨x, hx⟩ := hs y; ⟨(a.unop (Fin.last (k + 0))).toOrderHom x, hx⟩)
      fun h _ ↦ h _

end TangleGeneral.DimensionOne
