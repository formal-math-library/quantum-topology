/-
Double point loops of immersed discs.
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.Homotopy.Path

/-!
# Double point loops

At a double point of an immersed disc one can leave along one sheet and return along the other one.
The loops obtained in this way are the obstruction to deforming the disc into an embedded one.

## Main definition

* `Published3.HasNullDoublePointLoops f`: the double point loops of the disc `f` are null-homotopic.
-/

open Metric

namespace Published3

variable {M : Type*} [TopologicalSpace M]

/-- The **double point loops are null-homotopic** in `M`, for a map `f` of the closed unit disc: if
`x` and `y` are points of the disc with the same image `p`, the image of the segment from `x` to
`y`, a loop at `p` that leaves `p` on the sheet of `x` and returns on the sheet of `y`, is
null-homotopic in `M`.  Since the disc is simply connected, every other path from `x` to `y` in the
disc gives a homotopic loop.

See more: cot-knot-concordance-whitney p.50
Convention: `f` is defined on the plane and only its values on the closed disc matter; the loop is based at the double point instead of at a base point of `M`, and for a disc no normal subgroup is divided out. -/
def HasNullDoublePointLoops (f : EuclideanSpace ℝ (Fin 2) → M) : Prop :=
  ∀ x ∈ closedBall 0 1, ∀ y ∈ closedBall 0 1, f x = f y → ∃ γ : Path (f x) (f x),
    (∀ t : unitInterval, γ t = f (AffineMap.lineMap x y (t : ℝ))) ∧ γ.Homotopic (Path.refl _)

end Published3
