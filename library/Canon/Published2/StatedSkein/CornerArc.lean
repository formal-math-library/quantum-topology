/-
Stated corner arcs at a boundary puncture of a surface.
-/
import Canon.Skein.ReducedStated

/-!
# Stated corner arcs

At a boundary puncture of an oriented surface two boundary edges meet: one of them arrives at the
puncture and the other one leaves it.  The corner arc at the puncture joins the two edges and cuts
off a small region around the puncture.  With states at its two ends it is a stated tangle, and the
bad arcs of the reduced stated skein algebra are the corner arcs with the states `-` and `+`.

## Main definitions

* `Published2.StatedSkein.IsCornerArc o ψ μ ν T`: the stated tangle `T` is the corner arc at the
  boundary puncture of the chart `ψ`, with the states `μ` and `ν`.
-/

namespace Published2.StatedSkein

open Skein
open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]

/-- The stated tangle `T` of the oriented surface `S` is the *corner arc* at the boundary puncture
of the chart `ψ` (`Skein.IsOrientedCorner`), with the state `μ` on the boundary edge that leaves the
puncture and the state `ν` on the boundary edge that arrives at it.

That is, `T` is isotopic to the image, under `ψ` and a smooth increasing change of heights, of the
standard arc `Skein.cornerArc` of the thickened half-plane: a vertical ribbon which goes
counterclockwise around the origin, from its end over `(0, -1)` to its end over `(0, 1)`.  The first
end has the state `μ` and the second one, which is the higher one, the state `ν`.

See more: costantino-le-stated-skein p.54
See more: karuo-korinman-semi-weight p.7
Convention: a corner arc is not trivial, as in the first source; the boundary is oriented outward normal first; if the two edges are one edge, the heights of the two ends increase along it. -/
def IsCornerArc (o : Manifold.Orientation I S) (ψ : EuclideanHalfSpace 2 → S) (μ ν : ℤˣ)
    (T : StatedSurfaceTangle I S) : Prop :=
  IsOrientedCorner o ψ ∧ ∃ (f : ℝ → ℝ) (T₀ : StatedSurfaceTangle I S), IsHeightChange f ∧
    T₀.1.1 = Prod.map ψ f '' cornerArc ∧
    T₀.1.2 = addEnds (fun _ => ∅) (Prod.map ψ f '' cornerStart) (Prod.map ψ f '' cornerEnd) μ ν ∧
    (Quot.mk _ T₀ : StatedTangle.Class I (I.boundary S) ℤˣ) = Quot.mk _ T

end Published2.StatedSkein
