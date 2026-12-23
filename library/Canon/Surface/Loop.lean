/-
Loops (simple closed curves) on smooth and on piecewise-linear surfaces.
-/
import Canon.Surface.SmoothLoop
import Canon.PL.Map

/-!
# Loops on surfaces

Simple closed curves live in a category: the smooth one or the piecewise-linear one, chosen once
for the surface at hand.  A loop of a smooth surface is a smoothly embedded circle
(`Surface.IsSmoothLoop`) and a loop of a piecewise-linear surface is a piecewise-linearly embedded
one.  Either way it is a subset, so it has no parametrisation and no orientation, and in either
category it is a simple closed curve in the topological sense (`Surface.IsSimpleClosedCurve`).

On a surface of finite type, a closed smooth surface without a finite set `V` of punctures, a
loop is trivial when it bounds a disc of that surface (`Surface.BoundsDisk`) and peripheral when
it bounds a disc of the closed surface with one puncture in it
(`Surface.IsPeripheralLoopAround`).

## Main definitions

* `Surface.SmoothOrPL I S`: a choice of the smooth or of the piecewise-linear category for `S`.
* `Surface.IsLoop c C`: the subset `C` is a loop of `S` in the category `c`.
-/

open Topology
open scoped Manifold ContDiff

namespace Surface

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]

/-- A choice of the category in which one works on `S`, charted over the model `I : H → E`:
`Sum.inl` says that the atlas of `S` is smooth and that one works smoothly, `Sum.inr` that it is
piecewise linear and that one works piecewise linearly. -/
abbrev SmoothOrPL (I : ModelWithCorners ℝ E H) (S : Type*) [TopologicalSpace S]
    [ChartedSpace H S] : Type :=
  PLift (IsManifold I ∞ S) ⊕ PLift (PL.IsPLManifold I S)

variable {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]

/-- A subset `C` of a surface `S` is a *loop*, or *simple closed curve*, in the category `c` fixed
for `S` if it is the image of an embedding of the standard circle in that category.  In the smooth
category this is a smooth embedding of `Circle`, so `C` is a `Surface.IsSmoothLoop`; in the
piecewise-linear category it is a piecewise-linear map, which is a topological embedding, of the
boundary `Metric.sphere (0 : ℝ × ℝ) 1` of the square `[-1, 1]²`.

The loop is the subset alone, without parametrisation or orientation.  A surface is modelled on
the plane or, if it has a boundary, on the half-plane; it may be disconnected or non-orientable.

See more: fkl-dimension-trace p.6
Convention: surfaces are Hausdorff; the standard PL circle is the boundary of a square; trivial and peripheral loops get no new notions: they are `Surface.BoundsDisk` in the punctured surface and `Surface.IsPeripheralLoopAround`; other dimensions are a default outside the source. -/
def IsLoop [T2Space S] : SmoothOrPL I S → Set S → Prop
  | .inl ⟨h⟩, C => let _ := h; IsSmoothLoop I C
  | .inr ⟨h⟩, C => let _ := h
    ∃ γ : Metric.sphere (0 : ℝ × ℝ) 1 → S, PL.IsPLMap I γ ∧ IsEmbedding γ ∧ Set.range γ = C

end Surface
