/-
Loops on a smooth surface: smoothly embedded circles, as subsets.
-/
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Geometry.Manifold.MFDeriv.Defs

/-!
# Loops on a smooth surface

A *loop*, or simple closed curve, on a surface `S` is a subset of `S` that is the image of an
embedding of the standard circle, taken without orientation and without parametrisation.  On a
smooth surface the embedding is smooth.  The surface may have a boundary, and it need be neither
connected nor orientable.

The definition is stated for a smooth manifold of any dimension; a surface is a manifold of
dimension two, modelled on the plane or, if it has a boundary, on the closed half-plane.

`Surface.IsSimpleClosedCurve` is the topological notion, the image of a topological embedding
of the circle, and `Surface.IsSmoothSimpleClosedCurve` is the notion of a smooth loop in the
interior of a surface modelled on the half-plane, given by a periodic curve on the line.

## Main definition

* `Surface.IsSmoothLoop I C`: the subset `C` is the image of a smooth embedding of the circle.
-/

open scoped Manifold ContDiff

namespace Surface

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S]

/-- The subset `C` of the smooth manifold `S`, a surface when `S` has dimension two, is a *loop*
(a smooth simple closed curve): a submanifold of `S` diffeomorphic to the standard circle, given
as the image of a smooth embedding of the unit circle `Circle` of `ℂ`.  The embedding is a smooth
injective map `γ : Circle → S` whose differential is injective at every point.  The loop is the
subset: it carries neither a parametrisation nor an orientation.

See more: fkl-dimension-trace p.6, lines 42-44
Convention: loops are defined on any Hausdorff smooth manifold, with or without boundary (finite-type surfaces in the source), and may meet the boundary; a submanifold diffeomorphic to the circle is written as the image of an injective immersion of the circle, a topological embedding as the circle is compact. -/
def IsSmoothLoop (I : ModelWithCorners ℝ E H) [T2Space S] [IsManifold I ∞ S] (C : Set S) :
    Prop :=
  ∃ γ : Circle → S, ContMDiff (𝓡 1) I ∞ γ ∧ Function.Injective γ ∧
    (∀ z, Function.Injective (mfderiv (𝓡 1) I γ z)) ∧ Set.range γ = C

end Surface
