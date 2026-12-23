/-
Disoriented manifolds: piecewise oriented manifolds with a fringe along the seam.
-/
import Mathlib.Geometry.Manifold.VectorBundle.Tangent
import Mathlib.LinearAlgebra.Orientation

/-!
# Disoriented manifolds

Clark, Morrison and Walker repair the sign ambiguity of Khovanov homology by working with
tangles and surfaces which are oriented only piece by piece.  Where two pieces with different
orientations meet, the interface, called the disorientation seam, carries one more piece of
data: one of its two sides is preferred, and pictures show this by a fringe on that side.

## Main definition

* `Khovanov.DisorientedManifold`: a disorientation of a smooth manifold, that is, a seam, an
  orientation away from the seam which is reversed across it, and a fringe along it.
-/

open Set Topology Module Manifold
open scoped Manifold ContDiff

namespace Khovanov

/-- A **disorientation** of the smooth manifold `M`, which may have boundary and corners: a
piecewise orientation of `M` and a preferred normal direction along the locus where pieces of
different orientation meet.  A manifold with this structure is a disoriented manifold.

The data are the seam, a set of points of `M`; an orientation of the tangent space at every point
off the seam; and at every seam point a set of tangent vectors, the fringe, which is the open half
of the tangent space lying on the preferred side.  They obey two rules.

* Off the seam the orientation is continuous: near every such point there is a neighbourhood
  without seam points and a continuous frame on it which is positive at all of its points or at
  none.  So each piece into which the seam cuts `M` is an oriented domain.
* Near every seam point the seam is the zero set of a smooth function `φ` whose derivative is
  not zero at the seam points, so that the seam is a smooth hypersurface with the two sides
  `φ > 0` and `φ < 0`.  Both sides come arbitrarily close to every seam point; the orientation on
  one side is opposite to the orientation on the other, both compared with one continuous frame;
  and the fringe at a seam point is the set of tangent vectors on which the derivative of `φ` is
  positive.  The preferred side is thus the same all along a piece of the seam.

With an empty seam this is an orientation of `M`.

See more: clark-morrison-walker-functoriality p.8
Convention: the smooth category is chosen, the source fixing none, and every dimension is allowed (the source: 1 and 2); the seam is then a smooth hypersurface with a piece on each side, as a normal direction needs, and need not be transverse to the boundary; the empty seam is allowed. -/
structure DisorientedManifold {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] (I : ModelWithCorners ℝ E H) (M : Type*)
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] where
  /-- The disorientation seam: the points at which pieces of different orientation meet. -/
  seam : Set M
  /-- The orientation of the tangent space at a point off the seam. -/
  orient : ∀ x : M, x ∉ seam → Orientation ℝ (TangentSpace I x) (Fin (Module.finrank ℝ E))
  /-- The fringe at a seam point: the tangent vectors pointing to the preferred side. -/
  fringe : ∀ x : M, x ∈ seam → Set (TangentSpace I x)
  /-- Off the seam the orientation is continuous: near a point off the seam there are no seam
  points, and a continuous frame is positive everywhere or nowhere. -/
  exists_frame : ∀ x₀ : M, x₀ ∉ seam → ∃ U ∈ 𝓝 x₀, ∃ hU : ∀ x ∈ U, x ∉ seam,
    ∃ v : Fin (Module.finrank ℝ E) → M → TangentBundle I M, (∀ i, ContinuousOn (v i) U) ∧
      ∃ s : Bool, ∀ x (hx : x ∈ U), ∃ b : Basis (Fin (Module.finrank ℝ E)) ℝ (TangentSpace I x),
        (∀ i, (v i x).proj = x ∧ b i = (v i x).2) ∧ (b.orientation = orient x (hU x hx) ↔ s)
  /-- Near a seam point there is a smooth function `φ` such that: the seam is its zero set; its
  derivative is not zero at the seam points; the fringe is where its derivative is positive; the
  orientation agrees with a continuous frame on exactly one of the sides `φ > 0` and `φ < 0`; and
  every seam point is a limit of points of either side. -/
  exists_defining_function : ∀ x₀ ∈ seam, ∃ U ∈ 𝓝 x₀, ∃ φ : M → ℝ,
    ContMDiffOn I 𝓘(ℝ, ℝ) ∞ φ U ∧
    (∀ x ∈ U, φ x = 0 ↔ x ∈ seam) ∧
    (∀ x ∈ U, x ∈ seam → mfderiv I 𝓘(ℝ, ℝ) φ x ≠ 0) ∧
    (∀ x ∈ U, ∀ hx : x ∈ seam,
      fringe x hx = {v | @LT.lt ℝ _ 0 (mfderiv I 𝓘(ℝ, ℝ) φ x v)}) ∧
    (∃ v : Fin (Module.finrank ℝ E) → M → TangentBundle I M, (∀ i, ContinuousOn (v i) U) ∧
      ∃ s : Bool, ∀ x ∈ U, ∃ b : Basis (Fin (Module.finrank ℝ E)) ℝ (TangentSpace I x),
        (∀ i, (v i x).proj = x ∧ b i = (v i x).2) ∧
        ∀ hx : x ∉ seam, (b.orientation = orient x hx ↔ (0 < φ x ↔ s))) ∧
    (∀ x ∈ U, x ∈ seam →
      x ∈ closure {y | y ∈ U ∧ 0 < φ y} ∧ x ∈ closure {y | y ∈ U ∧ φ y < 0})

end Khovanov
