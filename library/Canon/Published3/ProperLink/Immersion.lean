/-
Proper immersions of compact 1-manifolds, given by arcs and closed curves.
-/
import Canon.Clasper.CurveSystem

/-!
# Proper immersions of arcs and circles

A compact oriented 1-manifold is a disjoint union of finitely many intervals and circles.  A map of
such a manifold to a manifold `M` with boundary is a curve system in the sense of
`Clasper.CurveParam`.  This file says when it is a proper immersion, that is, a smooth immersion
that meets the boundary of `M` exactly in the end points of the intervals, transversally.  Such maps
may have self-intersections of any kind: links (`Clasper.Link`) are the injective ones, and singular
links (`Clasper.SingularLink`) those whose self-intersections are finitely many transverse double
points.

## Main definitions

* `Published3.ProperLink.IsProperImmersion`: a system of arcs and closed curves is a proper
  immersion.
-/

open scoped Manifold ContDiff

namespace Published3.ProperLink

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {a c : ℕ}

/-- The system `S` of `a` arcs and `c` closed curves in the Hausdorff smooth manifold `M`, possibly
with boundary, is a *proper immersion* of the disjoint union of `a` intervals `[0, 1]` and `c`
circles: it is well defined on the circles `ℝ / 2πℤ`, smooth, and its velocity vanishes nowhere; the
arcs meet the boundary of `M` exactly in their end points and are not tangent to it there, and the
closed curves lie in the interior of `M`.  The curves may cross themselves and each other.

See more: fnop-foundations-four-manifolds p.13
See more: habiro-claspers p.46
Convention: the smooth category is meant, where an immersion has injective derivatives and a proper one is transverse to the boundary; the compact oriented 1-manifold is given by numbers `a` of intervals and `c` of circles. -/
structure IsProperImmersion (I : ModelWithCorners ℝ E H) (S : Clasper.CurveParam a c → M) :
    Prop where
  /-- The charts of the ambient space are smoothly compatible: it is a smooth manifold. -/
  isManifold : IsManifold I ∞ M
  /-- The ambient space is Hausdorff. -/
  t2Space : T2Space M
  /-- Parameters standing for the same point of a circle have the same image. -/
  eq_of_sameParam : ∀ x y, Clasper.SameParam x y → S x = S y
  /-- Each arc is a smooth map of the interval. -/
  contMDiff_arc : ∀ i : Fin a,
    ContMDiff (𝓡∂ 1) I ∞ fun t : Set.Icc (0 : ℝ) 1 => S (Sum.inl (i, t))
  /-- Each closed curve is a smooth map of the line. -/
  contMDiff_circle : ∀ j : Fin c, ContMDiff 𝓘(ℝ, ℝ) I ∞ fun s : ℝ => S (Sum.inr (j, s))
  /-- The velocity vanishes nowhere. -/
  velocity_ne_zero : ∀ x, Clasper.velocity I S x ≠ 0
  /-- The arcs end transversally on the boundary, and nothing else meets the boundary. -/
  isProper : Clasper.IsProper I S

end Published3.ProperLink
