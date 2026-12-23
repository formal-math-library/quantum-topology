import Canon.Manifold.Intersection

/-!
# Immersions with a single double point

Whitney found immersions of `ℝⁿ` in `ℝ²ⁿ` that have exactly one double point, at which the two
sheets are transverse.  Inserted into an immersion of an `n`-manifold they change the number of its
double points by one.

## Main definition

* `Published2.HasSingleDoublePoint I J f q`: the immersion `f` has `q` as its only double point.
-/

open scoped ContDiff Manifold

namespace Published2

/-- The map `f` between smooth manifolds is an *immersion with a single double point* `q`, which is
transverse: it is smooth with injective differentials; just two points are mapped to `q`, and the
images of the differentials at these two points span the tangent space at `q`; apart from them `f`
is injective.

Original citation: Whitney, The self-intersections of a smooth n-manifold in 2n-space.
See more: standard notion (Benedetti, Lectures on Differential Topology, arXiv:1907.10297, Section 7.7 (after
Whitney, 1944); Ranicki, Algebraic and Geometric Surgery) -/
structure HasSingleDoublePoint {E H A F G N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [TopologicalSpace A] [ChartedSpace H A]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace G] (J : ModelWithCorners ℝ F G)
    [TopologicalSpace N] [ChartedSpace G N] (f : A → N) (q : N) : Prop where
  /-- The map is smooth. -/
  contMDiff : ContMDiff I J ∞ f
  /-- The map is an immersion. -/
  injective_mfderiv (a : A) : Function.Injective (mfderiv I J f a)
  /-- Over `q` there are two points, and the two sheets of `f` are transverse there. -/
  exists_pair : ∃ a b, a ≠ b ∧ f ⁻¹' {q} = {a, b} ∧
    Function.Surjective (Manifold.sumDeriv I I J f f a b)
  /-- There is no other double point. -/
  injOn_compl : Set.InjOn f (f ⁻¹' {q})ᶜ

end Published2
