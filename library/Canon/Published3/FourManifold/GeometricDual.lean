/-
Geometric duals of one member of a family of submanifolds.
-/
import Canon.Manifold.Intersection

/-!
# Geometric duals

In a 4-manifold a surface is a geometric dual of one surface of a family if it meets that surface
in exactly one point, transversally, and misses all the others.  Dual spheres and dual tori are
used to remove intersections: a sheet is tubed into a parallel copy of the dual of what it crosses.

## Main definition

* `Published3.IsGeometricDual IA IB I f i g`: the map `g` is a geometric dual of `f i`.
-/

open scoped Manifold

namespace Published3

variable {EA : Type*} [NormedAddCommGroup EA] [NormedSpace ℝ EA] {HA : Type*}
  [TopologicalSpace HA] (IA : ModelWithCorners ℝ EA HA)
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] {HB : Type*}
  [TopologicalSpace HB] (IB : ModelWithCorners ℝ EB HB)
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {ι : Type*} {A : ι → Type*} [∀ i, TopologicalSpace (A i)] [∀ i, ChartedSpace HA (A i)]
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The map `g` is a **geometric dual** of the member `f i` of a family of maps of surfaces to a
4-manifold: it meets `f i` in exactly one point, transversally, and misses all other members.

See more: cot-knot-concordance-whitney p.52; cot-knot-concordance-whitney p.56
Convention: the surfaces are given by maps, and one point means one pair of parameters; meant for smooth maps of surfaces to 4-manifolds, stated for maps of any manifolds to a manifold. -/
structure IsGeometricDual (f : ∀ i, A i → M) (i : ι) (g : B → M) : Prop where
  /-- The two maps are transverse. -/
  transverse : Manifold.Transverse IA IB I (f i) g
  /-- They meet exactly once. -/
  existsUnique : ∃! p : A i × B, f i p.1 = g p.2
  /-- The other members are missed. -/
  ne_of_ne : ∀ j, j ≠ i → ∀ a b, f j a ≠ g b

end Published3
