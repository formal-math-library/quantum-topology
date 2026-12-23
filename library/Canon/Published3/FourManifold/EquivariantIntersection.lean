/-
Equivariant intersection numbers of surfaces that lift to a covering.
-/
import Canon.Manifold.Intersection

/-!
# Equivariant intersection numbers

Two surfaces in a 4-manifold `N` that lift to a regular covering have an intersection number with
values in the integral group ring of the group of deck transformations.  Its coefficient at a deck
transformation `x` counts the common points at which the first lift meets the translate by `x` of
the second one.

## Main definitions

* `Published3.FourManifold.equivariantIntersectionNumber`: the coefficient at `x`.
-/

open scoped Manifold

noncomputable section

namespace Published3.FourManifold

variable {EA : Type*} [NormedAddCommGroup EA] [NormedSpace ℝ EA] [FiniteDimensional ℝ EA]
  {HA : Type*} [TopologicalSpace HA] {IA : ModelWithCorners ℝ EA HA}
  {A : Type*} [TopologicalSpace A] [ChartedSpace HA A] [IsManifold IA 1 A]
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB 1 B]
  {EN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN]
  {HN : Type*} [TopologicalSpace HN] {IN : ModelWithCorners ℝ EN HN}
  {N : Type*} [TopologicalSpace N] [ChartedSpace HN N] [IsManifold IN 1 N]
  {Y G : Type*} [SMul G Y]

/-- The coefficient at `x` of the **equivariant intersection number** `λ(f, g) ∈ ℤ[G]` of two
surfaces in an oriented 4-manifold `N`.  Here `p : Y → N` is a regular covering with group of deck
transformations `G`, and the surfaces are given by their lifts `f'` and `g'` to `Y`.  The
coefficient is the sum of the signs of the common points `p (f' a) = p (g' b)` with
`f' a = x • g' b`.

See more: cot-knot-concordance-whitney p.51
Convention: the group element of a common point is read off from the lifts, which stand for the whiskers of the source; any oriented manifolds may take the place of the surfaces and of `N`, and the defaults are those of the integral intersection number. -/
def equivariantIntersectionNumber (oA : Manifold.Orientation IA A) (oB : Manifold.Orientation IB B)
    (oN : Manifold.Orientation IN N) (p : Y → N) (f' : A → Y) (g' : B → Y) (x : G) : ℤ :=
  ∑ᶠ z ∈ {z : A × B | f' z.1 = x • g' z.2},
    Manifold.intersectionSign oA oB oN (p ∘ f') (p ∘ g') z.1 z.2

end Published3.FourManifold
