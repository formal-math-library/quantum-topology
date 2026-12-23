import Canon.Topology.Covering.InfiniteCyclicCover
import Canon.Topology.ThreeManifold.FiberedClass
import Mathlib.CategoryTheory.Comma.Over.Basic
import Mathlib.Topology.Category.TopCat.Basic

/-!
# The infinite cyclic cover of a knot complement

For a knot, given as a map `f` from the circle, and a map `φ` from its complement to the circle
`ℝ / ℤ` that is onto on fundamental groups, the infinite cyclic cover of the complement is the
fibre product of `φ` with the quotient map of the line, a subspace of the product of the
complement and the line, together with its projection to the complement. It is given as a space
over the complement, that is, as an object of `CategoryTheory.Over`.
-/

/-- The infinite cyclic cover of the complement of a knot `f : S¹ → Y`, for a base point `x₀` of
the complement and a continuous map `φ` from the complement to the circle `ℝ / ℤ` whose induced
homomorphism from the fundamental group at `x₀` to the integers is onto. It is the fibre product
of `φ` with the quotient map of the line onto the circle, as a space over the complement: its
total space `.left` is the subspace of `(Set.range f)ᶜ × ℝ` of the pairs `(p, r)` with
`φ p = r mod 1`, and its structure map `.hom` is the covering projection `(p, r) ↦ p`.

The down shift `(p, r) ↦ (p, r - 1)` of the cover is
`ContinuousMap.infiniteCyclicCover.downShift φ.1`. Its inverse, the up shift, is the covering
transformation that is usually written `t`. The cover depends on `φ` alone: the base point enters
only the condition on `φ`, which does not depend on it when the complement is path connected.

See more: standard textbooks

Convention: `f` is any map from the unit circle to any space `Y`, the source's knot in the 3-sphere being one case; the complement `(Set.range f)ᶜ` has the subspace topology, and the circle `ℝ / ℤ` is `AddCircle (1 : ℝ)`. -/
def knotInfiniteCyclicCover {Y : Type*} [TopologicalSpace Y] (f : Circle → Y)
    (x₀ : ↥(Set.range f)ᶜ)
    (φ : {φ : C(↥(Set.range f)ᶜ, AddCircle (1 : ℝ)) //
      Function.Surjective (Circle.inducedClassOfMap
        ((AddCircle.homeomorphCircle (one_ne_zero : (1 : ℝ) ≠ 0) :
          C(AddCircle (1 : ℝ), Circle)).comp φ) x₀)}) :
    CategoryTheory.Over (TopCat.of ↥(Set.range f)ᶜ) :=
  CategoryTheory.Over.mk (TopCat.ofHom (ContinuousMap.infiniteCyclicCover.proj φ.1))

namespace knotInfiniteCyclicCover

variable {Y : Type*} [TopologicalSpace Y] {f : Circle → Y} {x₀ : ↥(Set.range f)ᶜ}

/-- The coordinates `(p, r)` of a point of the infinite cyclic cover of a knot complement: the
inclusion of the total space in the product of the complement and the line. -/
def coord {φ} (z : (knotInfiniteCyclicCover f x₀ φ).left) : ↥(Set.range f)ᶜ × ℝ :=
  z.1

end knotInfiniteCyclicCover
