/-
The irreducible components of the horizontal root system and the factors of horizontal elements.
-/
import Canon.Published3.Coxeter.HorizontalRoot

/-!
# Horizontal components

The horizontal root system of a Coxeter element `w` of an irreducible affine Coxeter group is a
disjoint union of at most three irreducible root systems, which are orthogonal to each other.
Reflections in roots of different components commute, and so a product of horizontal reflections
splits into factors, one in each component.  In this way the horizontal elements of the interval
`[1, w]` are products of elements of the components.

## Main definitions

* `Published3.Coxeter.horizontalComponent M w x`: the irreducible component of a horizontal root
  `x`.
* `Published3.Coxeter.IsHorizontalFactor M w x u y`: the element `y` is the factor of `u` in the
  component of `x`.
-/

namespace Published3.Coxeter

variable {B : Type*} [Fintype B] [DecidableEq B] (M : CoxeterMatrix B)

/-- The **irreducible component** of the horizontal root system of `w` that contains the horizontal
root `x`: the roots to which a chain of horizontal roots leads from `x` in which no root is
orthogonal to the next one.  The inner product of a root `z` and the root `(β, ·)` is `z β`.

See more: paolini-salvetti-proof-k-i p.29 -/
def horizontalComponent (w : M.Group) (x : Module.Dual ℝ (B → ℝ)) : Set (Module.Dual ℝ (B → ℝ)) :=
  {y | Relation.ReflTransGen (fun z z' => z ∈ horizontalRootSystem M w ∧
    z' ∈ horizontalRootSystem M w ∧ ∃ β, bilinearForm M β = z' ∧ z β ≠ 0) x y}

/-- The element `y` is the **factor** of the horizontal element `u` in the irreducible component of
the horizontal root `x`: it is a product of reflections in the directions of this component, and `u`
is the product of `y` and of reflections in the directions of the other components.

See more: paolini-salvetti-proof-k-i p.29 -/
def IsHorizontalFactor (w : M.Group) (x : Module.Dual ℝ (B → ℝ)) (u y : M.Group) : Prop :=
  y ∈ Subgroup.closure (reflection M '' rootsAlong M (horizontalComponent M w x)) ∧
    y⁻¹ * u ∈ Subgroup.closure
      (reflection M '' rootsAlong M (horizontalRootSystem M w \ horizontalComponent M w x))

end Published3.Coxeter
