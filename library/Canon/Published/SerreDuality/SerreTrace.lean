/-
Serre traces in a linear category.
-/
import Mathlib.CategoryTheory.Linear.Basic
import Mathlib.LinearAlgebra.Dual.Defs

/-!
# Serre traces

A Serre functor of a linear category over a field `k` is an endofunctor `S` with isomorphisms
`Hom(P, Y)* ≅ Hom(Y, S P)` that are natural in both objects.  For a fixed object `P` such a family
of isomorphisms amounts to one functional on `Hom(P, S P)`, its *Serre trace*.  This describes the
Serre functor one object at a time, also where it is not defined on the whole category.

## Main definitions

* `Published.SerreDuality.IsSerreTrace t`: the functional `t` on `Hom(P, Z)` makes `Z` the value of
  the Serre functor at `P`.
-/

namespace Published.SerreDuality

open CategoryTheory

/-- A `k`-linear functional `t` on `Hom(P, Z)` is a **Serre trace** when the object `Z` represents
the functor `Y ↦ Hom(P, Y)*` through it: for every object `Y`, the map that sends a morphism
`g : Y ⟶ Z` to the functional `h ↦ t (h ≫ g)` on `Hom(P, Y)` is a bijection from `Hom(Y, Z)` onto
the dual `Hom(P, Y)*`.  Then `Z` is the value at `P` of the Serre functor.

See more: rouquier-2-kac-moody p.14
See more: standard notion (Reiten and Van den Bergh, Noetherian hereditary abelian categories satisfying Serre
duality, arXiv:math/9911242, Proposition I.1.4; Ginzburg, Lectures on Noncommutative Geometry,
arXiv:math/0506603; Stacks Project, Tag 0FY6 (after Bondal and Kapranov, 1989))
See more: standard notion (Reiten, Van den Bergh, Noetherian hereditary abelian categories satisfying Serre duality, Proposition I.1.4)
Convention: the base is any commutative ring, usually a field; only the objects `P` and `Z` are given, so that the Serre functor need not be defined on the other objects. -/
def IsSerreTrace {k C : Type*} [CommRing k] [Category* C] [Preadditive C] [Linear k C] {P Z : C}
    (t : Module.Dual k (P ⟶ Z)) : Prop :=
  ∀ Y : C, Function.Bijective fun g : Y ⟶ Z => t ∘ₗ Linear.rightComp k P g

end Published.SerreDuality
