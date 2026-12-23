/-
Braiding coefficients of simple objects with invertible objects.
-/
import Canon.TensorCat.InvertibleClasses
import Canon.TensorCat.Scalar
import Canon.TensorCat.Simples
import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-!
# Braiding coefficients

The double braiding of a simple object `X` with an invertible object `g` is a scalar, because
`g ⊗ X` is simple.  For fixed `X` these scalars are a character of the group of invertible objects.

## Main definitions

* `FurtherTheory.braidingCoefficient k b g`: the scalar `χ_b(g)`.
-/

universe w v u

namespace FurtherTheory

open CategoryTheory MonoidalCategory TensorCat

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C]

/-- The **braiding coefficient** `χ_b(g)` of a class `b` of simple objects with an element `g` of
the group of invertible objects: the scalar by which the double braiding of an object in `g` with
an object in `b` acts.

See more: bbc-spin-modular-categories p.16
See more: bbc-spin-modular-categories p.3
Convention: stated for every braided linear category over a field, where the double braiding need not be a scalar; the value is then `0`, which does not happen in a modular category over `ℂ`, as in the source. -/
noncomputable def braidingCoefficient (b : SimpleClass C) (g : InvertibleClasses C) : k :=
  let X := (fromSkeleton C).obj g
  endScalar k ((β_ X b.out).hom ≫ (β_ b.out X).hom)

end FurtherTheory
