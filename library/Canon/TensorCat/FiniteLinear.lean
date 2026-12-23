/-
Finite linear categories over a field.
-/
import Canon.TensorCat.LocallyFiniteAbelian

/-!
# Finite linear categories

`TensorCat.IsFiniteLinear k C` says that a `k`-linear abelian category `C` is finite: it is
locally finite (its spaces of morphisms are finite dimensional and its objects have finite
length), every object is a quotient of a projective object, and there are finitely many simple
objects up to isomorphism. For an abelian category this is the class
`TensorCat.IsFiniteAbelian k C`, which is stated for linear categories that are not yet known
to be abelian.
-/

namespace TensorCat

open CategoryTheory

universe w v u

/-- A `k`-linear abelian category `C` is finite when it is locally finite, that is, the space
of morphisms between any two of its objects is finite dimensional over `k` and each of its
objects has finite length; it has enough projectives, that is, each of its objects `X` admits
an epimorphism `P ⟶ X` from a projective object `P`; and its simple objects fall into finitely
many isomorphism classes, that is, some finite list of simple objects contains an isomorphic
copy of every simple object.

See more: dsps-dualizable-tensor-categories p.38
See more: egno-tensor-categories p.26
See more: dsps-dualizable-tensor-categories p.38 -/
def IsFiniteLinear (k : Type w) [Field k] (C : Type u) [Category.{v} C] [Abelian C]
    [Linear k C] : Prop :=
  IsLocallyFiniteAbelian k C ∧ (∀ X : C, ∃ (P : C) (p : P ⟶ X), Projective P ∧ Epi p) ∧
    ∃ (n : ℕ) (S : Fin n → C), (∀ i, Simple (S i)) ∧ ∀ X : C, Simple X → ∃ i, Nonempty (X ≅ S i)

end TensorCat
