/-
The Frobenius–Perron dimension of a finite tensor category.
-/
import Canon.TensorCat.FPdim
import Mathlib.CategoryTheory.Preadditive.Projective.Basic

/-!
# The Frobenius–Perron dimension of a finite tensor category

In a finite tensor category every simple object `X` has a projective cover `P_X`, and the
Frobenius–Perron dimension of the category is the sum of the products
`FPdim(X) · FPdim(P_X)`, one for each isomorphism class of simple objects. For a fusion
category every simple object is its own projective cover, and the number is `∑ FPdim(X)²`,
taken over the classes of simple objects.

## Main definitions

* `TensorCat.coverFPdim X`: the Frobenius–Perron dimension of the projective cover of `X`.
* `TensorCat.finiteFPdim C`: the Frobenius–Perron dimension of the finite tensor
  category `C`.
-/

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe v u

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C] [MonoidalCategory C]

open Classical in
/-- The Frobenius–Perron dimension of the projective cover of an object `X`. A projective
cover of `X` is an epimorphism `p : P ⟶ X` from a projective object that is essential: a
morphism `q` to `P` is an epimorphism as soon as `q ≫ p` is one. In a finite abelian category
every object has one, and any two are isomorphic, so that they have the same Frobenius–Perron
dimension. The value is `0` for an object without projective cover. -/
noncomputable def coverFPdim (X : C) : ℝ :=
  if h : ∃ (P : C) (p : P ⟶ X), Projective P ∧ Epi p ∧
      ∀ (Q : C) (q : Q ⟶ P), Epi (q ≫ p) → Epi q then FPdim h.choose else 0

variable (C) in
/-- The **Frobenius–Perron dimension** `FPdim(C)` of a finite tensor category `C`: the sum
`∑ FPdim(X) · FPdim(P_X)` over the isomorphism classes of simple objects `X` of `C`, where
`P_X` is the projective cover of `X`. It is the value of `FPdim`, extended linearly to formal
real combinations of objects, on the regular object `∑ FPdim(X) P_X` of `C`.

Convention: written for every monoidal category with zero morphisms: a simple object without projective cover contributes `0`, and the sum is `0` when infinitely many terms are not `0`; in a finite tensor category neither default is reached, and the choices of simple object and of cover do not matter.

See more: egno-tensor-categories p.137
See more: egno-tensor-categories p.137 -/
noncomputable def finiteFPdim : ℝ :=
  ∑ᶠ a : SimpleClass C, FPdim a.out * coverFPdim a.out

end TensorCat
