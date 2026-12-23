/-
The regular object of a finite tensor category.
-/
import Canon.TensorCat.FPdim
import Mathlib.CategoryTheory.Preadditive.Projective.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basic

/-!
# The regular object of a finite tensor category

In a finite tensor category `C` every simple object `X` has a projective cover `P_X`, which is
an indecomposable projective object. The free abelian group on the isomorphism classes of
indecomposable projective objects is `K₀(C)`, the elements of `K₀(C) ⊗ ℂ` are the virtual
projective objects of `C`, and the regular object of `C` is the virtual projective object
`R_C = ∑ FPdim(X) [P_X]`, with one term for each isomorphism class of simple objects `X`.

## Main definitions

* `TensorCat.IndecProjectiveClass C`: the isomorphism classes of indecomposable projective
  objects of `C`, with `IndecProjectiveClass.mk P h` the class of such an object.
* `TensorCat.coverClass X`: the class `[P_X]` in `K₀(C)` of the projective cover of `X`.
* `TensorCat.regularObject C`: the regular object `R_C` of `C`.
-/

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorProduct

universe v u

section Classes

variable (C : Type u) [Category.{v} C] [HasZeroMorphisms C] [HasBinaryBiproducts C]

/-- Two indecomposable projective objects are related when they are isomorphic. -/
def indecProjectiveSetoid : Setoid {P : C // Projective P ∧ Indecomposable P} where
  r P Q := Nonempty (P.1 ≅ Q.1)
  iseqv := ⟨fun _ => ⟨Iso.refl _⟩, fun ⟨e⟩ => ⟨e.symm⟩, fun ⟨e⟩ ⟨f⟩ => ⟨e ≪≫ f⟩⟩

/-- The isomorphism classes of indecomposable projective objects of `C`: the quotient of
the projective objects that are not zero and are not the direct sum of two objects other than
zero by the relation of being isomorphic. The free abelian group on this set is the group
`K₀(C)` of a finite abelian category `C`. -/
def IndecProjectiveClass : Type u :=
  Quotient (indecProjectiveSetoid C)

variable {C} in
/-- The isomorphism class `[P]` of an indecomposable projective object `P`. -/
def IndecProjectiveClass.mk (P : C) (h : Projective P ∧ Indecomposable P) :
    IndecProjectiveClass C :=
  Quotient.mk (indecProjectiveSetoid C) ⟨P, h⟩

end Classes

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C] [HasBinaryBiproducts C]

open Classical in
/-- The class `[P_X]` of the projective cover of an object `X`, as a basis element of the
free abelian group `K₀(C)` on the isomorphism classes of indecomposable projective objects. A
projective cover of `X` is an epimorphism `p : P ⟶ X` from a projective object that is
essential: a morphism `q` to `P` is an epimorphism as soon as `q ≫ p` is one. In a finite
abelian category a simple object has one, any two are isomorphic, and they are
indecomposable. The value is `0` for an object without indecomposable projective cover. -/
noncomputable def coverClass (X : C) : IndecProjectiveClass C →₀ ℤ :=
  if h : ∃ (P : C) (p : P ⟶ X), (Projective P ∧ Indecomposable P) ∧ Epi p ∧
      ∀ (Q : C) (q : Q ⟶ P), Epi (q ≫ p) → Epi q
  then Finsupp.single (IndecProjectiveClass.mk h.choose h.choose_spec.choose_spec.1) 1 else 0

variable (C) [MonoidalCategory C] in
/-- The **regular object** `R_C` of a finite tensor category `C`: the sum
`∑ FPdim(X) [P_X]` over the isomorphism classes of simple objects `X` of `C`, where `P_X` is
the projective cover of `X` and `FPdim(X)` the Frobenius–Perron dimension of `X`. It is a
virtual projective object of `C`, that is, an element of `K₀(C) ⊗ ℂ`, where `K₀(C)` is the
free abelian group on the isomorphism classes of indecomposable projective objects of `C`.

Convention: written for every monoidal category with zero morphisms and binary biproducts: a simple object without indecomposable projective cover contributes `0`, and the sum is `0` when infinitely many terms are not `0`; in a finite tensor category neither default is reached and the choices do not matter.

See more: egno-tensor-categories p.137
See more: egno-tensor-categories p.137
See more: egno-tensor-categories p.28 -/
noncomputable def regularObject : (IndecProjectiveClass C →₀ ℤ) ⊗[ℤ] ℂ :=
  ∑ᶠ a : SimpleClass C, coverClass a.out ⊗ₜ[ℤ] ((FPdim a.out : ℝ) : ℂ)

end TensorCat
