import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
import Mathlib.CategoryTheory.Monoidal.Functor
import Mathlib.LinearAlgebra.TensorPower.Basic
import Canon.BraidRep.Basic

/-!
# Coordinates of a monoidal functor to modules

A monoidal functor `F` from a monoidal category to the category of modules over a commutative
ring `R` carries the tensor power `X^{⊗k}` of an object to the `k`-fold tensor power of the
module `F X`: the structure isomorphisms `R ≅ F 𝟙` and `F X ⊗ F Y ≅ F (X ⊗ Y)` of `F`, used `k`
times, give a linear equivalence `F (X^{⊗k}) ≃ (F X)^{⊗k}`.  An isomorphism `φ : X^{⊗k} ≅ M`
then gives coordinates on `F M`: an element `a` of `F M` is read as the element
`a(φ)` of `(F X)^{⊗k}` that `F φ` carries to it.

For a two-dimensional topological field theory `F`, with `X` the circle and `M` a closed
one-manifold with `k` components, the isomorphisms `φ` of the bordism category from `k` circles
to `M` are the labelings of the components of `M`, and `a(φ)` is the coordinate of `a` at `φ`.

## Main definitions

* `TensorCat.coordinate F φ : F.obj M ≃ₗ[R] ⨂[R]^k (F.obj X)` for `φ : X^{⊗k} ≅ M`.

The target is Mathlib's tensor power indexed by `Fin k`; the index `0` stands for the leftmost
factor of `X^{⊗k} = X ⊗ (X ⊗ ⋯)`.
-/

namespace TensorCat

open CategoryTheory MonoidalCategory
open scoped TensorProduct

universe w v u

section Module

variable (R : Type u) [CommSemiring R] (A : Type v) [AddCommMonoid A] [Module R A]

/-- Adding a tensor factor on the left: the linear equivalence `A ⊗ A^{⊗k} ≃ A^{⊗(k+1)}` with
`a ⊗ (a₁ ⊗ ⋯ ⊗ a_k) ↦ a ⊗ a₁ ⊗ ⋯ ⊗ a_k`. The new factor takes the index `0` and the old
factors move up by one. -/
noncomputable def consEquiv (k : ℕ) : A ⊗[R] (⨂[R]^k A) ≃ₗ[R] ⨂[R]^(k + 1) A :=
  TensorProduct.congr
      (PiTensorProduct.subsingletonEquiv (R := R) (s := fun _ : Fin 1 => A) 0).symm
      (LinearEquiv.refl R (⨂[R]^k A)) ≪≫ₗ
    TensorPower.mulEquiv ≪≫ₗ TensorPower.cast R A (Nat.add_comm 1 k)

end Module

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {R : Type w} [CommRing R]

/-- The comparison isomorphism of a monoidal functor on tensor powers. For a monoidal functor
`F` to `R`-modules and an object `X`, this is the linear equivalence
`F (X^{⊗k}) ≃ (F X)^{⊗k}` built from the structure isomorphisms of `F`:

* for `k = 0` it is the inverse of `R ≅ F 𝟙`, followed by `R ≃ (F X)^{⊗0}`, `1 ↦` the empty
  tensor;
* for `k + 1` it is the inverse of `F X ⊗ F (X^{⊗k}) ≅ F (X ⊗ X^{⊗k})`, followed by the
  equivalence for `k` on the second factor and by `TensorCat.consEquiv`.

So the image of `μ (a₀ ⊗ μ (a₁ ⊗ ⋯ μ (a_{k-1} ⊗ ε 1)))` is the pure tensor
`a₀ ⊗ a₁ ⊗ ⋯ ⊗ a_{k-1}`. -/
noncomputable def tensorPowEquiv (F : C ⥤ ModuleCat.{w} R) [F.Monoidal] (X : C) :
    (k : ℕ) → F.obj (BraidRep.tensorPow X k) ≃ₗ[R] ⨂[R]^k (F.obj X)
  | 0 => (Functor.Monoidal.εIso F).symm.toLinearEquiv ≪≫ₗ
      (PiTensorProduct.isEmptyEquiv (Fin 0)).symm
  | k + 1 => (Functor.Monoidal.μIso F X (BraidRep.tensorPow X k)).symm.toLinearEquiv ≪≫ₗ
      TensorProduct.congr (LinearEquiv.refl R (F.obj X)) (tensorPowEquiv F X k) ≪≫ₗ
      consEquiv R (F.obj X) k

/-- The coordinate at a labeling. For a monoidal functor `F` to `R`-modules, an object `X` and
an isomorphism `φ : X^{⊗k} ≅ M` (a labeling of `M` by `k` copies of `X`), the coordinate of
`a ∈ F M` at `φ` is the element `a(φ)` of `(F X)^{⊗k}` obtained by applying the inverse of
`F φ : F (X^{⊗k}) ≅ F M` and then the comparison isomorphism
`TensorCat.tensorPowEquiv : F (X^{⊗k}) ≃ (F X)^{⊗k}`.  It is a linear equivalence, so `a` is
determined by its coordinate at any one labeling.

For a two-dimensional topological field theory `F` with `A = F (S¹)` this is the identification
of the value of `F` on `k` circles with `A^{⊗k}` which the monoidal structure gives (Kock,
3.1.12, where `M` is the union of `k` circles itself and `φ` is the identity).  For a closed
one-manifold `M` with `k` components and a labeling `φ` of its components by `k` circles it is
the coordinate `a(φ) ∈ A^{⊗k}` of `a ∈ F M` (Juhász, Section 4): the theory built there from `A`
has for `F M` the families of such coordinates, and `F d` for an isomorphism `d` moves the
coordinate at `φ` to the coordinate at `d ∘ φ`.

See more: kock-frobenius-algebras-2d-tqft-notes p.34
Convention: stated for any monoidal functor to modules and any isomorphism φ from the k-fold tensor power of an object X onto M: the inverse of F(φ), then the identification of F of the power with the tensor power of F(X), first factor at index 0; in the cited skeleton M is the power and φ the identity. -/
noncomputable def coordinate (F : C ⥤ ModuleCat.{w} R) [F.Monoidal] {X M : C} {k : ℕ}
    (φ : BraidRep.tensorPow X k ≅ M) : F.obj M ≃ₗ[R] ⨂[R]^k (F.obj X) :=
  (F.mapIso φ).symm.toLinearEquiv ≪≫ₗ tensorPowEquiv F X k

end TensorCat
