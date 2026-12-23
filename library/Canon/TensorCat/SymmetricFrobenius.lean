/-
Symmetric Δ-separable Frobenius algebras in pivotal categories.
-/
import Canon.TensorCat.FRS.SpecialFrobenius
import Canon.TensorCat.Pivotal

/-!
# Δ-separable symmetric Frobenius algebras in a pivotal category

In a pivotal category the right dual of an object is also a left dual, through the inverse of
the pivotal isomorphism.  A form on an algebra therefore gives two morphisms to the dual; the
algebra is symmetric when they agree.  For the pivotal structure of a twist these are the two
morphisms of `TensorCat.IsSymmetricAlgebra`.

* `TensorCat.pairingMapPivotal A ε`: the morphism through the second coevaluation.
* `TensorCat.IsDeltaSeparableSymmetric A`: Δ-separable symmetric Frobenius algebras.
-/

universe v u

namespace TensorCat

open CategoryTheory MonoidalCategory MonObj ComonObj PivotalCategoryB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C]

/-- The coevaluation `𝟙 ⟶ Xᘁ ⊗ X` that makes the right dual of `X` a left dual in a pivotal
category. -/
def coevaluationPivotal (X : C) : 𝟙_ C ⟶ (Xᘁ : C) ⊗ X :=
  η_ (Xᘁ : C) ((Xᘁ : C)ᘁ : C) ≫ (Xᘁ : C) ◁ (pivotalIso X).inv

/-- The map `A ⟶ Aᘁ` of a form `ε` on an algebra through the coevaluation given by the pivotal
structure. -/
def pairingMapPivotal (A : C) [MonObj A] (ε' : A ⟶ 𝟙_ C) : A ⟶ (Aᘁ : C) :=
  (λ_ A).inv ≫ coevaluationPivotal A ▷ A ≫ (α_ (Aᘁ : C) A A).hom ≫
    (Aᘁ : C) ◁ (μ[A] ≫ ε') ≫ (ρ_ (Aᘁ : C)).hom

/-- A Frobenius algebra `A` in a pivotal category is **Δ-separable symmetric** when `Δ ≫ μ = 𝟙`
and the two morphisms `A ⟶ Aᘁ` that the pairing `μ ≫ ε` induces, through the coevaluation of the
dual and through the one given by the pivotal structure, are equal.

See more: kmrs-domain-walls-between p.9
Convention: duals are Mathlib's right duals, with evaluation `Aᘁ ⊗ A ⟶ 𝟙`; the zero algebra is not excluded. -/
structure IsDeltaSeparableSymmetric (A : C) [FrobeniusObj A] : Prop where
  /-- Δ-separability. -/
  comul_mul : Δ[A] ≫ μ[A] = 𝟙 A
  /-- Symmetry. -/
  symmetric : pairingMapRight A ε[A] = pairingMapPivotal A ε[A]

end TensorCat
