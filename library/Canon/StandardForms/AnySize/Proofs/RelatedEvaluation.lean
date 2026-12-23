import Canon.Lemmas.CategoryTheory.TensorInverse
import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-!
# Evaluations with a twisted coevaluation as right adjoint, under braided functors

Let a relation between opposite morphisms be stable under isomorphisms of the ends.  If it holds for
the evaluation and a twisted coevaluation of one dual of an object, it holds for every dual; and a
braided functor has it between the images of these morphisms as soon as it holds for some dual of
the image.

## Main results

* `StandardForms.AnySize.related_map_evaluation`
-/

open CategoryTheory MonoidalCategory
open Functor.LaxMonoidal Functor.OplaxMonoidal

namespace StandardForms.AnySize

universe v v' u u'

variable {D : Type u} [Category.{v} D] [MonoidalCategory D] [BraidedCategory D]
  {D' : Type u'} [Category.{v'} D'] [MonoidalCategory D'] [BraidedCategory D']
  {R : ∀ {a b : D'}, (a ⟶ b) → (b ⟶ a) → Prop}
  (hR : ∀ {a b a' b' : D'} (i : a' ≅ a) (j : b ≅ b') {f : a ⟶ b} {g : b ⟶ a}, R f g →
    R (i.hom ≫ f ≫ j.hom) (j.inv ≫ g ≫ i.inv))

include hR

/-- The dual does not matter for the relation of its evaluation to a twisted coevaluation. -/
theorem related_evaluation_of_exactPairing {x y y' : D'} (p : ExactPairing x y)
    (p' : ExactPairing x y') {S : x ⟶ x}
    (h : R ((β_ x y).hom ≫ p.evaluation') (p.coevaluation' ≫ S ▷ y)) :
    R ((β_ x y').hom ≫ p'.evaluation') (p'.coevaluation' ≫ S ▷ y') := by
  have k := hR (whiskerLeftIso x (rightDualIso p' p)) (Iso.refl _) h
  have e₁ : (whiskerLeftIso x (rightDualIso p' p)).hom ≫ ((β_ x y).hom ≫ p.evaluation') ≫
      (Iso.refl (𝟙_ D')).hom = (β_ x y').hom ≫ p'.evaluation' := by
    rw [← ExactPairing.rightDualIso_hom_whiskerRight_evaluation p' p]
    simp
  have e₂ : (Iso.refl (𝟙_ D')).inv ≫ (p.coevaluation' ≫ S ▷ y) ≫
      (whiskerLeftIso x (rightDualIso p' p)).inv = p'.coevaluation' ≫ S ▷ y' := by
    rw [← ExactPairing.coevaluation_whiskerLeft_rightDualIso_hom p p']
    simp only [Category.assoc, whisker_exchange, Iso.refl_inv, Category.id_comp]
    rfl
  rwa [e₁, e₂] at k

/-- A braided functor has the relation between the images of an evaluation and of a twisted
coevaluation as soon as it holds for some dual of the image. -/
theorem related_map_evaluation (F : D ⥤ D') [F.Braided] {x y : D} (p : ExactPairing x y)
    {S : x ⟶ x} {y' : D'} (p' : ExactPairing (F.obj x) y')
    (h : R ((β_ (F.obj x) y').hom ≫ p'.evaluation') (p'.coevaluation' ≫ F.map S ▷ y')) :
    R (F.map ((β_ x y).hom ≫ p.evaluation')) (F.map (p.coevaluation' ≫ S ▷ y)) := by
  let q : ExactPairing (F.obj x) (F.obj y) :=
    @Functor.Monoidal.mapExactPairing _ _ _ _ _ _ F _ x y p
  have k := hR (Functor.Monoidal.μIso F x y).symm (Functor.Monoidal.εIso F)
    (related_evaluation_of_exactPairing hR p' q h)
  have e₁ : (Functor.Monoidal.μIso F x y).symm.hom ≫ ((β_ (F.obj x) (F.obj y)).hom ≫
      q.evaluation') ≫ (Functor.Monoidal.εIso F).hom = F.map ((β_ x y).hom ≫ p.evaluation') := by
    change δ F x y ≫ ((β_ (F.obj x) (F.obj y)).hom ≫ μ F y x ≫ F.map p.evaluation' ≫ η F) ≫
      ε F = _
    simp
  have e₂ : (Functor.Monoidal.εIso F).inv ≫ (q.coevaluation' ≫ F.map S ▷ F.obj y) ≫
      (Functor.Monoidal.μIso F x y).symm.inv = F.map (p.coevaluation' ≫ S ▷ y) := by
    change η F ≫ ((ε F ≫ F.map p.coevaluation' ≫ δ F x y) ≫ F.map S ▷ F.obj y) ≫ μ F x y = _
    simp
  rwa [e₁, e₂] at k

end StandardForms.AnySize
