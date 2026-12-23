import Canon.Published3.Ribbon.TwistedDuality
import Canon.Lemmas.ModifiedTrace.PointedExample
import Canon.Lemmas.ModifiedTrace.DualTrace
import Canon.Lemmas.QuantumGroup.UnrolledDuality
import Canon.Lemmas.TensorCat.RibbonSpherical
import Canon.Lemmas.TensorCat.TwistedPairing
import Canon.QuantumGroup.UnrolledTwist
import Mathlib.CategoryTheory.Monoidal.Rigid.Braided

/-!
# Tests for the left duality of a ribbon category

* The dual of a morphism for the left duality is its dual for the right duality, so that the two
  dualities coincide on objects and on morphisms.
* The traces of an endomorphism that are closed on its left and on its right agree.
* The left duality of a tensor product is made of the left dualities of the factors.
* In a symmetric category with the trivial twist the left duality is the right duality after the
  symmetry.
* For weight modules of the unrolled quantum group the evaluation is `v ⊗ φ ↦ φ (K ^ (1 - r) v)`.
* In a pointed category, with all morphisms given by scalars, the twist cannot be left out.
-/

namespace Published3.TwistedDualitySanity

universe v u

open CategoryTheory MonoidalCategory

section General

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] (r : TensorCat.RibbonStructure C)

/-- Property. The left duality is determined by its evaluation: it is the pairing of `Xᘁ` and `X`
that the twist makes of the braiding and the right duality. -/
theorem twistedDuality_eq_twistedPairing (X : C) :
    twistedDuality r X = TensorCat.twistedPairing r.twist X := by
  have h := ModifiedTrace.twistedCoevaluation_eq_coevaluation r.isRibbon X
  unfold twistedDuality
  congr 1

/-- Property. The dual of a morphism for the left duality is its dual for the right duality. -/
theorem leftAdjointMate_twistedDuality {X Y : C} (f : X ⟶ Y) :
    @leftAdjointMate C _ _ X Y { leftDual := Xᘁ, exact := twistedDuality r X }
      { leftDual := Yᘁ, exact := twistedDuality r Y } f = fᘁ := by
  let _ : HasLeftDual X := { leftDual := Xᘁ, exact := twistedDuality r X }
  let _ : HasLeftDual Y := { leftDual := Yᘁ, exact := twistedDuality r Y }
  refine @Pivotal.eq_of_whiskerLeft_comp_evaluation_eq C _ _ X Xᘁ Yᘁ (twistedDuality r X) _ _ ?_
  exact (leftAdjointMate_comp_evaluation f).trans
    (TensorCat.whiskerRight_comp_twistedPairing_evaluation r.twist f)

/-- Property. The trace of an endomorphism that is closed on the right, by the evaluation of the
left duality, is the trace that is closed on the left, by its coevaluation. -/
theorem rightTrace_eq_leftTrace {X : C} (f : X ⟶ X) :
    η_ X Xᘁ ≫ f ▷ Xᘁ ≫ (twistedDuality r X).evaluation' =
      (twistedDuality r X).coevaluation' ≫ Xᘁ ◁ f ≫ ε_ X Xᘁ := by
  rw [twistedDuality_eq_twistedPairing]
  exact (r.isRibbon.leftTrace_eq_rightTrace X Xᘁ f).symm

/-- Property. The left duality of a tensor product is the tensor product of the left dualities, for
the canonical isomorphism of `(X ⊗ Y)ᘁ` and `Yᘁ ⊗ Xᘁ`. -/
theorem twistedDuality_tensor (X Y : C) :
    (X ⊗ Y) ◁ (rightDualTensorIso X Y).inv ≫ (twistedDuality r (X ⊗ Y)).evaluation' =
      (@ExactPairing.tensor C _ _ Yᘁ Xᘁ Y X (twistedDuality r Y)
        (twistedDuality r X)).evaluation' := by
  rw [twistedDuality_eq_twistedPairing, twistedDuality_eq_twistedPairing,
    twistedDuality_eq_twistedPairing]
  exact TensorCat.twistedPairing_tensor_evaluation r.isRibbon.1 X Y

end General

section Symmetric

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]
  [RightRigidCategory C]

/-- Special case. In a symmetric category whose twist is the identity, the left duality is the right
duality after the symmetry. -/
theorem twistedDuality_of_symmetric (r : TensorCat.RibbonStructure C) (h : r.twist = Iso.refl _)
    (X : C) : twistedDuality r X = BraidedCategory.exactPairing_swap X Xᘁ := by
  have h₁ : ModifiedTrace.twistedCoevaluation r.twist X = η_ X Xᘁ ≫ (β_ Xᘁ X).inv := by
    simp [ModifiedTrace.twistedCoevaluation, h, SymmetricCategory.braiding_swap_eq_inv_braiding]
  have h₂ : ModifiedTrace.twistedEvaluation r.twist X = (β_ X Xᘁ).hom ≫ ε_ X Xᘁ := by
    simp [ModifiedTrace.twistedEvaluation, h]
  unfold twistedDuality BraidedCategory.exactPairing_swap
  congr 1

end Symmetric

section WeightModules

open QuantumGroup UnrolledSl2 WeightModuleB
open scoped TensorProduct

/-- Value. In the ribbon category of weight modules of the unrolled quantum group at
`q = exp (π i / r)`, the evaluation of the left duality of `V` is `v ⊗ φ ↦ φ (K ^ (1 - r) v)`. -/
theorem twistedDuality_weightModule {r : ℕ} [NeZero r]
    (S : TensorCat.RibbonStructure (WeightModuleB r)) (hS : S.twist = WeightModuleB.twist r)
    (V : WeightModuleB r) (v : V.obj.V) (φ : Module.Dual ℂ V.obj.V) :
    (twistedDuality S V).evaluation'.hom.1 (v ⊗ₜ[ℂ] φ) = φ ((V.obj.ρ Kinv ^ (r - 1)) v) :=
  twistedEvaluation_apply_of_ribbonSum V S.twist
    (fun W w => by rw [hS]; exact (ribbonOperatorEquiv W).apply_symm_apply w) v φ

end WeightModules

section Pointed

open TensorCat.Pointed ModifiedTrace.Example

/-- The ribbon structure on the pointed category of the bicharacter `b(x, y) = 2 ^ (x y)` on `ℤ/4`
with values in `(ℤ/5)ˣ` whose twists are the scalars `1, 3, 1, 3`. -/
def ribbon : TensorCat.RibbonStructure (TensorCat.Pointed b45) :=
  ⟨signTwist, isRibbon_signTwist⟩

/-- Value. In the pointed category the evaluation and the coevaluation of the left duality of the
object of degree `x` are the scalar `(-1) ^ x`. -/
theorem scalar_twistedDuality :
    scalar (twistedDuality ribbon (ob 1)).evaluation' = -1 ∧
      scalar (twistedDuality ribbon (ob 1)).coevaluation' = -1 ∧
      scalar (twistedDuality ribbon (ob 2)).evaluation' = 1 ∧
      scalar (twistedDuality ribbon (ob 2)).coevaluation' = 1 := by
  decide

/-- Non-example. The braiding alone, without the twist, makes another pairing of `Xᘁ` and `X`, with
other traces: its evaluation at the object of degree `1` is the scalar `3`. -/
theorem twistedDuality_ne_exactPairing_swap :
    twistedDuality ribbon (ob 1) ≠ BraidedCategory.exactPairing_swap (ob 1) (ob 1)ᘁ := by
  intro h
  have h' := congrArg (fun p : ExactPairing (ob 1)ᘁ (ob 1) => scalar p.evaluation') h
  revert h'
  decide

end Pointed

end Published3.TwistedDualitySanity
