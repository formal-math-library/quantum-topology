/-
Tests of the duality of a signed colour with the opposite signed colour.
-/
import Canon.Lemmas.ModifiedTrace.PointedExample
import Canon.Lemmas.TensorCat.VecRibbon
import Canon.Published2.SignedPairing

/-!
# Tests of the duality of signed colours

* `eval_nestedCup`, `eval_nestedCap`, `eval_nestedCup_neg`, `eval_nestedCap_neg`: the coevaluation
  and the evaluation of a signed colour are the values of the cup and of the cap over it under the
  functor of Reshetikhin and Turaev.
* `circle_eq_ribbonDim`: a circle coloured by `V`, the coevaluation for one sign followed by the
  evaluation for the other, has the dimension of `V` as value.
* `leftAdjointMate_eq`: the two dualities give every morphism the same dual.
* `evaluation_neg_apply`: for finite-dimensional vector spaces the evaluation for the sign `-` takes
  the value of a linear form at a vector.
* `scalar_evaluation_neg`: an example in which the evaluation for the sign `-` is a scalar with one
  factor from the braiding and one from the twist.
-/

namespace Published2.SignedPairingSanity

open CategoryTheory MonoidalCategory TensorProduct SignedPairing

section General

variable {C : Type*} [Category C] [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C]
  (r : TensorCat.RibbonStructure C)

/-- The cup over the colour `V` with the sign `+` has the coevaluation of its duality as value. -/
theorem eval_nestedCup (V : C) :
    (RibbonDiagramB.nestedCup (.of (V, true))).eval r.twist = (pairing r (V, true)).coevaluation' :=
  rfl

/-- The cap over the colour `V` with the sign `+` has the evaluation of its duality as value. -/
theorem eval_nestedCap (V : C) :
    (RibbonDiagramB.nestedCap (.of (V, true))).eval r.twist = (pairing r (V, true)).evaluation' :=
  rfl

/-- The cup over the colour `V` with the sign `-`, which is the elementary cup with a crossing and
a full twist, has the coevaluation of its duality as value. -/
theorem eval_nestedCup_neg (V : C) :
    (RibbonDiagramB.nestedCup (.of (V, false))).eval r.twist =
      (pairing r (V, false)).coevaluation' := by
  refine Eq.trans ?_ (ModifiedTrace.twistedCoevaluation_eq_coevaluation r.isRibbon V).symm
  exact congrArg (_ ≫ ·) (id_tensorHom _ _)

/-- The cap over the colour `V` with the sign `-`, which is the elementary cap with a crossing and
a full twist, has the evaluation of its duality as value. -/
theorem eval_nestedCap_neg (V : C) :
    (RibbonDiagramB.nestedCap (.of (V, false))).eval r.twist =
      (pairing r (V, false)).evaluation' :=
  congrArg (· ≫ _) (tensorHom_id _ _)

/-- A circle coloured by `V` has the dimension of `V` as value. -/
theorem circle_eq_ribbonDim (V : C) :
    (pairing r (V, true)).coevaluation' ≫ (pairing r (V, false)).evaluation' =
      TensorCat.ribbonDim r.twist V := by
  refine Eq.trans ?_ (TensorCat.ribbonTrace_eq_braiding_comp_evaluation r.twist (𝟙 V)).symm
  rw [Category.id_comp]
  rfl

/-- The dual of a morphism for the dualities with the sign `-` is its dual for the dualities with
the sign `+`. -/
theorem leftAdjointMate_eq {V W : C} (f : V ⟶ W) :
    letI : HasLeftDual V := { leftDual := Vᘁ, exact := pairing r (V, false) }
    letI : HasLeftDual W := { leftDual := Wᘁ, exact := pairing r (W, false) }
    (ᘁf) = fᘁ := by
  have h (X : C) : pairing r (X, false) = TensorCat.twistedPairing r.twist X := by
    have h' := ModifiedTrace.twistedCoevaluation_eq_coevaluation r.isRibbon X
    simp only [pairing, Published3.twistedDuality]
    congr 1
  have hf := TensorCat.matesAgree_twistedPairing r.twist f
  rw [← h V, ← h W] at hf
  exact hf.symm

end General

/-- For a finite-dimensional vector space, with the trivial twist, the evaluation for the sign `-`
sends a vector and a linear form to the value of the form at the vector. -/
theorem evaluation_neg_apply {k : Type*} [Field k] (V : FGModuleCat k) (x : V)
    (f : Module.Dual k V) :
    (pairing ⟨Iso.refl _, TensorCat.isRibbon_refl_of_symmetric⟩
      (V, false)).evaluation'.hom.hom (x ⊗ₜ[k] f) = f x := by
  exact FGModuleCat.FGModuleCatEvaluation_apply' k V f x

/-- An example with a twist, over the field `ℤ/5`: the objects have degrees in `ℤ/4`, the braiding
is `2 ^ (x * y)` and the twist `2 ^ (x * x + 2 * x)`. The evaluation of the object of degree `1` for
the sign `-` is the braiding `2 ^ 3 = 3` of the object with its dual times the twist `2 ^ 3 = 3`. -/
theorem scalar_evaluation_neg :
    TensorCat.Pointed.scalar (pairing
      ⟨ModifiedTrace.Example.signTwist, ModifiedTrace.Example.isRibbon_signTwist⟩
      (ModifiedTrace.Example.ob 1, false)).evaluation' = 3 * 3 := by
  decide

end Published2.SignedPairingSanity
