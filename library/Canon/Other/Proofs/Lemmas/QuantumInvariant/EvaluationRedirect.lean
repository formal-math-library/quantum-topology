import Canon.Other.Proofs.Lemmas.Knot.Tangle.StrandReversal
import Canon.Other.Proofs.Lemmas.QuantumInvariant.EvaluationColourIso
import Canon.Other.Proofs.Lemmas.QuantumInvariant.EvaluationReversal

/-!
# Evaluation under relabelled and reversed strands

A closed diagram whose labels are renamed and whose strands of chosen labels are reversed
evaluates for given colours as the diagram itself does for the colours carried back, a reversed
label taking the dual colour.

## Main results

* `Canon.SlicedTangle.eval_redirect_of_iso`
* `Canon.SlicedTangle.eval_colourStrands`
-/

noncomputable section

open CategoryTheory MonoidalCategory ExactPairing

namespace Canon

universe v u w w'

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [BraidedCategory C] [RibbonCategory C]

open RibbonCategory

/-- The double dual is the object, the duality of `Xᘁ` with its dual going to the second duality
of `X`. -/
def RibbonCategory.doubleDualBackIso (X : C) : ((Xᘁ : C)ᘁ : C) ≅ X :=
  rightDualIso (HasRightDual.exact : ExactPairing (Xᘁ : C) (Xᘁ : C)ᘁ) (leftExactPairing X)

namespace SlicedTangle

/-- An end whose colour is replaced by the dual exactly when it is turned round. -/
def endBackIso (X : C) : ∀ b d : Bool,
    endObject _root_.id (bif b then (Xᘁ : C) else X, d) ≅ endObject _root_.id (X, b ^^ d)
  | false, false => Iso.refl _
  | false, true => Iso.refl _
  | true, true => Iso.refl _
  | true, false => doubleDualBackIso X

/-- The isomorphism with the double dual carries the coevaluation to the second one. -/
lemma coevaluation_doubleDualBackIso (X : C) :
    η_ (Xᘁ : C) (Xᘁ : C)ᘁ ≫ (Xᘁ : C) ◁ (doubleDualBackIso X).hom = leftCoevaluation X := by
  rw [← leftExactPairing_coevaluation]
  have := @coevaluation_comp_rightAdjointMate C _ _ (Xᘁ : C) (Xᘁ : C)
    (@HasRightDual.mk C _ _ (Xᘁ : C) X (leftExactPairing X)) _ (𝟙 (Xᘁ : C))
  simp only [id_whiskerRight, Category.comp_id] at this
  exact this

/-- The isomorphism with the double dual carries the evaluation to the second one. -/
lemma doubleDualBackIso_evaluation (X : C) :
    (doubleDualBackIso X).hom ▷ (Xᘁ : C) ≫ leftEvaluation X = ε_ (Xᘁ : C) (Xᘁ : C)ᘁ :=
  rightDualIso_hom_whiskerRight_comp_evaluation HasRightDual.exact (leftExactPairing X)

/-- The isomorphism with the double dual carries the second coevaluation to the coevaluation. -/
lemma leftCoevaluation_doubleDualBackIso (X : C) :
    leftCoevaluation (Xᘁ : C) ≫ (doubleDualBackIso X).hom ▷ (Xᘁ : C) = η_ X Xᘁ := by
  rw [leftCoevaluation, Category.assoc, Category.assoc, whisker_exchange,
    ← BraidedCategory.braiding_naturality_right_assoc, ← Category.assoc,
    coevaluation_doubleDualBackIso, ← coevaluation_eq_twisted]

/-- The isomorphism with the double dual carries the second evaluation to the evaluation. -/
lemma doubleDualBackIso_leftEvaluation (X : C) :
    (Xᘁ : C) ◁ (doubleDualBackIso X).hom ≫ ε_ X Xᘁ = leftEvaluation (Xᘁ : C) := by
  rw [evaluation_eq_twisted X, whisker_exchange_assoc,
    BraidedCategory.braiding_naturality_right_assoc, doubleDualBackIso_evaluation]
  rfl

variable {κ : Type w}

/-- The colours carried back: the dual where the label is reversed. -/
abbrev colourBack (H : κ → C) (s : κ → Bool) (c : κ) : C := bif s c then ((H c)ᘁ : C) else H c

/-- Turning chosen strands and taking their dual colours matches the duality morphisms. -/
theorem matchesDualities_endBackIso (H : κ → C) (s : κ → Bool) :
    MatchesDualities (redirectEnd_flip H s) (F := colourBack H s)
      fun a => endBackIso (H a.1) (s a.1) a.2 := by
  have keyCup : ∀ (X : C) (b d : Bool),
      cupMap _root_.id (bif b then (Xᘁ : C) else X, d) ≫
          ((endBackIso X b d).hom ⊗ₘ (endBackIso X b (!d)).hom) =
        cupMap _root_.id (X, b ^^ d) ≫
          _ ◁ eqToHom (congrArg (fun q => endObject _root_.id (X, q))
            (show (!(b ^^ d)) = (b ^^ !d) by cases b <;> cases d <;> rfl)) := by
    intro X b d
    rcases b <;> rcases d
    · exact congrArg (cupMap _root_.id (X, false) ≫ ·)
        ((id_tensorHom_id _ _).trans (whiskerLeft_id _ _).symm)
    · exact congrArg (cupMap _root_.id (X, true) ≫ ·)
        ((id_tensorHom_id _ _).trans (whiskerLeft_id _ _).symm)
    · refine (congrArg (_ ≫ ·) (tensorHom_id _ _)).trans ?_
      refine (leftCoevaluation_doubleDualBackIso X).trans ?_
      exact ((congrArg (_ ≫ ·) (whiskerLeft_id _ _)).trans (Category.comp_id _)).symm
    · refine (congrArg (_ ≫ ·) (id_tensorHom _ _)).trans ?_
      refine (coevaluation_doubleDualBackIso X).trans ?_
      exact ((congrArg (_ ≫ ·) (whiskerLeft_id _ _)).trans (Category.comp_id _)).symm
  have keyCap : ∀ (X : C) (b d : Bool),
      capMap _root_.id (bif b then (Xᘁ : C) else X, d) =
        ((endBackIso X b d).hom ⊗ₘ (endBackIso X b (!d)).hom) ≫
          _ ◁ eqToHom (congrArg (fun q => endObject _root_.id (X, q))
            (show (b ^^ !d) = !(b ^^ d) by cases b <;> cases d <;> rfl)) ≫
          capMap _root_.id (X, b ^^ d) := by
    intro X b d
    rcases b <;> rcases d
    · refine ((congrArg (· ≫ _) (id_tensorHom_id _ _)).trans (Category.id_comp _) |>.trans ?_).symm
      exact (congrArg (· ≫ _) (whiskerLeft_id _ _)).trans (Category.id_comp _)
    · refine ((congrArg (· ≫ _) (id_tensorHom_id _ _)).trans (Category.id_comp _) |>.trans ?_).symm
      exact (congrArg (· ≫ _) (whiskerLeft_id _ _)).trans (Category.id_comp _)
    · refine Eq.symm ((congrArg (_ ≫ ·) ((congrArg (· ≫ _) (whiskerLeft_id _ _)).trans
        (Category.id_comp _))).trans ?_)
      exact (congrArg (· ≫ _) (tensorHom_id _ _)).trans (doubleDualBackIso_evaluation X)
    · refine Eq.symm ((congrArg (_ ≫ ·) ((congrArg (· ≫ _) (whiskerLeft_id _ _)).trans
        (Category.id_comp _))).trans ?_)
      exact (congrArg (· ≫ _) (id_tensorHom _ _)).trans (doubleDualBackIso_leftEvaluation X)
  have hcup : ∀ a : TangleEnd κ,
      cupMap (colourBack H s) a = cupMap _root_.id (colourBack H s a.1, a.2) := by
    rintro ⟨q, _ | _⟩ <;> rfl
  have hcap : ∀ a : TangleEnd κ,
      capMap (colourBack H s) a = capMap _root_.id (colourBack H s a.1, a.2) := by
    rintro ⟨q, _ | _⟩ <;> rfl
  constructor
  · rintro ⟨c, d⟩
    rw [hcup]
    exact keyCup (H c) (s c) d
  · rintro ⟨c, d⟩
    rw [hcap]
    exact keyCap (H c) (s c) d

/-- A closed diagram for the colours carried back evaluates as its coloured and turned word. -/
theorem eval_colourBack (H : κ → C) (s : κ → Bool) (d : SlicedTangle κ (NoCoupon κ) [] [])
    (h : IsPath [] (d.slices.map (Slice.turned (redirectEnd H s))) []) :
    evalPath _root_.id RenormalizedInvariant.couponColour _ h =
      d.eval (colourBack H s) (noCouponMap (colourBack H s)) :=
  (Category.id_comp _).symm.trans
    ((evalPath_turned (matchesDualities_endBackIso H s) d.isPath h).trans (Category.comp_id _))

variable {κ' : Type w'}

/-- Renamed and reversed strands evaluate for given colours as the diagram itself for isomorphic
colours carried back, a reversed label taking the dual. -/
theorem eval_redirect_of_iso (g : κ → κ') (s : κ → Bool) {F : κ → C} {F' : κ' → C}
    (e : ∀ i, F i ≅ bif s i then ((F' (g i))ᘁ : C) else F' (g i))
    (d : SlicedTangle κ (NoCoupon κ) [] []) :
    (d.redirect g s).eval F' (noCouponMap F') = d.eval F (noCouponMap F) := by
  have hslices : (d.redirect g s).slices.map (Slice.turned (redirectEnd F' fun _ => false)) =
      d.slices.map (Slice.turned (redirectEnd (F' ∘ g) s)) := by
    have hcomp : ∀ a, redirectEnd F' (fun _ => false) (redirectEnd g s a) =
        redirectEnd (F' ∘ g) s a := fun a => by simp [redirectEnd]
    simp only [redirect, List.map_map]
    refine List.map_congr_left fun x _ => ?_
    obtain ⟨l, x, r⟩ := x
    cases x with
    | coupon box => exact nomatch box
    | _ => simp [Slice.redirect, Generator.redirect, Slice.turned, Generator.turned, Slice.mapEnds,
        Generator.mapEnds, hcomp,
        Function.comp_def]
  have h₁ := IsPath.turned (redirectEnd_flip F' fun _ => false) (d.redirect g s).isPath
  have h₂ := IsPath.turned (redirectEnd_flip (F' ∘ g) s) d.isPath
  refine (eval_colourBack F' (fun _ => false) (d.redirect g s) h₁).symm.trans ?_
  refine Eq.trans ?_ ((eval_colourBack (F' ∘ g) s d h₂).trans (eval_closed_congr e d).symm)
  revert h₁
  rw [hslices]
  exact fun _ => rfl

/-- Renamed strands evaluate for given colours as the diagram itself for the colours composed
with the renaming. -/
theorem eval_colourStrands (g : κ → κ') (F : κ' → C) (d : SlicedTangle κ (NoCoupon κ) [] []) :
    SlicedTangle.eval F (noCouponMap F) (d.colourStrands g : SlicedTangle κ' (NoCoupon κ') [] []) =
      d.eval (fun i => F (g i)) (noCouponMap fun i => F (g i)) := by
  rw [colourStrands_eq_redirect]
  exact eval_redirect_of_iso g (fun _ => false) (fun i => Iso.refl _) d

end SlicedTangle

end Canon
