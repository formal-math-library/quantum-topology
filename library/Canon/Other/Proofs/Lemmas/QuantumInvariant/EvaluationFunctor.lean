import Canon.Other.Proofs.Knot.Tangle.DiagramCategory
import Canon.Other.Proofs.Lemmas.QuantumInvariant.EvaluationMoves
import Mathlib.CategoryTheory.Monoidal.Functor

/-!
# Evaluation as a monoidal functor on isotopy classes of diagrams

When the interpretation of the coupons respects the coupon moves, evaluation descends to isotopy
classes of sliced diagrams and is a strong monoidal functor.
-/

open CategoryTheory MonoidalCategory

namespace Canon

universe v u w w'

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [BraidedCategory C] [RibbonCategory C] {κ : Type w} (F : κ → C)
  {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type w'}
  (G : ∀ ⦃s t : List (TangleEnd κ)⦄, Coupon s t → (endsObject F s ⟶ endsObject F t))

namespace SlicedTangle

/-- The interpretation of the coupons respects the coupon moves. -/
abbrev RespectsCouponMoves : Prop :=
  ∀ w w', CouponRule (Coupon := Coupon) w w' → EvalEq F G w w'

omit [RightRigidCategory C] [BraidedCategory C] [RibbonCategory C] in
lemma couponMove_noCoupon {w w' : List (Slice κ (NoCoupon κ))} : ¬CouponRule w w' := by
  rintro (⟨_, _, box, _⟩ | ⟨_, _, box, _⟩) <;> exact box.elim

lemma respectsCouponMoves_noCoupon :
    RespectsCouponMoves (Coupon := NoCoupon κ) F (noCouponMap F) :=
  fun _ _ h => (couponMove_noCoupon h).elim

variable {F G}

lemma eval_eq_of_equivalent (hG : RespectsCouponMoves F G) {s t : List (TangleEnd κ)}
    {d d' : SlicedTangle κ Coupon s t} (h : Equivalent d d') : d.eval F G = d'.eval F G :=
  eval_eq_of_locallyEquivalent F G
    (fun w w' h => h.elim (evalEq_of_move F G) (hG w w')) h

namespace DiagramCategory

/-- Evaluation on isotopy classes of diagrams, for coupon interpretations that respect the coupon
moves. -/
def evaluation (hG : RespectsCouponMoves F G) : DiagramCategory κ Coupon ⥤ C where
  obj X := endsObject F X.ends
  map {X Y} := Quotient.lift (fun d : SlicedTangle κ Coupon X.ends Y.ends => d.eval F G)
    fun _ _ h => eval_eq_of_equivalent hG h
  map_id X := eval_id F G X.ends
  map_comp {X Y Z} f g := by
    induction f using hom_ind with | h d => ?_
    induction g using hom_ind with | h e => ?_
    exact eval_comp F G d e

variable (hG : RespectsCouponMoves F G)

@[simp]
lemma evaluation_obj (X : DiagramCategory κ Coupon) :
    (evaluation hG).obj X = endsObject F X.ends := rfl

@[simp]
lemma evaluation_map_homMk {X Y : DiagramCategory κ Coupon}
    (d : SlicedTangle κ Coupon X.ends Y.ends) :
    (evaluation hG).map (homMk d) = d.eval F G := rfl

/-- The rebracketing isomorphisms make evaluation strong monoidal. -/
@[instance_reducible]
def evaluationMonoidal : (evaluation hG).CoreMonoidal where
  εIso := Iso.refl _
  μIso X Y := (tensorListAppendIso (endObject F) X.ends Y.ends).symm
  μIso_hom_natural_left {X Y} f Z := by
    induction f using hom_ind with | h d => ?_
    rw [homMk_whiskerRight]
    erw [evaluation_map_homMk hG d, evaluation_map_homMk hG (d.whiskerRight Z.ends),
      eval_whiskerRight]
    exact (Iso.inv_hom_id_assoc _ _).symm
  μIso_hom_natural_right {X Y} Z f := by
    induction f using hom_ind with | h d => ?_
    rw [whiskerLeft_homMk]
    erw [evaluation_map_homMk hG d, evaluation_map_homMk hG (d.whiskerLeft Z.ends),
      eval_whiskerLeft]
    exact (Iso.inv_hom_id_assoc _ _).symm
  associativity X Y Z := by
    simp only [associator_hom_eq, eqToHom_map, evaluation_obj, Iso.symm_hom]
    have h := tensorListAppendIso_assoc (endObject F) X.ends Y.ends Z.ends
    rw [← cancel_mono (tensorListAppendIso (endObject F) X.ends (Y.ends ++ Z.ends)).hom,
      ← cancel_mono (endsObject F X.ends ◁ (tensorListAppendIso (endObject F) Y.ends Z.ends).hom),
      ← cancel_mono (α_ _ _ _).inv]
    simp only [Category.assoc] at h ⊢
    erw [← h]
    simp
  left_unitality X := by
    simp [leftUnitor_hom_eq]
    erw [(evaluation hG).map_id, Category.comp_id]
  right_unitality X := by
    have h : (tensorListAppendIso (endObject F) X.ends []).inv = (ρ_ (endsObject F X.ends)).hom ≫
        eqToHom (congrArg (endsObject F) (List.append_nil X.ends).symm) := by
      have e : tensorListAppendIso (endObject F) X.ends [] =
          eqToIso (congrArg (endsObject F) (List.append_nil X.ends)) ≪≫
            (ρ_ (endsObject F X.ends)).symm :=
        Iso.ext (tensorListAppendIso_nil_right (endObject F) X.ends)
      exact congrArg Iso.inv e
    simp only [rightUnitor_hom_eq, eqToHom_map, evaluation_obj, Iso.symm_hom]
    erw [h]
    simp

/-- Evaluation is a strong monoidal functor. -/
instance : (evaluation hG).Monoidal := (evaluationMonoidal hG).toMonoidal

@[simp]
lemma evaluation_μ (X Y : DiagramCategory κ Coupon) :
    Functor.LaxMonoidal.μ (evaluation hG) X Y =
      (tensorListAppendIso (endObject F) X.ends Y.ends).inv := rfl

@[simp]
lemma evaluation_ε : Functor.LaxMonoidal.ε (evaluation hG) = 𝟙 (𝟙_ C) := rfl

end DiagramCategory

end SlicedTangle

end Canon
