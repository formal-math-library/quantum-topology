import Canon.Other.Proofs.QuantumInvariant.Evaluation

/-!
# Evaluation with invertible colours

If every colour is an object whose evaluation and coevaluation are isomorphisms, the morphism of
every diagram without coupons is an isomorphism.
-/

open CategoryTheory MonoidalCategory ExactPairing

namespace Canon.SlicedTangle

universe w v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] {κ : Type w}
  (F : κ → C)

theorem isIso_padEnds (l r : List (TangleEnd κ)) {s t : List (TangleEnd κ)}
    (f : endsObject F s ⟶ endsObject F t) [IsIso f] : IsIso (padEnds F l r f) := by
  rw [padEnds]
  infer_instance

variable [BraidedCategory C] [RibbonCategory C]

theorem isIso_generatorEval (hη : ∀ c, IsIso (η_ (F c) (F c)ᘁ))
    (hε : ∀ c, IsIso (ε_ (F c) (F c)ᘁ)) :
    ∀ g : Generator κ (NoCoupon κ), IsIso (g.eval F (noCouponMap F)) := by
  rintro (⟨a, b, _ | _⟩ | ⟨c, _ | _⟩ | ⟨c, _ | _⟩ | ⟨⟨⟩⟩)
  all_goals try have := hη c
  all_goals try have := hε c
  all_goals simp only [Generator.eval, crossingMap, cupMap, capMap,
    RibbonCategory.leftCoevaluation, RibbonCategory.leftEvaluation]
  all_goals repeat' first
    | apply IsIso.comp_isIso'
    | assumption
    | exact Iso.isIso_hom (whiskerLeftIso _ _)
    | exact Iso.isIso_inv (whiskerLeftIso _ _)
    | exact Iso.isIso_hom (whiskerRightIso _ _)
    | infer_instance

theorem isIso_eval (hη : ∀ c, IsIso (η_ (F c) (F c)ᘁ)) (hε : ∀ c, IsIso (ε_ (F c) (F c)ᘁ))
    {s t : List (TangleEnd κ)} (d : SlicedTangle κ (NoCoupon κ) s t) :
    IsIso (d.eval F (noCouponMap F)) := by
  have hp : ∀ (w : List (Slice κ (NoCoupon κ))) (s t : List (TangleEnd κ)) (h : IsPath s w t),
      IsIso (evalPath F (noCouponMap F) w h) := by
    intro w
    induction w with
    | nil => intro s t h; rw [evalPath]; infer_instance
    | cons x w ih =>
      intro s t h
      have := isIso_generatorEval F hη hε x.gen
      rw [evalPath, Slice.eval]
      exact IsIso.comp_isIso' inferInstance
        (IsIso.comp_isIso' (isIso_padEnds F _ _ _) (ih _ _ h.2))
  exact hp _ _ _ _

end Canon.SlicedTangle
