import Canon.Other.Proofs.Lemmas.Category.Ribbon.PartialTrace
import Canon.Other.Proofs.Lemmas.QuantumInvariant.EvaluationPadding
import Canon.Other.Proofs.Lemmas.Skein.GFiniteness.Colours
import Canon.Other.Proofs.Skein.RibbonSkeinModule

/-!
# A loop around two strands

Two neighbouring strands encircled by a loop with a coupon form a sliced diagram, whose value is
the endomorphism that the loop gives to the pair.
-/

noncomputable section

open CategoryTheory MonoidalCategory ExactPairing

namespace Canon.Skein

universe v u

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]

/-- The coupon colour that is the morphism `f` on one strand. -/
def strandColour {W : V} (f : W ⟶ W) : CouponColour V [(W, true)] [(W, true)] :=
  show endsObject id [(W, true)] ⟶ endsObject id [(W, true)] from f ▷ 𝟙_ V

/-- Two strands `x`, `y` with a loop around them: a minimum on their right, the loop's left
strand over both to the left, the coupon, back over both, and a maximum. -/
def encircled (x y : TangleEnd V) {W : V} (f : W ⟶ W) :
    SlicedTangle V (CouponColour V) [x, y] [x, y] where
  slices :=
    [⟨[x, y], .cup (W, true), []⟩, ⟨[x], .crossing y (W, true) true, [(W, false)]⟩,
      ⟨[], .crossing x (W, true) true, [y, (W, false)]⟩,
      ⟨[], .coupon (s := [(W, true)]) (t := [(W, true)]) (strandColour f), [x, y, (W, false)]⟩,
      ⟨[], .crossing (W, true) x true, [y, (W, false)]⟩,
      ⟨[x], .crossing (W, true) y true, [(W, false)]⟩, ⟨[x, y], .cap (W, true), []⟩]
  isPath := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

variable [BraidedCategory V] [RibbonCategory V]

omit [MonoidalCategory V] [RightRigidCategory V] [BraidedCategory V] [RibbonCategory V] in
/-- Composites of seven equal morphisms, with identities between. -/
private lemma comp_seven {A₀ A₁ A₂ A₃ A₄ A₅ A₆ A₇ : V} {s₁ t₁ : A₀ ⟶ A₁} {s₂ t₂ : A₁ ⟶ A₂}
    {s₃ t₃ : A₂ ⟶ A₃}
    {s₄ t₄ : A₃ ⟶ A₄} {s₅ t₅ : A₄ ⟶ A₅} {s₆ t₆ : A₅ ⟶ A₆} {s₇ t₇ : A₆ ⟶ A₇}
    (h₁ : s₁ = t₁) (h₂ : s₂ = t₂) (h₃ : s₃ = t₃) (h₄ : s₄ = t₄) (h₅ : s₅ = t₅) (h₆ : s₆ = t₆)
    (h₇ : s₇ = t₇) :
    𝟙 _ ≫ s₁ ≫ 𝟙 _ ≫ s₂ ≫ 𝟙 _ ≫ s₃ ≫ 𝟙 _ ≫ s₄ ≫ 𝟙 _ ≫ s₅ ≫ 𝟙 _ ≫ s₆ ≫ 𝟙 _ ≫ s₇ ≫ 𝟙 _ =
      t₁ ≫ t₂ ≫ t₃ ≫ t₄ ≫ t₅ ≫ t₆ ≫ t₇ := by
  subst_vars; simp

omit [RightRigidCategory V] [RibbonCategory V] in
/-- The composite of the seven slices in a braided category. -/
private lemma encircled_aux (X Y W W' : V) (f : W ⟶ W) (η : 𝟙_ V ⟶ W ⊗ W') (e : W ⊗ W' ⟶ 𝟙_ V) :
    (X ◁ Y ◁ ((λ_ (𝟙_ V)).inv ≫ η ▷ 𝟙_ V ≫ (α_ W W' (𝟙_ V)).hom)) ≫
      (X ◁ ((α_ _ _ _).inv ≫ (β_ Y W).hom ▷ (W' ⊗ 𝟙_ V) ≫ (α_ _ _ _).hom)) ≫
      ((α_ _ _ _).inv ≫ (β_ X W).hom ▷ (Y ⊗ W' ⊗ 𝟙_ V) ≫ (α_ _ _ _).hom) ≫
      f ▷ (X ⊗ Y ⊗ W' ⊗ 𝟙_ V) ≫
      ((α_ _ _ _).inv ≫ (β_ W X).hom ▷ (Y ⊗ W' ⊗ 𝟙_ V) ≫ (α_ _ _ _).hom) ≫
      (X ◁ ((α_ _ _ _).inv ≫ (β_ W Y).hom ▷ (W' ⊗ 𝟙_ V) ≫ (α_ _ _ _).hom)) ≫
      (X ◁ Y ◁ ((α_ W W' (𝟙_ V)).inv ≫ e ▷ 𝟙_ V ≫ (λ_ _).hom)) =
    (ρ_ (X ⊗ Y ⊗ 𝟙_ V)).inv ≫ (X ⊗ Y ⊗ 𝟙_ V) ◁ η ≫ (α_ _ _ _).inv ≫
      ((β_ (X ⊗ Y ⊗ 𝟙_ V) W).hom ≫ f ▷ (X ⊗ Y ⊗ 𝟙_ V) ≫ (β_ W (X ⊗ Y ⊗ 𝟙_ V)).hom) ▷ W' ≫
      (α_ _ _ _).hom ≫ (X ⊗ Y ⊗ 𝟙_ V) ◁ e ≫ (ρ_ _).hom := by
  simp only [BraidedCategory.braiding_tensor_left_hom, BraidedCategory.braiding_tensor_right_hom,
    braiding_tensorUnit_left, braiding_tensorUnit_right]
  monoidal

/-- The value of two encircled strands. -/
theorem eval_encircled (x y : TangleEnd V) {W : V} (f : W ⟶ W) :
    (encircled x y f).eval id (fun _ _ g => g) =
      loopEndomorphism (endsObject id [x, y]) f := by
  rw [loopEndomorphism, rightPartialTrace, pivotalEvaluation_eq_leftEvaluation]
  refine Eq.trans ?_ (encircled_aux (endObject id x) (endObject id y) W Wᘁ f (η_ W Wᘁ)
    (RibbonCategory.leftEvaluation W))
  refine comp_seven ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals simp only [SlicedTangle.Slice.eval, padEnds_cons]
  · exact congrArg (_ ◁ _ ◁ ·) (padEnds_cup id _ _ _)
  · exact congrArg (_ ◁ ·) (padEnds_crossing id _ _ _ true _)
  · exact padEnds_crossing id _ _ _ true _
  · rw [padEnds_nil]
    change (endObject id (W, true) ◁ (λ_ _).inv ≫ (α_ _ _ _).inv) ≫ (f ▷ 𝟙_ V) ▷ _ ≫
      (α_ _ _ _).hom ≫ endObject id (W, true) ◁ (λ_ _).hom = _
    monoidal
  · exact padEnds_crossing id _ _ _ true _
  · exact congrArg (_ ◁ ·) (padEnds_crossing id _ _ _ true _)
  · exact congrArg (_ ◁ _ ◁ ·) (padEnds_cap id _ _ _)

end Canon.Skein

end
