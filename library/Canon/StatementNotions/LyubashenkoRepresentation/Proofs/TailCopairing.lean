import Canon.Lemmas.TensorCat.PivotalRotation
import Canon.Lyubashenko.Proofs.MappingClass.Nesting
import Canon.StatementNotions.LyubashenkoRepresentation
import Canon.StatementNotions.LyubashenkoRepresentation.Proofs.NestedCopairing

/-!
# Twists of several strands and the nested copairing

In a ribbon category the twist of the strands before a place is the twist of the strands after it,
on the morphisms from the unit.  So the nested copairing of a power of the coend carries the twist
of the strands up to the first strand of one factor to the twist of the strands from the second
strand of the opposite factor on.

## Main definitions

* `StatementNotions.DGGPR.midCopairing`: the nested copairing, each pair inserted inside the others.

## Main results

* `StatementNotions.DGGPR.comp_prefixTwist`: the twists before and after a place.
* `StatementNotions.DGGPR.midCopairing_comp_tower`: the twists on the two sides of the copairing.
* `StatementNotions.DGGPR.tailTwist_eq`: the twist of the strands after a place by the monodromy.
-/

open CategoryTheory hiding tensorPow
open TensorCat MonoidalCategory BraidRep Lyubashenko.MappingClass

universe v u

namespace StatementNotions.DGGPR

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

section Point

variable [RightRigidCategory C] {A B : C}

/-- Morphisms that agree on every point agree. -/
theorem eq_of_point {a b : A ⟶ B}
    (h : ∀ ⦃W : C⦄ (f : 𝟙_ C ⟶ A ⊗ W), f ≫ a ▷ W = f ≫ b ▷ W) : a = b := by
  simpa using congrArg (tensorRightHomEquiv (𝟙_ C) A (Aᘁ : C) B).symm (h (η_ A (Aᘁ : C)))

/-- An operator on points, natural in the second factor, is a morphism of the first. -/
theorem exists_eq_whiskerRight (φ : ∀ W : C, A ⊗ W ⟶ B ⊗ W)
    (hφ : ∀ ⦃W W' : C⦄ (g : W ⟶ W'), A ◁ g ≫ φ W' = φ W ≫ B ◁ g) :
    ∃ ψ : A ⟶ B, ∀ ⦃W : C⦄ (f : 𝟙_ C ⟶ A ⊗ W), f ≫ φ W = f ≫ ψ ▷ W := by
  obtain ⟨ψ, hψ⟩ : ∃ ψ : A ⟶ B, η_ A (Aᘁ : C) ≫ ψ ▷ (Aᘁ : C) = η_ A (Aᘁ : C) ≫ φ (Aᘁ : C) :=
    ⟨(λ_ A).inv ≫ (tensorRightHomEquiv (𝟙_ C) A (Aᘁ : C) B).symm (η_ A (Aᘁ : C) ≫ φ (Aᘁ : C)),
      (tensorRightHomEquiv (𝟙_ C) A (Aᘁ : C) B).symm.injective (by
        rw [tensorRightHomEquiv_symm_coevaluation_comp_whiskerRight, Iso.hom_inv_id_assoc])⟩
  refine ⟨ψ, fun W f => ?_⟩
  obtain ⟨g, rfl⟩ := ExactPairing.exists_coevaluation_comp_whiskerLeft_eq (W' := (Aᘁ : C)) f
  rw [Category.assoc, hφ, ← reassoc_of% hψ, Category.assoc, whisker_exchange]

end Point

section Middle

variable {F L R : C} {c : 𝟙_ C ⟶ F ⊗ F}

/-- The copairing of the powers nested to the left and to the right, each pair inserted inside the
others. -/
def midCopairing (c : 𝟙_ C ⟶ F ⊗ F) : (n : ℕ) → (𝟙_ C ⟶ leftPow F n ⊗ tensorPow F n)
  | 0 => (λ_ (𝟙_ C)).inv
  | n + 1 => nestCopairing (midCopairing c n) c (𝟙 (F ⊗ tensorPow F n))

/-- A pair put around the others is one inserted inside them. -/
theorem nestCopairing_comp_prependIso (c : 𝟙_ C ⟶ F ⊗ F) : ∀ n : ℕ,
    nestCopairing c (midCopairing c n) (FieldTheoryResults.DGGPR.powSnoc F n).hom ≫
      (prependIso F n).hom ▷ tensorPow F (n + 1) = midCopairing c (n + 1)
  | 0 => by
    change nestCopairing c (λ_ (𝟙_ C)).inv ((λ_ F).hom ≫ (ρ_ F).inv) ≫
      ((ρ_ F).hom ≫ (λ_ F).inv) ▷ (F ⊗ 𝟙_ C) =
        nestCopairing (λ_ (𝟙_ C)).inv c (𝟙 (F ⊗ 𝟙_ C))
    simp only [nestCopairing]
    monoidal
  | n + 1 => by
    have key : ∀ {L R L' R' : C} (Q : 𝟙_ C ⟶ L ⊗ R) (s : R ⊗ F ⟶ R') (p : F ⊗ L ⟶ L'),
        nestCopairing c (nestCopairing Q c (𝟙 (F ⊗ R))) ((α_ F R F).hom ≫ F ◁ s) ≫
            ((α_ F L F).inv ≫ p ▷ F) ▷ (F ⊗ R') =
          nestCopairing (nestCopairing c Q s ≫ p ▷ R') c (𝟙 (F ⊗ R')) := fun {L R L' R'} Q s p => by
      calc _ = c ≫ F ◁ ((λ_ F).inv ≫ Q ▷ F ≫ (α_ L R F).hom ≫
            L ◁ ((λ_ (R ⊗ F)).inv ≫ (c ▷ (R ⊗ F) ≫ (F ⊗ F) ◁ s) ≫ (α_ F F R').hom)) ⊗≫
              p ▷ (F ⊗ (F ⊗ R')) ⊗≫ 𝟙 _ := by
            simp only [nestCopairing]; monoidal
        _ = (c ≫ F ◁ ((λ_ F).inv ≫ Q ▷ F ≫ (α_ L R F).hom ≫ L ◁ s) ≫ (α_ F L R').inv) ≫
            ((F ⊗ L) ◁ ((λ_ R').inv ≫ c ▷ R' ≫ (α_ F F R').hom) ≫ p ▷ (F ⊗ (F ⊗ R'))) ≫
              (α_ L' F (F ⊗ R')).inv := by
            rw [← whisker_exchange]; monoidal
        _ = _ := by
            rw [whisker_exchange]; simp only [nestCopairing]; monoidal
    exact (key _ _ _).trans (by rw [nestCopairing_comp_prependIso c n]; rfl)

/-- The two nestings of a copairing agree. -/
theorem powCopairing_comp_nestingIso (c : 𝟙_ C ⟶ F ⊗ F) : ∀ n : ℕ,
    powCopairing c n ≫ (nestingIso F n).hom ▷ tensorPow F n = midCopairing c n
  | 0 => by
    change (λ_ (𝟙_ C)).inv ≫ 𝟙 (𝟙_ C) ▷ 𝟙_ C = (λ_ (𝟙_ C)).inv
    simp
  | n + 1 => by
    rw [← nestCopairing_comp_prependIso, ← powCopairing_comp_nestingIso c n]
    have key : ∀ {L R L' M N : C} (P : 𝟙_ C ⟶ L ⊗ R) (s : R ⊗ F ⟶ M) (a : L ⟶ L')
        (b : F ⊗ L' ⟶ N), nestCopairing c P s ≫ (F ◁ a ≫ b) ▷ M =
          nestCopairing c (P ≫ a ▷ R) s ≫ b ▷ M := fun {L R L' M N} P s a b => by
      calc _ = c ≫ F ◁ ((λ_ F).inv ≫ P ▷ F ≫ (α_ L R F).hom ≫ (L ◁ s ≫ a ▷ M)) ≫
            (α_ F L' M).inv ≫ b ▷ M := by rw [nestCopairing]; monoidal
        _ = _ := by rw [whisker_exchange, nestCopairing]; monoidal
    exact key _ _ _ _

/-- Endomorphisms that are adjoint for a copairing are so with a pair inserted in the middle. -/
theorem nestCopairing_comp_outside {Q : 𝟙_ C ⟶ L ⊗ R} {x : L ⟶ L} {y : R ⟶ R}
    (h : Q ≫ x ▷ R = Q ≫ L ◁ y) :
    nestCopairing Q c (𝟙 (F ⊗ R)) ≫ (x ▷ F) ▷ (F ⊗ R) =
      nestCopairing Q c (𝟙 (F ⊗ R)) ≫ (L ⊗ F) ◁ (F ◁ y) := by
  calc _ = Q ≫ (L ◁ ((λ_ R).inv ≫ c ▷ R ≫ (α_ F F R).hom) ≫ x ▷ _) ≫ (α_ L F (F ⊗ R)).inv := by
        rw [nestCopairing]; monoidal
    _ = (Q ≫ x ▷ R) ≫ L ◁ ((λ_ R).inv ≫ c ▷ R ≫ (α_ F F R).hom) ≫ (α_ L F (F ⊗ R)).inv := by
        rw [whisker_exchange]; simp only [Category.assoc]
    _ = Q ≫ L ◁ ((λ_ R).inv ≫ (𝟙_ C ◁ y ≫ c ▷ R) ≫ (α_ F F R).hom) ≫ (α_ L F (F ⊗ R)).inv := by
        rw [h]; monoidal
    _ = _ := by
        rw [whisker_exchange, nestCopairing]; monoidal

end Middle

variable [RigidCategory C] [BraidedCategory C] {F : C} {i : ∀ L : C, L ⊗ (ᘁL : C) ⟶ F}
  {θ : 𝟭 C ≅ 𝟭 C}

/-- On a morphism `𝟙 ⟶ L ⊗ Z` the twists of `L` and of `Z` agree. -/
theorem comp_twistUnit (hθ : IsRibbon θ) {L Z : C} (f : 𝟙_ C ⟶ L ⊗ Z) :
    f ≫ (twistUnit θ L).1.asHom ▷ Z = f ≫ L ◁ (twistUnit θ Z).1.asHom := by
  obtain ⟨g, rfl⟩ := ExactPairing.exists_coevaluation_comp_whiskerLeft_eq (W' := (Lᘁ : C)) f
  have h : g ≫ (twistUnit θ Z).1.asHom = (twistUnit θ (Lᘁ : C)).1.asHom ≫ g :=
    intertwines_twistUnit θ g
  have h' : rightAdjointMate (twistUnit θ L).1.asHom = (twistUnit θ (Lᘁ : C)).1.asHom := hθ.2 L
  rw [Category.assoc, Category.assoc, ← MonoidalCategory.whiskerLeft_comp, h,
    MonoidalCategory.whiskerLeft_comp, ← h', coevaluation_comp_rightAdjointMate_assoc,
    whisker_exchange]

variable (H : HasStrandTwists θ i)

/-- **The twist of the strands before a place is that of the strands after it**, on the morphisms
from the unit.  The place is between the strands of a coend. -/
theorem comp_prefixTwist (hθ : IsRibbon θ) {U W : C} (f : 𝟙_ C ⟶ (U ⊗ F) ⊗ W) :
    f ≫ (prefixTwist H U).1.asHom ▷ W = f ≫ (joinAt H U W).1.asHom := by
  obtain ⟨ψ, hψ⟩ := exists_eq_whiskerRight (fun W => (joinAt H U W).1.asHom)
    fun _ _ g => intertwines_joinAt_whiskerLeft H U g
  rw [hψ]
  refine congrArg (f ≫ · ▷ W) (legMap_ext H.toIsLegFamily fun X => eq_of_point fun W' f' => ?_)
  have h1 := intertwines_prefixTwist H U X
  have h2 := intertwines_joinAt H U X W'
  have h3 := comp_twistUnit hθ (f' ≫ (α_ (U ⊗ X) (ᘁX : C) W').hom)
  unfold Intertwines at h1 h2
  rw [Category.assoc, Category.assoc] at h3
  rw [h1, comp_whiskerRight, comp_whiskerRight, ← Category.assoc f' (_ ▷ _) (ψ ▷ _), ← hψ,
    Category.assoc, h2, onLeft_val, carry_val, onRight_val, Iso.symm_inv, Iso.symm_hom,
    Category.assoc, Category.assoc, ← reassoc_of% h3, associator_inv_naturality_left_assoc,
    Iso.hom_inv_id_assoc]

omit [BraidedCategory C] in
/-- The twist of a second strand and of the object after it, on a leg. -/
theorem leg_suffixTwist (X W : C) :
    i X ▷ W ≫ (suffixTwist H W).1.asHom =
      (α_ X (ᘁX : C) W).hom ≫ X ◁ (twistUnit θ ((ᘁX : C) ⊗ W)).1.asHom ≫
        (α_ X (ᘁX : C) W).inv ≫ i X ▷ W := by
  have h := intertwines_suffixTwist H W X
  unfold Intertwines at h
  rw [← Iso.inv_comp_eq, ← Category.assoc, h, onRight_val]

/-- **The twist of a second strand and of the object after it** is the twist of both with their
monodromy. -/
theorem tailTwist_eq (hθ : IsRibbon θ) {hF : IsDualCoend (𝟭 C) F i} {T : F ≅ F}
    (hT : IsCoendTwist θ hF T.hom) {Y : C}
    {R : F ⊗ Y ≅ F ⊗ Y} (hR : IsRightMonodromy (𝟭 C) F i Y R.hom) :
    ((T ⊗ᵢ θ.app Y) ≪≫ R).hom = (suffixTwist H Y).1.asHom := by
  refine H.right_hom_ext fun X => Eq.trans ?_ (leg_suffixTwist H X Y).symm
  obtain ⟨t, ht⟩ : ∃ t : ∀ X : C, X ⟶ X, t = fun X => θ.hom.app X := ⟨_, rfl⟩
  have hT' : i X ≫ T.hom = X ◁ t (ᘁX : C) ≫ i X := by
    have h := hF.1 (θ.hom.app X : X ⟶ X)
    rw [hθ.leftAdjointMate_app X] at h
    rw [ht]
    exact (hT X).trans h
  have hM : (twistUnit θ ((ᘁX : C) ⊗ Y)).1.asHom =
      (t (ᘁX : C) ⊗ₘ t Y) ≫ (β_ (ᘁX : C) Y).hom ≫ (β_ Y (ᘁX : C)).hom := by
    rw [BraidedCategory.braiding_naturality_assoc, BraidedCategory.braiding_naturality, ht]
    exact hθ.1 _ Y
  have hR' : i X ▷ Y ≫ R.hom = (α_ X (ᘁX : C) Y).hom ≫
      X ◁ ((β_ (ᘁX : C) Y).hom ≫ (β_ Y (ᘁX : C)).hom) ≫ (α_ X (ᘁX : C) Y).inv ≫ i X ▷ Y :=
    (hR.2 X).trans (by simp [onTensor])
  have hY : ((T ⊗ᵢ θ.app Y) ≪≫ R).hom = (T.hom ⊗ₘ t Y) ≫ R.hom := by rw [ht]; rfl
  change i X ▷ Y ≫ _ = _
  rw [hY, hM, MonoidalCategory.tensorHom_def, Category.assoc, ← comp_whiskerRight_assoc, hT',
    comp_whiskerRight_assoc, ← whisker_exchange_assoc, hR']
  simp only [MonoidalCategory.tensorHom_def]
  monoidal

variable {Δ : F ⟶ F ⊗ F} (hΔ : ∀ X : C, i X ≫ Δ = coendComulLeg X ≫ (i X ⊗ₘ i X))

include hΔ in
omit [BraidedCategory C] in
/-- The coproduct keeps the first strand in the first factor. -/
theorem prefixTwist_comp_comul (U : C) :
    U ◁ Δ ≫ (α_ U F F).inv ≫ (prefixTwist H U).1.asHom ▷ F =
      (prefixTwist H U).1.asHom ≫ U ◁ Δ ≫ (α_ U F F).inv := by
  refine legMap_ext H.toIsLegFamily fun X => ?_
  obtain ⟨t, ht⟩ : ∃ t : U ⊗ X ⟶ U ⊗ X, t = (twistUnit θ (U ⊗ X)).1.asHom := ⟨_, rfl⟩
  obtain ⟨p, hp⟩ : ∃ p : U ⊗ F ⟶ U ⊗ F, p = (prefixTwist H U).1.asHom := ⟨_, rfl⟩
  have h : legMap i U X ≫ p = t ▷ (ᘁX : C) ≫ legMap i U X :=
    hp ▸ ht ▸ intertwines_prefixTwist H U X
  have h' : legMap i U X ≫ U ◁ Δ ≫ (α_ U F F).inv =
      (U ⊗ X) ◁ ((λ_ (ᘁX : C)).inv ≫ η_ (ᘁX : C) X ▷ (ᘁX : C)) ⊗≫ (legMap i U X ⊗ₘ i X) := by
    rw [legMap, Category.assoc, ← MonoidalCategory.whiskerLeft_comp_assoc, hΔ, coendComulLeg]
    simp only [MonoidalCategory.tensorHom_def]
    monoidal
  rw [reassoc_of% h', ← hp, reassoc_of% h, h']
  calc _ = (U ⊗ X) ◁ ((λ_ (ᘁX : C)).inv ≫ η_ (ᘁX : C) X ▷ (ᘁX : C)) ⊗≫
        ((legMap i U X ≫ p) ⊗ₘ i X) := by
        simp only [MonoidalCategory.tensorHom_def', comp_whiskerRight]
        monoidal
    _ = ((U ⊗ X) ◁ ((λ_ (ᘁX : C)).inv ≫ η_ (ᘁX : C) X ▷ (ᘁX : C)) ≫ t ▷ _) ⊗≫
        (legMap i U X ⊗ₘ i X) := by
        rw [h]
        simp only [MonoidalCategory.tensorHom_def, comp_whiskerRight, Category.assoc]
        monoidal
    _ = _ := by
        rw [whisker_exchange]
        simp only [monoidalComp, Category.assoc]

include hΔ in
omit [BraidedCategory C] in
/-- The coproduct keeps the second strand in the second factor. -/
theorem suffixTwist_comp_comul (W : C) :
    Δ ▷ W ≫ (α_ F F W).hom ≫ F ◁ (suffixTwist H W).1.asHom =
      (suffixTwist H W).1.asHom ≫ Δ ▷ W ≫ (α_ F F W).hom := by
  refine H.right_hom_ext fun X => ?_
  obtain ⟨t, ht⟩ : ∃ t : (ᘁX : C) ⊗ W ⟶ (ᘁX : C) ⊗ W, t = (twistUnit θ ((ᘁX : C) ⊗ W)).1.asHom :=
    ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q : F ⊗ W ⟶ F ⊗ W, q = (suffixTwist H W).1.asHom :=
    ⟨_, rfl⟩
  have h : i X ▷ W ≫ q = (α_ X (ᘁX : C) W).hom ≫ X ◁ t ≫ (α_ X (ᘁX : C) W).inv ≫ i X ▷ W :=
    hq ▸ ht ▸ leg_suffixTwist H X W
  have h' : i X ▷ W ≫ Δ ▷ W ≫ (α_ F F W).hom =
      𝟙 _ ⊗≫ ((ρ_ X).inv ≫ X ◁ η_ (ᘁX : C) X) ▷ ((ᘁX : C) ⊗ W) ⊗≫ (i X ⊗ₘ (i X ▷ W)) := by
    rw [← comp_whiskerRight_assoc, hΔ, coendComulLeg]
    simp only [MonoidalCategory.tensorHom_def]
    monoidal
  rw [reassoc_of% h', ← hq, reassoc_of% h, h']
  calc _ = 𝟙 _ ⊗≫ ((ρ_ X).inv ≫ X ◁ η_ (ᘁX : C) X) ▷ ((ᘁX : C) ⊗ W) ⊗≫
        (i X ⊗ₘ (i X ▷ W ≫ q)) := by
        simp only [MonoidalCategory.tensorHom_def, MonoidalCategory.whiskerLeft_comp]
        monoidal
    _ = 𝟙 _ ⊗≫ (((ρ_ X).inv ≫ X ◁ η_ (ᘁX : C) X) ▷ ((ᘁX : C) ⊗ W) ≫ _ ◁ t) ⊗≫
        (i X ⊗ₘ (i X ▷ W)) := by
        rw [h]
        simp only [MonoidalCategory.tensorHom_def', MonoidalCategory.whiskerLeft_comp]
        monoidal
    _ = _ := by
        rw [← whisker_exchange]
        monoidal

include hΔ in
/-- A pair inserted in a copairing carries the twist of the strands before its middle to that of
the strands after it. -/
theorem nestCopairing_comp_prefixTwist (hθ : IsRibbon θ) (Λ : 𝟙_ C ⟶ F) {U W : C}
    (Q : 𝟙_ C ⟶ U ⊗ W) :
    nestCopairing Q (Λ ≫ Δ) (𝟙 (F ⊗ W)) ≫ (prefixTwist H U).1.asHom ▷ (F ⊗ W) =
      nestCopairing Q (Λ ≫ Δ) (𝟙 (F ⊗ W)) ≫
        (U ⊗ F) ◁ (suffixTwist H W).1.asHom := by
  obtain ⟨p, hp⟩ : ∃ p : U ⊗ F ⟶ U ⊗ F, p = (prefixTwist H U).1.asHom := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q : F ⊗ W ⟶ F ⊗ W, q = (suffixTwist H W).1.asHom :=
    ⟨_, rfl⟩
  have hp' := prefixTwist_comp_comul H hΔ U
  have hq' := suffixTwist_comp_comul H hΔ W
  have h := comp_prefixTwist H hθ (Q ≫ U ◁ ((λ_ W).inv ≫ Λ ▷ W) ≫ (α_ U F W).inv)
  have hj : (joinAt H U W).1.asHom = (α_ U F W).hom ≫ U ◁ q ≫ (α_ U F W).inv := by
    rw [hq]; rfl
  rw [← hp] at h hp' ⊢
  rw [← hq] at hq' ⊢
  rw [hj] at h
  calc _ = (Q ≫ U ◁ ((λ_ W).inv ≫ Λ ▷ W) ≫ (α_ U F W).inv) ≫
        (U ◁ Δ ≫ (α_ U F F).inv ≫ p ▷ F) ▷ W ≫ (α_ (U ⊗ F) F W).hom := by
        rw [nestCopairing]; monoidal
    _ = ((Q ≫ U ◁ ((λ_ W).inv ≫ Λ ▷ W) ≫ (α_ U F W).inv) ≫ p ▷ W) ≫
        (U ◁ Δ ≫ (α_ U F F).inv) ▷ W ≫ (α_ (U ⊗ F) F W).hom := by
        rw [hp']; monoidal
    _ = Q ≫ U ◁ ((λ_ W).inv ≫ Λ ▷ W) ≫ U ◁ (q ≫ Δ ▷ W ≫ (α_ F F W).hom) ≫
        (α_ U F (F ⊗ W)).inv := by
        rw [h]; monoidal
    _ = _ := by
        rw [← hq', nestCopairing]; monoidal

include hΔ in
/-- **The twists on the two sides of the copairing**: the twist of the strands up to the first
strand of a factor is the twist of the strands from the second strand of the opposite factor on. -/
theorem midCopairing_comp_tower (hθ : IsRibbon θ) (Λ : 𝟙_ C ⟶ F)
    {A : ∀ m, F ⊗ tensorPow F m ≅ F ⊗ tensorPow F m}
    (hA : ∀ m, (A m).hom = (suffixTwist H (tensorPow F m)).1.asHom) :
    ∀ (n : ℕ) (j : Fin n),
      midCopairing (Λ ≫ Δ) n ≫ (tower (prefixAt H) (j + 1) n).1.asHom ▷ tensorPow F n =
        midCopairing (Λ ≫ Δ) n ≫ leftPow F n ◁ (atTail A n j.rev).hom
  | 0, j => j.elim0
  | n + 1, j => by
    refine Fin.lastCases ?_ (fun l => ?_) j
    · rw [Fin.rev_last, Fin.val_last, tower_self]
      exact (nestCopairing_comp_prefixTwist H hΔ hθ Λ _).trans
        (congrArg (fun f => midCopairing (Λ ≫ Δ) (n + 1) ≫ leftPow F (n + 1) ◁ f) (hA n).symm)
    · rw [Fin.rev_castSucc, Fin.val_castSucc, tower_succ _ (by omega)]
      exact nestCopairing_comp_outside (midCopairing_comp_tower hθ Λ hA n l)

end StatementNotions.DGGPR
