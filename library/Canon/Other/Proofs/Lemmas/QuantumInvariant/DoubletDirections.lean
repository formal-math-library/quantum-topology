import Canon.Other.Proofs.Lemmas.Knot.Tangle.StrandReversal
import Canon.Other.Proofs.Lemmas.QuantumGroup.Unrolled.DoubletSkein
import Canon.Other.Proofs.Lemmas.QuantumInvariant.EvaluationReversal

/-!
# Directions of strands coloured by the two-dimensional module

The self-duality of the two-dimensional module carries an end of either direction to the module
and matches the four duality morphisms, so that reversing strands coloured by it is a change of
ends that keeps the evaluation. A crossing of two such strands evaluates to the combination of
its two smoothings, whatever the directions.

## Main results

* `Canon.UnrolledWeightModule.matchesDualities_reversalIso`
* `Canon.UnrolledWeightModule.evalPath_crossing_smoothings`
-/

noncomputable section

open CategoryTheory MonoidalCategory

namespace Canon.UnrolledWeightModule

open SlicedTangle RenormalizedInvariant

variable {r : ℕ} [r.AtLeastTwo]

/-- An end coloured by the two-dimensional module, carried to the module. -/
def doubletEndIso : ∀ d : Bool, endObject id (doublet r, d) ≅ doublet r
  | true => Iso.refl _
  | false => (doubletDualIso r).symm

/-- The cups of both directions are the cup of the module. -/
theorem cupMap_doubletEndIso (d : Bool) :
    cupMap id (doublet r, d) ≫ ((doubletEndIso d).hom ⊗ₘ (doubletEndIso (!d)).hom) =
      doubletCup r := by
  cases d
  · exact (congrArg (_ ≫ ·) (tensorHom_id _ _)).trans leftCoevaluation_doubletDualIso
  · exact congrArg (_ ≫ ·) (id_tensorHom _ _)

/-- The caps of both directions are the cap of the module. -/
theorem capMap_doubletEndIso (d : Bool) :
    ((doubletEndIso d).inv ⊗ₘ (doubletEndIso (!d)).inv) ≫ capMap id (doublet r, d) =
      doubletCap r := by
  cases d
  · exact congrArg (· ≫ _) (tensorHom_id _ _)
  · exact (congrArg (· ≫ _) (id_tensorHom _ _)).trans doubletDualIso_leftEvaluation

section Monoidal

variable {C : Type*} [Category C] [MonoidalCategory C]

/-- A state carried to one pair of objects by two pairs of isomorphisms. -/
private lemma cup_carry {A B A' B' X Y : C}
    {c : 𝟙_ C ⟶ A ⊗ B} {c' : 𝟙_ C ⟶ A' ⊗ B'} {k : 𝟙_ C ⟶ X ⊗ Y} {i : A ≅ X} {j : B ≅ Y}
    {i' : A' ≅ X} {j' : B' ≅ Y} (h : c ≫ (i.hom ⊗ₘ j.hom) = k)
    (h' : c' ≫ (i'.hom ⊗ₘ j'.hom) = k) :
    c ≫ ((i ≪≫ i'.symm).hom ⊗ₘ (j ≪≫ j'.symm).hom) = c' := by
  rw [Iso.trans_hom, Iso.trans_hom, ← tensorHom_comp_tensorHom, reassoc_of% h, ← h',
    Category.assoc]
  simp

/-- A form carried from one pair of objects by two pairs of isomorphisms. -/
private lemma cap_carry {A B A' B' X Y : C}
    {c : A ⊗ B ⟶ 𝟙_ C} {c' : A' ⊗ B' ⟶ 𝟙_ C} {k : X ⊗ Y ⟶ 𝟙_ C} {i : A ≅ X} {j : B ≅ Y}
    {i' : A' ≅ X} {j' : B' ≅ Y} (h : (i.inv ⊗ₘ j.inv) ≫ c = k)
    (h' : (i'.inv ⊗ₘ j'.inv) ≫ c' = k) :
    c = ((i ≪≫ i'.symm).hom ⊗ₘ (j ≪≫ j'.symm).hom) ≫ c' := by
  rw [Iso.trans_hom, Iso.trans_hom, ← tensorHom_comp_tensorHom, Category.assoc,
    show (i'.symm.hom ⊗ₘ j'.symm.hom) ≫ c' = k from h', ← h]
  simp

/-- A state put at the left of a line. -/
private def placeCup {A B : C} (c : 𝟙_ C ⟶ A ⊗ B)
    (R : C) : R ⟶ A ⊗ B ⊗ R :=
  (λ_ R).inv ≫ c ▷ R ≫ (α_ A B R).hom

private lemma placeCup_carry {A B X Y R R' : C}
    {c : 𝟙_ C ⟶ A ⊗ B} {k : 𝟙_ C ⟶ X ⊗ Y} {i : A ⟶ X} {j : B ⟶ Y} (h : c ≫ (i ⊗ₘ j) = k)
    (g : R ⟶ R') : placeCup c R ≫ (i ⊗ₘ j ⊗ₘ g) = g ≫ placeCup k R' := by
  simp only [placeCup, Category.assoc, ← associator_naturality]
  rw [whiskerRight_comp_tensorHom_assoc, h, tensorHom_def'_assoc, leftUnitor_inv_naturality_assoc]

variable {A B Y : C} (X : C) (cup : 𝟙_ C ⟶ X ⊗ X) (cap : X ⊗ X ⟶ 𝟙_ C)

/-- Two nested cups. -/
private def nestedCups : 𝟙_ C ⟶ X ⊗ X ⊗ X ⊗ X ⊗ 𝟙_ C :=
  placeCup cup (𝟙_ C) ≫ X ◁ placeCup cup (X ⊗ 𝟙_ C)

/-- Two cups side by side. -/
private def sideCups : 𝟙_ C ⟶ X ⊗ X ⊗ X ⊗ X ⊗ 𝟙_ C :=
  placeCup cup (𝟙_ C) ≫ X ◁ X ◁ placeCup cup (𝟙_ C)

variable {X cup cap}

private lemma nestedCups_cap
    (hz : X ◁ cup ≫ (α_ _ _ _).inv ≫ cap ▷ X = (ρ_ X).hom ≫ (λ_ X).inv) :
    nestedCups X cup ≫ (α_ X X (X ⊗ X ⊗ 𝟙_ C)).inv ≫
        (cap ≫ cup) ▷ (X ⊗ X ⊗ 𝟙_ C) ≫ (α_ _ _ _).hom = sideCups X cup := by
  have h : nestedCups X cup ≫ (α_ X X (X ⊗ X ⊗ 𝟙_ C)).inv ≫ cap ▷ _ ≫ (λ_ _).hom =
      placeCup cup (𝟙_ C) := by
    calc
      _ = placeCup cup (𝟙_ C) ⊗≫ (X ◁ cup ≫ (α_ _ _ _).inv ≫ cap ▷ X) ▷ (X ⊗ 𝟙_ C) ⊗≫ 𝟙 _ := by
        dsimp only [nestedCups, placeCup]
        monoidal
      _ = _ := by
        rw [hz]
        dsimp only [placeCup]
        monoidal
  have e : ∀ {R : C} (g : 𝟙_ C ⟶ R),
      g ≫ placeCup cup R = placeCup cup (𝟙_ C) ≫ X ◁ X ◁ g := fun g => by
    rw [← placeCup_carry (i := 𝟙 X) (j := 𝟙 X) (c := cup) (by simp) g, id_tensorHom, id_tensorHom]
  calc
    _ = (nestedCups X cup ≫ (α_ X X (X ⊗ X ⊗ 𝟙_ C)).inv ≫ cap ▷ _ ≫ (λ_ _).hom) ≫
        placeCup cup _ := by
      simp [placeCup]
    _ = _ := by rw [h, e]; rfl

private lemma nestedCups_crossing {k : Type*} [CommRing k] [Preadditive C] [Linear k C]
    [MonoidalPreadditive C] [MonoidalLinear k C] {b : X ⊗ X ⟶ X ⊗ X} {q q' : k}
    (hb : b = q • 𝟙 (X ⊗ X) + q' • (cap ≫ cup))
    (hz : X ◁ cup ≫ (α_ _ _ _).inv ≫ cap ▷ X = (ρ_ X).hom ≫ (λ_ X).inv) :
    nestedCups X cup ≫ (α_ X X (X ⊗ X ⊗ 𝟙_ C)).inv ≫ b ▷ (X ⊗ X ⊗ 𝟙_ C) ≫ (α_ _ _ _).hom =
      q • nestedCups X cup + q' • sideCups X cup := by
  rw [hb, MonoidalPreadditive.add_whiskerRight, MonoidalLinear.smul_whiskerRight,
    MonoidalLinear.smul_whiskerRight, Preadditive.add_comp, Preadditive.comp_add,
    Preadditive.comp_add, Linear.smul_comp, Linear.comp_smul, Linear.comp_smul, Linear.smul_comp,
    Linear.comp_smul, Linear.comp_smul, nestedCups_cap hz, id_whiskerRight, Category.id_comp,
    Iso.inv_hom_id, Category.comp_id]

/-- Nested cups carried to one module. -/
private lemma nested_carry {A B A' B' : C} {c : 𝟙_ C ⟶ A ⊗ A'} {c' : 𝟙_ C ⟶ B ⊗ B'}
    {i : A ⟶ X} {i' : A' ⟶ X} {j : B ⟶ X} {j' : B' ⟶ X} (h : c ≫ (i ⊗ₘ i') = cup)
    (h' : c' ≫ (j ⊗ₘ j') = cup) :
    (placeCup c (𝟙_ C) ≫ A ◁ placeCup c' (A' ⊗ 𝟙_ C)) ≫
        (i ⊗ₘ j ⊗ₘ j' ⊗ₘ i' ⊗ₘ 𝟙 (𝟙_ C)) = nestedCups X cup := by
  rw [Category.assoc, whiskerLeft_comp_tensorHom, placeCup_carry h',
    ← tensorHom_comp_whiskerLeft, ← Category.assoc, placeCup_carry h, Category.id_comp]
  rfl

/-- Cups side by side carried to one module. -/
private lemma side_carry {A B A' B' : C} {c : 𝟙_ C ⟶ A ⊗ A'} {c' : 𝟙_ C ⟶ B ⊗ B'}
    {i : A ⟶ X} {i' : A' ⟶ X} {j : B ⟶ X} {j' : B' ⟶ X} (h : c ≫ (i ⊗ₘ i') = cup)
    (h' : c' ≫ (j ⊗ₘ j') = cup) :
    (placeCup c (𝟙_ C) ≫ A ◁ A' ◁ placeCup c' (𝟙_ C)) ≫
        (i ⊗ₘ i' ⊗ₘ j ⊗ₘ j' ⊗ₘ 𝟙 (𝟙_ C)) = sideCups X cup := by
  rw [Category.assoc, whiskerLeft_comp_tensorHom, whiskerLeft_comp_tensorHom, placeCup_carry h',
    ← tensorHom_comp_whiskerLeft, ← tensorHom_comp_whiskerLeft, ← Category.assoc,
    placeCup_carry h, Category.id_comp]
  rfl

/-- A crossing above nested cups carried to one module. -/
private lemma crossing_carry {A B A' B' : C} {c : 𝟙_ C ⟶ A ⊗ A'} {c' : 𝟙_ C ⟶ B ⊗ B'}
    {i : A ⟶ X} {i' : A' ⟶ X} {j : B ⟶ X} {j' : B' ⟶ X} (h : c ≫ (i ⊗ₘ i') = cup)
    (h' : c' ≫ (j ⊗ₘ j') = cup) {β : A ⊗ B ⟶ B ⊗ A} {b : X ⊗ X ⟶ X ⊗ X}
    (hβ : β ≫ (j ⊗ₘ i) = (i ⊗ₘ j) ≫ b) :
    (placeCup c (𝟙_ C) ≫ A ◁ placeCup c' (A' ⊗ 𝟙_ C)) ≫
        ((α_ A B (B' ⊗ A' ⊗ 𝟙_ C)).inv ≫ β ▷ (B' ⊗ A' ⊗ 𝟙_ C) ≫ (α_ _ _ _).hom) ≫
          (j ⊗ₘ i ⊗ₘ j' ⊗ₘ i' ⊗ₘ 𝟙 (𝟙_ C)) =
      nestedCups X cup ≫ (α_ X X (X ⊗ X ⊗ 𝟙_ C)).inv ≫ b ▷ (X ⊗ X ⊗ 𝟙_ C) ≫ (α_ _ _ _).hom := by
  rw [← SlicedTangle.crossing_square hβ, ← nested_carry h h']
  simp only [Category.assoc]

/-- Four changes through one object, inverted. -/
private lemma tensor_trans_inv {A₀ A₁ A₂ A₃ B₀ B₁ B₂ B₃ Y₀ Y₁ Y₂ Y₃ : C}
    (i₀ : A₀ ≅ Y₀) (i₁ : A₁ ≅ Y₁) (i₂ : A₂ ≅ Y₂) (i₃ : A₃ ≅ Y₃)
    (j₀ : B₀ ≅ Y₀) (j₁ : B₁ ≅ Y₁) (j₂ : B₂ ≅ Y₂) (j₃ : B₃ ≅ Y₃) :
    (tensorIso (i₀ ≪≫ j₀.symm) (tensorIso (i₁ ≪≫ j₁.symm) (tensorIso (i₂ ≪≫ j₂.symm)
      (tensorIso (i₃ ≪≫ j₃.symm) (Iso.refl (𝟙_ C)))))).inv =
      (tensorIso j₀ (tensorIso j₁ (tensorIso j₂ (tensorIso j₃ (Iso.refl (𝟙_ C)))))).hom ≫
        (tensorIso i₀ (tensorIso i₁ (tensorIso i₂ (tensorIso i₃ (Iso.refl (𝟙_ C)))))).inv := by
  simp

omit [MonoidalCategory C] in
/-- A linear relation among morphisms, followed by one more. -/
private lemma smul_add_comp {k : Type*} [CommRing k] [Preadditive C] [Linear k C] {O P Q L Z W : C}
    {a : O ⟶ P} {b : P ⟶ L} {a' : O ⟶ Q} {b' : Q ⟶ L} {a'' : O ⟶ W} {b'' : W ⟶ L} {n m : O ⟶ L}
    {q q' : k} (h : a ≫ b = q • n + q' • m) (h' : a' ≫ b' = n) (h'' : a'' ≫ b'' = m) (c : L ⟶ Z) :
    a ≫ b ≫ c = q • (a' ≫ b' ≫ c) + q' • (a'' ≫ b'' ≫ c) := by
  rw [reassoc_of% h, reassoc_of% h', reassoc_of% h'', Preadditive.add_comp, Linear.smul_comp,
    Linear.smul_comp]

end Monoidal

open scoped Classical in
/-- An end whose direction changes only when its colour is the two-dimensional module. -/
def endTurn (X : UnrolledWeightModule r) (d d' : Bool) (h : d = d' ∨ X = doublet r) :
    endObject id (X, d) ≅ endObject id (X, d') :=
  if hX : X = doublet r then
    eqToIso (congrArg (fun Y => endObject id (Y, d)) hX) ≪≫ doubletEndIso d ≪≫
      (doubletEndIso d').symm ≪≫ eqToIso (congrArg (fun Y => endObject id (Y, d')) hX.symm)
  else eqToIso (congrArg (fun b => endObject id (X, b)) (h.resolve_right hX))

theorem endTurn_doublet (d d' : Bool) (h : d = d' ∨ doublet r = doublet r) :
    endTurn (doublet r) d d' h = doubletEndIso d ≪≫ (doubletEndIso d').symm := by
  ext1
  simp [endTurn]

variable {κ : Type} {F : κ → UnrolledWeightModule r} {s : κ → Bool}

/-- The change of ends when strands coloured by the two-dimensional module are reversed. -/
def reversalIso (hs : ∀ q, s q = true → F q = doublet r) (a : TangleEnd κ) :
    endObject F a ≅ endObject id (redirectEnd F s a) :=
  endTurn (F a.1) a.2 (s a.1 ^^ a.2) (by
    cases h : s a.1
    · exact .inl (Bool.false_xor _).symm
    · exact .inr (hs _ h))

/-- Reversing such strands matches the duality morphisms. -/
theorem matchesDualities_reversalIso (hs : ∀ q, s q = true → F q = doublet r) :
    MatchesDualities (redirectEnd_flip F s) (reversalIso hs) := by
  have keyCup : ∀ (X : UnrolledWeightModule r) (d d' d'' : Bool) (e : d'' = !d')
      (h : d = d' ∨ X = doublet r) (h' : (!d) = d'' ∨ X = doublet r),
      cupMap id (X, d) ≫ ((endTurn X d d' h).hom ⊗ₘ (endTurn X (!d) d'' h').hom) =
        cupMap id (X, d') ≫ _ ◁ eqToHom (congrArg (fun b => endObject id (X, b)) e.symm) := by
    intro X d d' d'' e h h'
    subst e
    by_cases hX : X = doublet r
    · subst hX
      rw [endTurn_doublet, endTurn_doublet]
      refine (cup_carry (cupMap_doubletEndIso d) (cupMap_doubletEndIso d')).trans ?_
      exact ((congrArg (_ ≫ ·) (whiskerLeft_id _ _)).trans (Category.comp_id _)).symm
    · obtain rfl := h.resolve_right hX
      simp [endTurn, hX]
      rfl
  have keyCap : ∀ (X : UnrolledWeightModule r) (d d' d'' : Bool) (e : d'' = !d')
      (h : d = d' ∨ X = doublet r) (h' : (!d) = d'' ∨ X = doublet r),
      capMap id (X, d) = ((endTurn X d d' h).hom ⊗ₘ (endTurn X (!d) d'' h').hom) ≫
        _ ◁ eqToHom (congrArg (fun b => endObject id (X, b)) e) ≫ capMap id (X, d') := by
    intro X d d' d'' e h h'
    subst e
    by_cases hX : X = doublet r
    · subst hX
      rw [endTurn_doublet, endTurn_doublet]
      refine (cap_carry (capMap_doubletEndIso d) (capMap_doubletEndIso d')).trans ?_
      exact congrArg (_ ≫ ·)
        ((congrArg (· ≫ _) (whiskerLeft_id _ _)).trans (Category.id_comp _)).symm
    · obtain rfl := h.resolve_right hX
      simp [endTurn, hX]
      rfl
  have key : ∀ a : TangleEnd κ, (s a.1 ^^ a.flip.2) = !(s a.1 ^^ a.2) := fun a => by
    cases h : s a.1 <;> simp [TangleEnd.flip]
  have hcup : ∀ a : TangleEnd κ, cupMap F a = cupMap id (F a.1, a.2) := by
    rintro ⟨q, _ | _⟩ <;> rfl
  have hcap : ∀ a : TangleEnd κ, capMap F a = capMap id (F a.1, a.2) := by
    rintro ⟨q, _ | _⟩ <;> rfl
  constructor
  · intro a
    rw [hcup]
    exact keyCup (F a.1) a.2 _ _ (key a) _ _
  · intro a
    rw [hcap]
    exact keyCap (F a.1) a.2 _ _ (key a) _ _

/-- The cup and the cap of the two-dimensional module straighten out. -/
theorem doubletCup_doubletCap_zigzag :
    doublet r ◁ doubletCup r ≫ (α_ _ _ _).inv ≫ doubletCap r ▷ doublet r =
      (ρ_ _).hom ≫ (λ_ _).inv :=
  @ExactPairing.coevaluation_evaluation _ _ _ (doublet r) (doublet r)
    (exactPairingCongrRight (X := doublet r) (doubletDualIso r))

section

/-- Four ends carried to the module. -/
private def lineFour (d₀ d₁ d₂ d₃ : Bool) :
    endsObject id [(doublet r, d₀), (doublet r, d₁), (doublet r, d₂), (doublet r, d₃)] ≅
      doublet r ⊗ doublet r ⊗ doublet r ⊗ doublet r ⊗ 𝟙_ _ :=
  tensorIso (doubletEndIso d₀) (tensorIso (doubletEndIso d₁)
    (tensorIso (doubletEndIso d₂) (tensorIso (doubletEndIso d₃) (Iso.refl _))))

private lemma eval_nested (d d' : Bool)
    (h : IsPath [] ([⟨[], .cup (doublet r, d), []⟩,
        ⟨[(doublet r, d)], .cup (doublet r, d'), [(doublet r, !d)]⟩] :
        List (Slice _ (CouponColour (UnrolledWeightModule r))))
      [(doublet r, d), (doublet r, d'), (doublet r, !d'), (doublet r, !d)]) :
    evalPath id couponColour _ h ≫ (lineFour d d' (!d') (!d)).hom =
      nestedCups (doublet r) (doubletCup r) := by
  simp only [evalPath, Slice.eval]
  erw [padEnds_cons, padEnds_cup, padEnds_cup]
  exact nested_carry (cupMap_doubletEndIso d) (cupMap_doubletEndIso d')

private lemma eval_side (d d' : Bool)
    (h : IsPath [] ([⟨[], .cup (doublet r, d), []⟩,
        ⟨[(doublet r, d), (doublet r, !d)], .cup (doublet r, d'), []⟩] :
        List (Slice _ (CouponColour (UnrolledWeightModule r))))
      [(doublet r, d), (doublet r, !d), (doublet r, d'), (doublet r, !d')]) :
    evalPath id couponColour _ h ≫ (lineFour d (!d) d' (!d')).hom =
      sideCups (doublet r) (doubletCup r) := by
  simp only [evalPath, Slice.eval]
  erw [padEnds_cons, padEnds_cons, padEnds_cup, padEnds_cup]
  exact side_carry (cupMap_doubletEndIso d) (cupMap_doubletEndIso d')

private lemma eval_crossing (d d' : Bool)
    (h : IsPath [] ([⟨[], .cup (doublet r, d'), []⟩,
        ⟨[(doublet r, d')], .cup (doublet r, d), [(doublet r, !d')]⟩,
        ⟨[], .crossing (doublet r, d') (doublet r, d) true, [(doublet r, !d), (doublet r, !d')]⟩] :
        List (Slice _ (CouponColour (UnrolledWeightModule r))))
      [(doublet r, d), (doublet r, d'), (doublet r, !d), (doublet r, !d')]) :
    evalPath id couponColour _ h ≫ (lineFour d d' (!d) (!d')).hom =
      qPow r (1 / 2) • nestedCups (doublet r) (doubletCup r) +
        (qPow r (1 / 2))⁻¹ • sideCups (doublet r) (doubletCup r) := by
  simp only [evalPath, Slice.eval]
  erw [padEnds_cons, padEnds_cup, padEnds_cup, padEnds_crossing]
  rw [← nestedCups_crossing braiding_doublet doubletCup_doubletCap_zigzag,
    ← crossing_carry (cupMap_doubletEndIso d') (cupMap_doubletEndIso d)
      (BraidedCategory.braiding_naturality (doubletEndIso d').hom (doubletEndIso d).hom).symm]
  simp only [Category.assoc]
  rfl

/-- The inverse of four changes of ends, through the module. -/
private lemma fourTurn_inv (d₀ d₁ d₂ d₃ e₀ e₁ e₂ e₃ : Bool) (h₀ h₁ h₂ h₃) :
    (tensorIso (endTurn (doublet r) d₀ e₀ h₀) (tensorIso (endTurn (doublet r) d₁ e₁ h₁)
      (tensorIso (endTurn (doublet r) d₂ e₂ h₂) (tensorIso (endTurn (doublet r) d₃ e₃ h₃)
        (Iso.refl (𝟙_ (UnrolledWeightModule r))))))).inv =
      (lineFour e₀ e₁ e₂ e₃).hom ≫ (lineFour d₀ d₁ d₂ d₃).inv := by
  rw [endTurn_doublet, endTurn_doublet, endTurn_doublet, endTurn_doublet]
  exact tensor_trans_inv _ _ _ _ _ _ _ _

private lemma evalPath_smoothings_aux {X₀ X₁ X₂ X₃ : UnrolledWeightModule r}
    (x₀ : X₀ = doublet r) (x₁ : X₁ = doublet r) (x₂ : X₂ = doublet r) (x₃ : X₃ = doublet r)
    {d₀ d₁ d₂ d₃ e₀ e₁ e₂ e₃ f₀ f₁ f₂ f₃ g₀ g₁ g₂ g₃ : Bool}
    (he₀ : d₀ = e₀ ∨ X₀ = doublet r) (he₁ : d₁ = e₁ ∨ X₁ = doublet r)
    (he₂ : d₂ = e₂ ∨ X₂ = doublet r) (he₃ : d₃ = e₃ ∨ X₃ = doublet r)
    (hf₀ : d₀ = f₀ ∨ X₀ = doublet r) (hf₁ : d₁ = f₁ ∨ X₁ = doublet r)
    (hf₂ : d₂ = f₂ ∨ X₂ = doublet r) (hf₃ : d₃ = f₃ ∨ X₃ = doublet r)
    (hg₀ : d₀ = g₀ ∨ X₀ = doublet r) (hg₁ : d₁ = g₁ ∨ X₁ = doublet r)
    (hg₂ : d₂ = g₂ ∨ X₂ = doublet r) (hg₃ : d₃ = g₃ ∨ X₃ = doublet r)
    (hX : IsPath [] ([⟨[], .cup (X₃, e₃), []⟩, ⟨[(X₃, e₃)], .cup (X₀, e₀), [(X₃, !e₃)]⟩,
        ⟨[], .crossing (X₃, e₃) (X₀, e₀) true, [(X₀, !e₀), (X₃, !e₃)]⟩] :
        List (Slice _ (CouponColour (UnrolledWeightModule r))))
      [(X₀, e₀), (X₃, e₃), (X₂, e₂), (X₁, e₁)])
    (hA : IsPath [] ([⟨[], .cup (X₀, f₀), []⟩, ⟨[(X₀, f₀)], .cup (X₃, f₃), [(X₀, !f₀)]⟩] :
        List (Slice _ (CouponColour (UnrolledWeightModule r))))
      [(X₀, f₀), (X₃, f₃), (X₂, f₂), (X₁, f₁)])
    (hB : IsPath [] ([⟨[], .cup (X₀, g₀), []⟩, ⟨[(X₀, g₀), (X₀, !g₀)], .cup (X₂, g₂), []⟩] :
        List (Slice _ (CouponColour (UnrolledWeightModule r))))
      [(X₀, g₀), (X₃, g₃), (X₂, g₂), (X₁, g₁)]) :
    evalPath id couponColour _ hX ≫ (tensorIso (endTurn X₀ d₀ e₀ he₀) (tensorIso
        (endTurn X₃ d₃ e₃ he₃) (tensorIso (endTurn X₂ d₂ e₂ he₂) (tensorIso
          (endTurn X₁ d₁ e₁ he₁) (Iso.refl (𝟙_ (UnrolledWeightModule r))))))).inv =
      qPow r (1 / 2) • (evalPath id couponColour _ hA ≫ (tensorIso (endTurn X₀ d₀ f₀ hf₀)
        (tensorIso (endTurn X₃ d₃ f₃ hf₃) (tensorIso (endTurn X₂ d₂ f₂ hf₂) (tensorIso
          (endTurn X₁ d₁ f₁ hf₁) (Iso.refl (𝟙_ (UnrolledWeightModule r))))))).inv) +
      (qPow r (1 / 2))⁻¹ • (evalPath id couponColour _ hB ≫ (tensorIso (endTurn X₀ d₀ g₀ hg₀)
        (tensorIso (endTurn X₃ d₃ g₃ hg₃) (tensorIso (endTurn X₂ d₂ g₂ hg₂) (tensorIso
          (endTurn X₁ d₁ g₁ hg₁) (Iso.refl (𝟙_ (UnrolledWeightModule r))))))).inv) := by
  subst x₀ x₁ x₂ x₃
  obtain ⟨rfl, rfl⟩ : e₂ = !e₀ ∧ e₁ = !e₃ := by
    have h := hX
    simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt, TangleEnd.flip] at h
    obtain ⟨rfl, rfl⟩ := h
    simp
  obtain ⟨rfl, rfl⟩ : f₂ = !f₃ ∧ f₁ = !f₀ := by
    have h := hA
    simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt, TangleEnd.flip] at h
    obtain ⟨rfl, rfl⟩ := h
    simp
  obtain ⟨rfl, rfl⟩ : g₃ = !g₀ ∧ g₁ = !g₂ := by
    have h := hB
    simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt, TangleEnd.flip] at h
    obtain ⟨rfl, rfl⟩ := h
    simp
  rw [fourTurn_inv, fourTurn_inv, fourTurn_inv]
  exact smul_add_comp (eval_crossing e₀ e₃ hX) (eval_nested f₀ f₃ hA) (eval_side g₀ g₂ hB) _

end

variable {s' s'' : κ → Bool}

/-- A crossing of strands coloured by the two-dimensional module, read from one of its slots, is
the combination of its two smoothings, each with its own directions. -/
theorem evalPath_crossing_smoothings {a₀ a₁ a₂ a₃ : TangleEnd κ} (h₀ : F a₀.1 = doublet r)
    (h₁ : F a₁.1 = doublet r) (h₂ : F a₂.1 = doublet r) (h₃ : F a₃.1 = doublet r)
    (hs : ∀ q, s q = true → F q = doublet r) (hs' : ∀ q, s' q = true → F q = doublet r)
    (hs'' : ∀ q, s'' q = true → F q = doublet r)
    (hX : IsPath [] ([⟨[], .cup (redirectEnd F s a₃), []⟩,
        ⟨[redirectEnd F s a₃], .cup (redirectEnd F s a₀), [(redirectEnd F s a₃).flip]⟩,
        ⟨[], .crossing (redirectEnd F s a₃) (redirectEnd F s a₀) true,
          [(redirectEnd F s a₀).flip, (redirectEnd F s a₃).flip]⟩] :
        List (Slice _ (CouponColour (UnrolledWeightModule r))))
      ([a₀, a₃, a₂, a₁].map (redirectEnd F s)))
    (hA : IsPath [] ([⟨[], .cup (redirectEnd F s' a₀), []⟩,
        ⟨[redirectEnd F s' a₀], .cup (redirectEnd F s' a₃), [(redirectEnd F s' a₀).flip]⟩] :
        List (Slice _ (CouponColour (UnrolledWeightModule r))))
      ([a₀, a₃, a₂, a₁].map (redirectEnd F s')))
    (hB : IsPath [] ([⟨[], .cup (redirectEnd F s'' a₀), []⟩,
        ⟨[redirectEnd F s'' a₀, (redirectEnd F s'' a₀).flip], .cup (redirectEnd F s'' a₂), []⟩] :
        List (Slice _ (CouponColour (UnrolledWeightModule r))))
      ([a₀, a₃, a₂, a₁].map (redirectEnd F s''))) :
    evalPath id couponColour _ hX ≫ (lineTurn (reversalIso hs) [a₀, a₃, a₂, a₁]).inv =
      qPow r (1 / 2) •
          (evalPath id couponColour _ hA ≫ (lineTurn (reversalIso hs') [a₀, a₃, a₂, a₁]).inv) +
        (qPow r (1 / 2))⁻¹ •
          (evalPath id couponColour _ hB ≫
            (lineTurn (reversalIso hs'') [a₀, a₃, a₂, a₁]).inv) := by
  exact evalPath_smoothings_aux h₀ h₁ h₂ h₃ _ _ _ _ _ _ _ _ _ _ _ _ hX hA hB

end Canon.UnrolledWeightModule
