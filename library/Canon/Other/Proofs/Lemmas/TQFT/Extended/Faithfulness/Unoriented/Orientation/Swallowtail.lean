import Canon.Other.Proofs.Lemmas.TQFT.Extended.Faithfulness.Unoriented.Orientation.Straighten
import Canon.Other.Proofs.Lemmas.TQFT.Extended.Faithfulness.Unoriented.Orientation.ZigzagNaturality

/-!
# The swallowtail of oriented cusps read in the unoriented bicategory

The oriented cusps read in the unoriented bicategory are the cusps of the point and of the
reflected zigzag, moved along symmetry cells. So their swallowtail is that of the unoriented
presentation, conjugated by a symmetry cell, hence trivial.

## Main results

* `Bord2.Unoriented.minusCuspIso_eq`, `Bord2.Unoriented.orientedReading_swallowtail`.
-/

namespace Canon.Bord2.Unoriented

open CategoryTheory Bicategory SymmetricMonoidalBicategoryData SymmetricMonoidalComputad
  SymmetricMonoidalPresentation SymmetricMonoidalPresentation.Free

/-- Two identities tensored, as isomorphisms. -/
theorem tensorIso_refl {M : Type*} [Bicategory M] [SymmetricMonoidalBicategory M] {a a' b b' : M}
    (f : a ⟶ a') (g : b ⟶ b') : tensorIso (Iso.refl f) (Iso.refl g) = Iso.refl (tensorHom f g) :=
  Iso.ext (HomFunctor.tensorHom₂_id f g)

/-- Changing the evaluation of a zigzag twice. -/
theorem zigzagSndCongr_comp {M : Type*} [Bicategory M] [SymmetricMonoidalBicategory M] {a b : M}
    {e e₁ e₂ : tensorObj a b ⟶ unit} {c : unit ⟶ tensorObj b a} (i : e ≅ e₁) (i' : e₁ ≅ e₂) :
    zigzagSndCongr (i ≪≫ i') (Iso.refl c) =
      zigzagSndCongr i (Iso.refl c) ≪≫ zigzagSndCongr i' (Iso.refl c) := by
  have h : tensorIso (Iso.refl (𝟙 b)) (i ≪≫ i') =
      tensorIso (Iso.refl (𝟙 b)) i ≪≫ tensorIso (Iso.refl (𝟙 b)) i' :=
    Iso.ext (((HomFunctor.tensorHom₂_comp _ _ _ _).symm.trans (congrArg
      (fun t => tensorHom₂ t (i ≪≫ i').hom) (Category.id_comp _))).symm)
  simp only [zigzagSndCongr, h, tensorIso_refl, refl_whiskerRight_trans]
  ext
  simp only [Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, comp_whiskerRight,
    Bicategory.whiskerLeft_comp]

/-- Twisting the evaluation of a zigzag by a cell that squares to the syllepsis: the comparisons
with the other zigzag agree. -/
theorem zigzagFlip_turn {M : Type*} [Bicategory M] [SymmetricMonoidalBicategory M] {x : M}
    {e : tensorObj x x ⟶ unit} {c : unit ⟶ tensorObj x x} (T : e ≅ braiding x x ≫ e)
    (hT : T ≪≫ whiskerLeftIso (braiding x x) T = evBraidTwice e) :
    ((zigzagFlip (braiding x x ≫ e) c).symm ≪≫
        zigzagSndCongr (evBraidTwice e).symm (Iso.refl _)).symm ≪≫
      (zigzagFstCongr T (Iso.refl c)).symm =
    zigzagSndCongr T (Iso.refl _) ≪≫ zigzagFlip e c := by
  have hn : (zigzagFlip e c).hom ≫ (zigzagFstCongr T (Iso.refl c)).hom =
      (zigzagSndCongr (whiskerLeftIso (braiding x x) T) (Iso.refl _)).hom ≫
        (zigzagFlip (braiding x x ≫ e) c).hom := by
    rw [zigzagFlip_natural T (Iso.refl c),
      show whiskerRightIso (Iso.refl c) (braiding x x) = Iso.refl _ from
        Iso.ext (id_whiskerRight _ _)]
  have hs : zigzagSndCongr (evBraidTwice e).symm (Iso.refl (c ≫ braiding x x)) ≪≫
      zigzagSndCongr T (Iso.refl _) ≪≫
        zigzagSndCongr (whiskerLeftIso (braiding x x) T) (Iso.refl _) =
      Iso.refl _ := by
    rw [← zigzagSndCongr_comp, ← zigzagSndCongr_comp, hT, Iso.symm_self_id]
    simp only [zigzagSndCongr, tensorIso_refl, refl_whiskerRight_trans]
    ext
    simp
  have hs' := congrArg Iso.hom hs
  ext
  simp only [Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv, Iso.refl_hom,
    Category.assoc, Iso.inv_comp_eq, Iso.comp_inv_eq] at hs' ⊢
  rw [hn, reassoc_of% hs']

/-- The cusp of the negative point is that of the reflected zigzag. -/
theorem minusCuspIso_eq : minusCuspIso =
    zigzagSndCongr evTurn (Iso.refl _) ≪≫ zigzagFlip evHom coevHom ≪≫ pointCuspIso :=
  (Iso.trans_assoc _ _ _).symm.trans
    ((congrArg (· ≪≫ pointCuspIso) (zigzagFlip_turn evTurn turn_twice.1)).trans
      (Iso.trans_assoc _ _ _))

/-- A change of the coevaluation of the second zigzag alone, and one of the evaluation alone. -/
theorem zigzagSndCongr_refl_hom {M : Type*} [Bicategory M] [SymmetricMonoidalBicategory M] {a b : M}
    {e e₁ : tensorObj a b ⟶ unit} {c c₁ : unit ⟶ tensorObj b a} (i : e ≅ e₁) (j : c ≅ c₁) :
    (zigzagSndCongr (Iso.refl e) j).hom =
        (SymmetricMonoidalBicategoryData.leftUnitor b).inv ◁
          (tensorHom₂ j.hom (𝟙 (𝟙 b))) ▷ _ ∧
      (zigzagSndCongr i (Iso.refl c)).hom =
        (SymmetricMonoidalBicategoryData.leftUnitor b).inv ◁ _ ◁
          (SymmetricMonoidalBicategoryData.associator b a b).hom ◁
            tensorHom₂ (𝟙 (𝟙 b)) i.hom ▷ _ := by
  constructor
  · simp only [zigzagSndCongr, tensorIso_refl]
    simp only [whiskerLeftIso_hom, Iso.trans_hom, whiskerRightIso_hom, Iso.refl_hom,
      id_whiskerRight, Bicategory.whiskerLeft_id, Category.comp_id]
    rfl
  · simp only [zigzagSndCongr, tensorIso_refl, refl_whiskerRight_trans]
    rfl

/-- The death of the reflected zigzag, from the cusp of the negative point. -/
theorem presentedReflected_hom : presentedReflected.hom =
    (zigzagSndCongr (Iso.refl evHom) coevTurn).hom ≫ minusCuspIso.hom := by
  rw [minusCuspIso_eq]
  exact (congrArg₂ (fun X Y => X ≫ Y ≫ (zigzagFlip evHom coevHom).hom ≫ pointCuspIso.hom)
    (zigzagSndCongr_refl_hom (Iso.refl evHom) coevTurn).1
    (zigzagSndCongr_refl_hom evTurn (Iso.refl (coevHom ≫ braiding point point))).2).symm

/-- A composite of the form of a swallowtail, with all its parts moved along isomorphisms. -/
theorem swallowtail_conj {B : Type*} [Bicategory B] {x P : B} {c c' : x ⟶ P}
    {A A' L L' : P ⟶ P} (T : c ≅ c') {u : 𝟙 P ⟶ A} {v : L ⟶ 𝟙 P} (a : A ≅ A') (l : L ≅ L')
    {K : c ≫ A ⟶ c ≫ L} {K' : c' ≫ A' ⟶ c' ≫ L'}
    (hK : K ≫ T.hom ▷ L ≫ c' ◁ l.hom = (T.hom ▷ A ≫ c' ◁ a.hom) ≫ K')
    (h : (ρ_ c).inv ≫ c ◁ u ≫ K ≫ c ◁ v ≫ (ρ_ c).hom = 𝟙 c) :
    (ρ_ c').inv ≫ c' ◁ (u ≫ a.hom) ≫ K' ≫ c' ◁ (l.inv ≫ v) ≫ (ρ_ c').hom = 𝟙 c' := by
  have hK' : c' ◁ a.hom ≫ K' = T.inv ▷ A ≫ K ≫ T.hom ▷ L ≫ c' ◁ l.hom := by
    rw [hK, Category.assoc, inv_hom_whiskerRight_assoc]
  calc _ = (ρ_ c').inv ≫ c' ◁ u ≫ (c' ◁ a.hom ≫ K') ≫ c' ◁ l.inv ≫ c' ◁ v ≫ (ρ_ c').hom := by
        simp only [Bicategory.whiskerLeft_comp, Category.assoc]
    _ = (ρ_ c').inv ≫ (c' ◁ u ≫ T.inv ▷ A) ≫ K ≫ (T.hom ▷ L ≫ c' ◁ v) ≫ (ρ_ c').hom := by
        rw [hK']
        simp only [Category.assoc, whiskerLeft_hom_inv_assoc]
    _ = T.inv ≫ ((ρ_ c).inv ≫ c ◁ u ≫ K ≫ c ◁ v ≫ (ρ_ c).hom) ≫ T.hom := by
        have h₁ : c' ◁ u ≫ T.inv ▷ A = T.inv ▷ 𝟙 P ≫ c ◁ u := whisker_exchange _ _
        have h₂ : T.hom ▷ L ≫ c' ◁ v = c ◁ v ≫ T.hom ▷ 𝟙 P := (whisker_exchange _ _).symm
        rw [h₁, h₂]
        simp
    _ = _ := by rw [h, Category.id_comp, Iso.inv_hom_id]

/-- A swallowtail with a twisted coevaluation is the untwisted one, conjugated by the twist. -/
theorem swallowtail_turn {M : Type*} [Bicategory M] [SymmetricMonoidalBicategory M] {x : M}
    {e : tensorObj x x ⟶ unit} {c c' : unit ⟶ tensorObj x x} (T : c ≅ c')
    (p : zigzagFst e c ≅ 𝟙 x) {q : zigzagSnd e c ⟶ 𝟙 x} (m : zigzagSnd e c' ⟶ 𝟙 x)
    (hq : q = (zigzagSndCongr (Iso.refl e) T).hom ≫ m)
    (h : (ρ_ c).inv ≫ c ◁ ((tensorId x x).inv ≫ tensorHom₂ (𝟙 (𝟙 x)) p.inv) ≫
      (zigzagCoevIso e c).hom ≫ c ◁ (tensorHom₂ q (𝟙 (𝟙 x)) ≫ (tensorId x x).hom) ≫
        (ρ_ c).hom = 𝟙 c) :
    (ρ_ c').inv ≫
      c' ◁ ((tensorId x x).inv ≫
        tensorHom₂ (𝟙 (𝟙 x)) ((zigzagFstCongr (Iso.refl e) T).symm ≪≫ p).inv) ≫
      (zigzagCoevIso e c').hom ≫
      c' ◁ (tensorHom₂ m (𝟙 (𝟙 x)) ≫ (tensorId x x).hom) ≫ (ρ_ c').hom = 𝟙 c' := by
  have hu : (tensorId x x).inv ≫
      tensorHom₂ (𝟙 (𝟙 x)) ((zigzagFstCongr (Iso.refl e) T).symm ≪≫ p).inv =
      ((tensorId x x).inv ≫ tensorHom₂ (𝟙 (𝟙 x)) p.inv) ≫
        (tensorIso (Iso.refl (𝟙 x)) (zigzagFstCongr (Iso.refl e) T)).hom := by
    rw [Category.assoc]
    refine congrArg (_ ≫ ·) ?_
    exact (congrArg (fun t => tensorHom₂ t _) (Category.id_comp _).symm).trans
      (HomFunctor.tensorHom₂_comp _ _ _ _)
  have hv : tensorHom₂ m (𝟙 (𝟙 x)) ≫ (tensorId x x).hom =
      (tensorIso (zigzagSndCongr (Iso.refl e) T) (Iso.refl (𝟙 x))).inv ≫
        tensorHom₂ q (𝟙 (𝟙 x)) ≫ (tensorId x x).hom := by
    rw [← Category.assoc, hq]
    refine congrArg (· ≫ _) ?_
    exact ((HomFunctor.tensorHom₂_comp _ _ _ _).symm.trans (congrArg₂ (fun s t => tensorHom₂ s t)
      (Iso.inv_hom_id_assoc _ _) (Category.id_comp _))).symm
  rw [hu, hv]
  refine swallowtail_conj T _ _ ?_ h
  have hn := zigzagCoevIso_natural (Iso.refl e) T
  simpa only [Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom] using hn

/-- The swallowtail of the oriented cusps read in the unoriented bicategory. -/
theorem orientedReading_swallowtail :
    (ρ_ (coevHom ≫ braiding point point)).inv ≫
      (coevHom ≫ braiding point point) ◁
        ((tensorId point point).inv ≫ tensorHom₂ (𝟙 (𝟙 point)) plusCuspIso.inv) ≫
      (zigzagCoevIso evHom (coevHom ≫ braiding point point)).hom ≫
      (coevHom ≫ braiding point point) ◁
        (tensorHom₂ minusCuspIso.hom (𝟙 (𝟙 point)) ≫ (tensorId point point).hom) ≫
      (ρ_ (coevHom ≫ braiding point point)).hom = 𝟙 (coevHom ≫ braiding point point) :=
  swallowtail_turn coevTurn pointCuspIso minusCuspIso.hom presentedReflected_hom
    (presented_eq .swallowtail)

end Canon.Bord2.Unoriented
