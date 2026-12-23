import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Normal.CompatibleAt
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.EndUnit.TensorUnitSquare
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.TensorAdjunction
import Canon.Other.Proofs.Lemmas.TQFT.Extended.Faithfulness.Unoriented.Orientation.CuspCoherence

/-!
# Parallel pastings of cusps and symmetry cells

As the pastings of oriented cusps between powers of the circle are shuffles, two pastings out of
a power of the circle of the unoriented presentation which reach one orientation from the straight
one differ by a shuffle. In particular the evaluation, and two evaluations side by side, have no
pastings to themselves but the identity.

## Main results

* `Bord2.Unoriented.exists_isShuffle_of_signed`.
* `Bord2.Unoriented.eq_id_of_isPastingOf_ev`, `Bord2.Unoriented.eq_id_of_isPastingOf_evEv`.
-/

namespace Canon.Bord2.Unoriented

open CategoryTheory Bicategory SymmetricMonoidalBicategoryData SymmetricMonoidalBicategory
  SymmetricMonoidalComputad SymmetricMonoidalPresentation SymmetricMonoidalPresentation.Free

open Oriented (Point)

/-- Whiskering by a left adjoint is injective on endomorphisms of the right adjoint. -/
theorem eq_of_whiskerLeft_eq {B : Type*} [Bicategory B] {a b : B} {e : a ⟶ b} {c : b ⟶ a}
    (u : 𝟙 b ⟶ c ≫ e) (s : e ≫ c ⟶ 𝟙 a)
    (h : (ρ_ e).inv ≫ e ◁ u ⊗≫ s ▷ e ≫ (λ_ e).hom = 𝟙 e) {τ τ' : e ⟶ e}
    (w : u ≫ c ◁ τ = u ≫ c ◁ τ') : τ = τ' := by
  rw [eq_unit_counit u s h τ, w, ← eq_unit_counit u s h τ']

/-- Two circles side by side lie over the two loops of two pairs of elbows. -/
abbrev twoCirclesSquare :
    BicatSquare (rightUnitor (unit : presentation.Free)).hom
      (rightUnitor (unit : presentation.Free)).hom (circle ≫ circle)
      (tensorHom coevHom coevHom ≫ tensorHom evHom evHom) :=
  BicatSquare.changeSides (Iso.refl _) (tensorComp coevHom coevHom evHom evHom).symm
    (tensorUnitSquare circle circle)

/-- The square of two circles is a pasting of coherence cells. -/
theorem isPastingIso_twoCirclesSquare : IsPastingIso twists twoCirclesSquare :=
  let e := Free.ofHom (P := twistPresentation) (a := .tensor ptWord ptWord) Elbow.ev
  let c := Free.ofHom (P := twistPresentation) (b := .tensor ptWord ptWord) Elbow.coev
  let i : BicatSquare (rightUnitor (unit : TwistFree)).hom (rightUnitor (unit : TwistFree)).hom
      ((c ≫ e) ≫ c ≫ e) (tensorHom c c ≫ tensorHom e e) :=
    BicatSquare.changeSides (Iso.refl _) (tensorComp c c e e).symm
      (tensorUnitSquare (c ≫ e) (c ≫ e))
  ⟨isPastingOf_includeCell (P := presentation) (p := twists) (a := unit)
      (b := tensorObj unit unit) i.hom,
    isPastingOf_includeCell (P := presentation) (p := twists) (a := unit)
      (b := tensorObj unit unit) i.inv⟩

/-- Two states with one value are exchanged into one another by the braiding. -/
theorem twoStates_braiding {M : Type*} [Category M] [MonoidalCategory M] [BraidedCategory M]
    {A : M} (u : MonoidalCategoryStruct.tensorUnit M ⟶ A) :
    (MonoidalCategoryStruct.whiskerRight u _ ≫ MonoidalCategoryStruct.whiskerLeft A u) ≫
        (BraidedCategory.braiding A A).hom =
      MonoidalCategoryStruct.whiskerRight u _ ≫ MonoidalCategoryStruct.whiskerLeft A u := by
  rw [← MonoidalCategory.tensorHom_def, BraidedCategory.braiding_naturality]
  simp [← MonoidalCategory.unitors_equal]

/-- The births of two circles are fixed by shuffles of two circles. -/
theorem births_shuffle {σ : endoPow circle 2 ≅ endoPow circle 2} (h : IsShuffle circle σ) :
    (genCell .cup ▷ 𝟙 (unit : presentation.Free) ≫ circle ◁ genCell .cup) ≫
        (λ_ circle).inv ▷ circle ≫ σ.hom =
      (genCell .cup ▷ 𝟙 (unit : presentation.Free) ≫ circle ◁ genCell .cup) ≫
        (λ_ circle).inv ▷ circle := by
  suffices H : ∀ {m : ℕ} {σ : endoPow circle m ≅ endoPow circle m}, IsShuffle circle σ →
      ∀ hm : m = 2, ∀ {x : 𝟙 (unit : presentation.Free) ≫ 𝟙 unit ⟶ endoPow circle m},
        HEq x ((genCell .cup ▷ 𝟙 (unit : presentation.Free) ≫ circle ◁ genCell .cup) ≫
          (λ_ circle).inv ▷ circle) → x ≫ σ.hom = x by
    exact (Category.assoc _ _ _).symm.trans (H h rfl .rfl)
  intro m σ hσ
  induction hσ with
  | refl n => intros; exact Category.comp_id _
  | braid n =>
    intro hm x hx
    obtain rfl : n = 0 := by omega
    cases hx
    have nat : (λ_ circle).inv ▷ circle ≫ (powBraiding circle 0).hom =
        (endUnitBraiding circle circle).hom ≫ (λ_ circle).inv ▷ circle := by
      change _ ≫ (α_ _ _ _).hom ≫ 𝟙 _ ◁ _ ≫ (α_ _ _ _).inv = _
      simp
    exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) nat).trans
      ((Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ _) (twoStates_braiding (A := circle) (genCell .cup)))))
  | symm h ih =>
    intro hm x hx
    conv_lhs => rw [← ih hm hx]
    simp
  | trans h h' ih ih' =>
    intro hm x hx
    rw [Iso.trans_hom, ← Category.assoc, ih hm hx, ih' hm hx]
  | succ h ih =>
    intro hm x hx
    rw [isShuffle_eq_refl h (by omega)]
    simp only [whiskerRightIso_hom, Iso.refl_hom, id_whiskerRight]
    exact Category.comp_id _

section Thin

/-- Two pastings out of a power of the circle that lift from the straight orientation to one
orientation differ by a shuffle. -/
theorem exists_isShuffle_of_signed {n : ℕ} {E : (unit : presentation.Free) ⟶ unit}
    (hE : normalise (P := presentation) E = E)
    {g' : Sentence SignedElbow .unit .unit} (hg : Orients E g') {θ : endoPow circle n ⟶ E}
    {θ' : endoPow circle n ≅ E} (hθ' : IsPastingIso twists θ')
    {P P' : signedComputad.Paragraph (powSentence signedCircle n) g'}
    (hP : HEq θ (forgetSigns.eval₂ P)) (hP' : HEq θ'.hom (forgetSigns.eval₂ P')) :
    ∃ σ : endoPow circle n ≅ endoPow circle n, IsShuffle circle σ ∧ θ = σ.hom ≫ θ'.hom := by
  obtain ⟨h', Q, hh, hQ⟩ := exists_signed_lift hE (normalise_endoPow n) hg hθ'.inv
  obtain ⟨τ, hτ, H⟩ := exists_twistProduct_of_orients exists_isShuffle_orientedReading hh
  have hs := (straighten_powSentence n).1
  have hA : endoPow circle n = forgetSigns.evalHom (powSentence signedCircle n) :=
    (evalHom_endoPow n).symm.trans (eq_of_heq hs.evalHom_heq)
  have hB : E = forgetSigns.evalHom g' :=
    ((eq_of_heq (ClassWords.eval_sentence (P := presentation) E)).trans hE).symm.trans
      (eq_of_heq hg.evalHom_heq)
  have hC : endoPow circle n = forgetSigns.evalHom h' :=
    (evalHom_endoPow n).symm.trans (eq_of_heq hh.evalHom_heq)
  obtain ⟨_, σ₁, h₁, e₁⟩ := H (θ ≫ θ'.inv) (.comp P Q)
    (comp₂_heq rfl rfl (heq_of_eq hA) (heq_of_eq hB) (heq_of_eq hC) hP hQ)
  obtain ⟨_, σ₂, h₂, e₂⟩ := H (θ'.hom ≫ θ'.inv) (.comp P' Q)
    (comp₂_heq rfl rfl (heq_of_eq hA) (heq_of_eq hB) (heq_of_eq hC) hP' hQ)
  refine ⟨σ₁ ≪≫ σ₂.symm, h₁.trans h₂.symm, ?_⟩
  rw [eqToHom_refl, Category.id_comp] at e₁ e₂
  rw [Iso.hom_inv_id] at e₂
  have hτ' : τ = σ₂.inv := by rw [← Category.comp_id σ₂.inv, e₂, Iso.inv_hom_id_assoc]
  rw [hτ'] at e₁
  rw [Iso.trans_hom, Iso.symm_hom, ← e₁]
  simp

/-- The evaluation has no pastings to itself but the identity. -/
theorem eq_id_of_isPastingOf_ev {θ : evHom ⟶ evHom} (h : IsPastingOf twists θ) : θ = 𝟙 evHom := by
  have hpm : Point.plus ≠ Point.minus := nofun
  obtain ⟨g', P, hg, hP⟩ := exists_signed_lift (f := evSentence) (g := evSentence) rfl rfl
    (Orients.ev hpm) h
  cases hg
  let unit₁ : signedComputad.Paragraph (powSentence signedCircle 1) signedCircle :=
    .coh (Coherence.idComp (G := signedComputad) signedCircle)
  have key := exists_isShuffle_of_signed (n := 1) (E := circle) rfl (g' := signedCircle)
    (.comp (.coev _) (.ev _)) (θ := (λ_ circle).hom ≫ coevHom ◁ θ) (θ' := λ_ circle)
    (isPastingIso_cohIso (.idComp circle))
    (P := .comp unit₁ (Paragraph.whiskerLeft (G := signedComputad) _ P)) (P' := unit₁)
    (comp₂_heq rfl rfl .rfl .rfl .rfl .rfl (whiskerLeft_heq rfl rfl rfl .rfl .rfl .rfl hP)) .rfl
  obtain ⟨σ, hσ, e⟩ := key
  rw [isShuffle_eq_refl hσ le_rfl, Iso.refl_hom, Category.id_comp] at e
  replace e : coevHom ◁ θ = 𝟙 circle := (cancel_epi (λ_ circle).hom).1 (e.trans
    (Category.comp_id _).symm)
  have ht : presentedCells.cupSaddleEv = 𝟙 evHom := presented_eq (.morse .cupSaddleEv)
  exact eq_of_whiskerLeft_eq (genCell .cup) (genCell .saddle : evHom ≫ coevHom ⟶ 𝟙 pair) ht
    (congrArg (genCell .cup ≫ ·) (e.trans (Bicategory.whiskerLeft_id coevHom evHom).symm))

/-- Two evaluations side by side have no pastings to themselves but the identity. -/
theorem eq_id_of_isPastingOf_evEv {Y : tensorHom evHom evHom ⟶ tensorHom evHom evHom}
    (h : IsPastingOf twists Y) : Y = 𝟙 _ := by
  let W := tensorHom coevHom coevHom
  let r := rightUnitor (unit : presentation.Free)
  let chart : endoPow circle 2 ≅ (r.hom ≫ W ≫ tensorHom evHom evHom) ≫ r.inv :=
    whiskerRightIso (λ_ circle) circle ≪≫ (ρ_ _).symm ≪≫
      whiskerLeftIso (circle ≫ circle) r.unit ≪≫ (α_ _ _ _).symm ≪≫
        whiskerRightIso twoCirclesSquare r.inv
  have hchart : IsPastingIso twists chart :=
    ((isPastingIso_cohIso (.idComp circle)).whiskerRight circle).trans
      ((isPastingIso_cohIso (.compId _)).symm.trans
        (((isPastingIso_cohIso (.rightUnitorUnit .unit)).whiskerLeft _).trans
          ((isPastingIso_cohIso (.compAssoc _ _ _)).trans
            (isPastingIso_twoCirclesSquare.whiskerRight _))))
  obtain ⟨g', P, hg, hP⟩ := exists_signed_lift
    (f := .comp (.comp (.id .unit) (.comp coevSentence evSentence))
      (.comp coevSentence evSentence))
    (g := .comp (.comp (.rightUnitor .unit)
      (.comp (.tensor coevSentence coevSentence) (.tensor evSentence evSentence)))
      (.rightUnitorInv .unit)) rfl rfl (straighten_powSentence 2).1 hchart.hom
  obtain ⟨_, r', i', hr, hi, rfl⟩ := hg.form
  obtain ⟨_, r'', m', hr', hm, rfl⟩ := hr.form
  obtain ⟨_, W', V', hW, hV, rfl⟩ := hm.form
  obtain ⟨V'', Q, hV'', hQ⟩ := exists_signed_lift (f := .tensor evSentence evSentence)
    (g := .tensor evSentence evSentence) rfl rfl hV h
  have same : V'' = V' := by
    obtain ⟨_, _, _, _, _, _, he₁, he₂, e⟩ := hV.form
    cases e
    cases he₁
    cases he₂
    obtain ⟨_, _, _, _, _, _, he₁', he₂', e'⟩ := hV''.form
    cases he₁'
    cases he₂'
    cases e'
    rfl
  subst same
  obtain ⟨σ, hσ, e⟩ := exists_isShuffle_of_signed (n := 2)
    (E := (r.hom ≫ W ≫ tensorHom evHom evHom) ≫ r.inv) rfl hg
    (θ := chart.hom ≫ (r.hom ◁ W ◁ Y) ▷ r.inv) (θ' := chart) hchart
    (P := .comp P (Paragraph.whiskerRight (G := signedComputad)
      (Paragraph.whiskerLeft (G := signedComputad) r''
        (Paragraph.whiskerLeft (G := signedComputad) W' Q)) i')) (P' := P)
    (comp₂_heq rfl rfl (straighten_powSentence 2).1.evalHom_heq hg.evalHom_heq hg.evalHom_heq hP
      (whiskerRight_heq rfl hi.source_eq rfl hr.evalHom_heq hr.evalHom_heq hi.evalHom_heq
        (whiskerLeft_heq rfl hr'.target_eq hV.target_eq hr'.evalHom_heq hm.evalHom_heq
          hm.evalHom_heq
          (whiskerLeft_heq hW.source_eq hW.target_eq hV.target_eq hW.evalHom_heq hV.evalHom_heq
            hV.evalHom_heq hQ)))) hP
  let Z := (λ_ circle).inv ▷ circle ≫ σ.hom ≫ (λ_ circle).hom ▷ circle
  have hZ : BicatSquare.IsNatural twoCirclesSquare twoCirclesSquare Z (W ◁ Y) := by
    have := HomFunctor.isEquivalence_postcomp (unit : presentation.Free)
      (WeakInverse.ofEquivalence r).symm
    refine (postcomp (unit : presentation.Free) r.inv).map_injective ?_
    change (Z ▷ r.hom ≫ twoCirclesSquare.hom) ▷ r.inv =
      (twoCirclesSquare.hom ≫ r.hom ◁ W ◁ Y) ▷ r.inv
    rw [← cancel_epi ((λ_ circle).hom ▷ circle ≫ (ρ_ (circle ≫ circle)).inv ≫
      (circle ≫ circle) ◁ r.unit.hom ≫ (α_ _ _ _).inv)]
    let tail : circle ≫ circle ⟶ (r.hom ≫ W ≫ tensorHom evHom evHom) ≫ r.inv :=
      (ρ_ (circle ≫ circle)).inv ≫ (circle ≫ circle) ◁ r.unit.hom ≫ (α_ _ _ _).inv ≫
        twoCirclesSquare.hom ▷ r.inv
    let s : ((𝟙 (unit : presentation.Free) ≫ circle) ≫ circle) ⟶
        ((𝟙 (unit : presentation.Free) ≫ circle) ≫ circle) := σ.hom
    have e' : ((λ_ circle).hom ▷ circle ≫ tail) ≫ (r.hom ◁ W ◁ Y) ▷ r.inv =
        s ≫ (λ_ circle).hom ▷ circle ≫ tail := e
    simp only [tail, Category.assoc] at e'
    simp only [comp_whiskerRight, Category.assoc]
    rw [e']
    have slide : ∀ z : circle ≫ circle ⟶ circle ≫ circle,
        (ρ_ (circle ≫ circle)).inv ≫ (circle ≫ circle) ◁ r.unit.hom ≫ (α_ _ _ _).inv ≫
          z ▷ r.hom ▷ r.inv =
        z ≫ (ρ_ (circle ≫ circle)).inv ≫ (circle ≫ circle) ◁ r.unit.hom ≫ (α_ _ _ _).inv :=
      fun z => by
        rw [← associator_inv_naturality_left, whisker_exchange_assoc,
          ← rightUnitor_inv_naturality_assoc]
    rw [reassoc_of% (slide Z)]
    simp only [Z]
    change _ ≫ ((λ_ circle).inv ▷ circle ≫ s ≫ (λ_ circle).hom ▷ circle) ≫ _ = _
    simp only [Category.assoc, hom_inv_whiskerRight_assoc]
  let X := genCell .cup ▷ 𝟙 (unit : presentation.Free) ≫ circle ◁ genCell .cup
  have hX : X ≫ Z = X := by
    refine (congrArg (X ≫ ·) (Category.assoc _ _ _).symm).trans ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ (λ_ circle).hom ▷ circle) (births_shuffle hσ)).trans ?_))
    exact (Category.assoc _ _ _).trans ((congrArg (X ≫ ·) ((comp_whiskerRight _ _ _).symm.trans
      ((congrArg (· ▷ circle) (λ_ circle).inv_hom_id).trans (id_whiskerRight _ _)))).trans
        (Category.comp_id _))
  let K : tensorHom (𝟙 unit) (𝟙 unit) ⟶ W ≫ tensorHom evHom evHom :=
    tensorHom₂ (genCell .cup) (genCell .cup) ≫ (tensorComp coevHom coevHom evHom evHom).inv
  have hK : BicatSquare.IsNatural (tensorUnitSquare (𝟙 unit) (𝟙 unit)) twoCirclesSquare X K := by
    have := (isNatural_tensorUnitSquare (genCell .cup : 𝟙 unit ⟶ circle)
      (genCell .cup : 𝟙 unit ⟶ circle)).trans (BicatSquare.isNatural_changeSides
        (tensorUnitSquare circle circle) (Iso.refl _) (tensorComp coevHom coevHom evHom evHom).symm)
    rw [Iso.refl_hom, Category.comp_id] at this
    exact this
  have hKY : K ≫ W ◁ Y = K := by
    have h₁ := hK.trans hZ
    refine whiskerLeft_injective_of_iso r.counit ((cancel_epi _).1
      (h₁.symm.trans ((congrArg (· ▷ r.hom ≫ _) hX).trans hK)))
  let adj := BicatAdjunction.tensor presentedCoevAdjunction presentedCoevAdjunction
  have hU : adj.unit = (tensorId (unit : presentation.Free) unit).inv ≫ K := rfl
  refine eq_of_whiskerLeft_eq adj.unit adj.counit ?_ ?_
  · calc _ = (ρ_ _).inv ≫ rightZigzag adj.unit adj.counit ≫ (λ_ _).hom := by
          dsimp [rightZigzag]; bicategory
      _ = _ := by rw [adj.right_triangle]; simp
  · rw [hU, Category.assoc, Category.assoc, hKY, Bicategory.whiskerLeft_id, Category.comp_id]

end Thin

end Canon.Bord2.Unoriented
