import Canon.Other.Proofs.Lemmas.TQFT.Extended.Generator.MorseProfiles
import Canon.Other.Proofs.Lemmas.TQFT.Extended.Generator.SweepStructure
import Canon.Other.Proofs.TQFT.Extended.ElbowCells

/-!
# The Morse cells and their relations

The birth and death of a circle and the saddles are the cells of bands, and each cancellation of a
circle with a saddle on an elbow is a sweep onto arcs, hence the identity.

## Main definitions

* `Bord2.circleBirth`, `Bord2.circleDeath`, `Bord2.saddlePair`.

## Main results

* `Bord2.cupSaddle_eq_id`, `Bord2.cupSaddleEv_eq_id`, `Bord2.saddleCap_eq_id`,
  `Bord2.saddleCapEv_eq_id`.
-/

open Set CategoryTheory Bicategory
open scoped ContDiff

noncomputable section

namespace Canon.Bord2

open SymmetricMonoidalBicategoryData
open Real (smoothTransition)

universe u

/-- The two births in succession on a coevaluation. -/
def coevCancel : SurfaceProfile cupProfile cupProfile :=
  .ofSheet coevMotion.births
    (isRegularFunction_of_eventuallyEq coevMotion.contDiff_births fun x _ ↦ by
      rcases le_or_gt x.1 (3 / 2) with h | h
      · refine ⟨_, isRegularFunction_birthCoevFn, ?_⟩
        filter_upwards [continuous_fst.continuousAt.eventually
          (eventually_lt_nhds (show x.1 < 2 by linarith))] with z hz
        simp [ElbowMotion.births, coevMotion, birthCoevFn,
          smoothTransition.zero_of_nonpos (show z.1 - 2 ≤ 0 by linarith)]
      · refine ⟨_, isRegularFunction_affine isRegularFunction_coevMergeFn one_ne_zero (-2) 0, ?_⟩
        filter_upwards [continuous_fst.continuousAt.eventually
          (eventually_gt_nhds (show 1 < x.1 by linarith))] with z hz
        simp only [ElbowMotion.births, coevMotion, coevMergeFn, one_mul, add_zero,
          birthDelay_of_ge (show -1 ≤ z.1 by linarith), smoothTransition.one_of_one_le hz.le,
          show (1 : ℝ) - (z.1 + -2) = 1 - (z.1 - 2) by ring, smoothTransition_one_sub,
          birthShape, splitShape, cupCapFn, capCupFn, show z.2 - 1 - 1 = z.2 - 2 by ring]
        ring)
    (B := 5) (fun x ↦ by
      have h₁ := birthShape_mem x.2
      have h₂ := splitShape_mem (x.2 - 1)
      simp only [ElbowMotion.births, coevMotion]
      nlinarith [(elbowFn_mem_Icc (x.2 - birthDelay x.1)).1, smoothTransition.le_one x.1,
        smoothTransition.le_one (x.1 - 2), smoothTransition.nonneg x.1,
        smoothTransition.nonneg (x.1 - 2), h₁.1, h₁.2, h₂.1, h₂.2])
    ⟨-2, fun s t y hs ↦ by
      simp [sheet, ElbowMotion.births, coevMotion, cupProfile, CurveProfile.ofBand, band,
        birthDelay_of_le hs.le, smoothTransition.zero_of_nonpos (show s ≤ 0 by linarith),
        smoothTransition.zero_of_nonpos (show s - 2 ≤ 0 by linarith)]⟩
    ⟨3, fun s t y hs ↦ by
      simp only [sheet, ElbowMotion.births, coevMotion, cupProfile, CurveProfile.ofBand, band,
        birthDelay_of_ge (show -1 ≤ s by linarith),
        smoothTransition.one_of_one_le (show 1 ≤ s by linarith),
        smoothTransition.one_of_one_le (show 1 ≤ s - 2 by linarith), birthShape, splitShape,
        cupCapFn, capCupFn, show t - 1 - 1 = t - 2 by ring]
      ring⟩
    ⟨1 / 4, by norm_num, fun s t y ht ↦ by
      simp [sheet, ElbowMotion.births, coevMotion, emptyFn, birthShape_eq_zero (Or.inl ht.le),
        splitShape_eq_zero (Or.inl (show t - 1 ≤ 1 / 4 by linarith)),
        elbowFn_of_le (show t - birthDelay s ≤ 1 / 4 by linarith [(birthDelay_mem s).1])]⟩
    ⟨11 / 4, fun s t y ht ↦ by
      simp [sheet, ElbowMotion.births, coevMotion, pairFn,
        birthShape_eq_zero (Or.inr (show 7 / 4 ≤ t by linarith)),
        splitShape_eq_zero (Or.inr (show 7 / 4 ≤ t - 1 by linarith)),
        elbowFn_of_ge (show 3 / 4 ≤ t - birthDelay s by linarith [(birthDelay_mem s).2])]⟩

/-- The two births in succession on an evaluation. -/
def evCancel : SurfaceProfile capProfile capProfile :=
  .ofSheet evMotion.births
    (isRegularFunction_of_eventuallyEq evMotion.contDiff_births fun x _ ↦ by
      rcases le_or_gt x.1 (3 / 2) with h | h
      · refine ⟨_, isRegularFunction_evBirthFn, ?_⟩
        filter_upwards [continuous_fst.continuousAt.eventually
          (eventually_lt_nhds (show x.1 < 2 by linarith))] with z hz
        simp only [ElbowMotion.births, evMotion, evBirthFn,
          smoothTransition.zero_of_nonpos (show z.1 - 2 ≤ 0 by linarith),
          mergeDelay_of_le (show z.1 - 2 ≤ 2 by linarith), birthShape, splitShape, cupCapFn,
          capCupFn, show z.2 - 1 - 1 = z.2 - 2 by ring]
        ring
      · refine ⟨_, isRegularFunction_affine isRegularFunction_mergeEvFn one_ne_zero (-2) 0, ?_⟩
        filter_upwards [continuous_fst.continuousAt.eventually
          (eventually_gt_nhds (show 1 < x.1 by linarith))] with z hz
        simp only [ElbowMotion.births, evMotion, mergeEvFn, one_mul, add_zero,
          smoothTransition.one_of_one_le hz.le, show z.1 + -2 = z.1 - 2 by ring,
          smoothTransition_one_sub]
        ring)
    (B := 5) (fun x ↦ by
      have h₁ := birthShape_mem (x.2 - 1)
      have h₂ := splitShape_mem x.2
      simp only [ElbowMotion.births, evMotion]
      nlinarith [(elbowFn_mem_Icc (x.2 - mergeDelay (x.1 - 2))).2, smoothTransition.le_one x.1,
        smoothTransition.le_one (x.1 - 2), smoothTransition.nonneg x.1,
        smoothTransition.nonneg (x.1 - 2), h₁.1, h₁.2, h₂.1, h₂.2])
    ⟨0, fun s t y hs ↦ by
      simp only [sheet, ElbowMotion.births, evMotion, capProfile, CurveProfile.ofBand, band,
        mergeDelay_of_le (show s - 2 ≤ 2 by linarith), smoothTransition.zero_of_nonpos hs.le,
        smoothTransition.zero_of_nonpos (show s - 2 ≤ 0 by linarith), birthShape, splitShape,
        cupCapFn, capCupFn, show t - 1 - 1 = t - 2 by ring]
      ring⟩
    ⟨5, fun s t y hs ↦ by
      simp [sheet, ElbowMotion.births, evMotion, capProfile, CurveProfile.ofBand, band,
        mergeDelay_of_ge (show 3 ≤ s - 2 by linarith),
        smoothTransition.one_of_one_le (show 1 ≤ s by linarith),
        smoothTransition.one_of_one_le (show 1 ≤ s - 2 by linarith)]⟩
    ⟨1 / 4, by norm_num, fun s t y ht ↦ by
      simp [sheet, ElbowMotion.births, evMotion, pairFn, splitShape_eq_zero (Or.inl ht.le),
        birthShape_eq_zero (Or.inl (show t - 1 ≤ 1 / 4 by linarith)),
        elbowFn_of_le (show t - mergeDelay (s - 2) ≤ 1 / 4 by
          linarith [(mergeDelay_mem (s - 2)).1])]⟩
    ⟨11 / 4, fun s t y ht ↦ by
      simp [sheet, ElbowMotion.births, evMotion, emptyFn,
        splitShape_eq_zero (Or.inr (show 7 / 4 ≤ t by linarith)),
        birthShape_eq_zero (Or.inr (show 7 / 4 ≤ t - 1 by linarith)),
        elbowFn_of_ge (show 3 / 4 ≤ t - mergeDelay (s - 2) by
          linarith [(mergeDelay_mem (s - 2)).2])]⟩

/-- A surface profile has the signs of two others, one on top of the other two units higher. -/
structure IsStack {p q : ℝ → ℝ} {γ γ' γ'' : CurveProfile p q} (S : SurfaceProfile γ γ')
    (T : SurfaceProfile γ' γ'') (R : SurfaceProfile γ γ'') : Prop where
  first_above : ∀ s t y, 1 < s → SignType.sign (S.fn (s, t, y)) = SignType.sign (γ'.fn (t, y))
  second_below : ∀ s t y, s < 2 →
    SignType.sign (T.fn (s - 2, t, y)) = SignType.sign (γ'.fn (t, y))
  below : ∀ s t y, s < 2 → SignType.sign (R.fn (s, t, y)) = SignType.sign (S.fn (s, t, y))
  above : ∀ s t y, 1 < s → SignType.sign (R.fn (s, t, y)) = SignType.sign (T.fn (s - 2, t, y))

theorem IsStack.reverse {p q : ℝ → ℝ} {γ γ' γ'' : CurveProfile p q} {S : SurfaceProfile γ γ'}
    {T : SurfaceProfile γ' γ''} {R : SurfaceProfile γ γ''} (h : IsStack S T R) :
    IsStack (T.reverse 1) (S.reverse 1) (R.reverse 3) where
  first_above s t y hs := by
    have := h.second_below (3 - s) t y (by linarith)
    rwa [show 3 - s - 2 = 1 - s by ring] at this
  second_below s t y hs := by
    have := h.first_above (3 - s) t y (by linarith)
    rwa [show 3 - s = 1 - (s - 2) by ring] at this
  below s t y hs := by
    have := h.above (3 - s) t y (by linarith)
    rwa [show 3 - s - 2 = 1 - s by ring] at this
  above s t y hs := by
    have := h.below (3 - s) t y (by linarith)
    simp only [SurfaceProfile.reverse]
    rwa [show (1 : ℝ) - (s - 2) = 3 - s by ring]

theorem isStack_coevCancel : IsStack birthCoev coevMerge coevCancel where
  first_above s t y h := by
    simp only [birthCoev, SurfaceProfile.ofSheet, sheet, birthCoevFn, tripleCupProfile,
      CurveProfile.ofBand, band, birthDelay_of_ge (show -1 ≤ s by linarith),
      smoothTransition.one_of_one_le h.le, birthShape, cupCapFn, tripleFn]
    ring_nf
  second_below s t y h := by
    simp only [coevMerge, SurfaceProfile.ofSheet, sheet, coevMergeFn, tripleCupProfile,
      CurveProfile.ofBand, band,
      smoothTransition.one_of_one_le (show 1 ≤ 1 - (s - 2) by linarith), splitShape, capCupFn,
      tripleFn, show t - 1 - 1 = t - 2 by ring]
    ring_nf
  below s t y h := by
    simp [coevCancel, birthCoev, SurfaceProfile.ofSheet, sheet, ElbowMotion.births, coevMotion,
      birthCoevFn, smoothTransition.zero_of_nonpos (show s - 2 ≤ 0 by linarith)]
  above s t y h := by
    simp only [coevCancel, coevMerge, SurfaceProfile.ofSheet, sheet, ElbowMotion.births,
      coevMotion, coevMergeFn, birthDelay_of_ge (show -1 ≤ s by linarith),
      smoothTransition.one_of_one_le h.le, smoothTransition_one_sub, birthShape, splitShape,
      cupCapFn, capCupFn, show t - 1 - 1 = t - 2 by ring]
    ring_nf

theorem isStack_evCancel : IsStack evBirth mergeEv evCancel where
  first_above s t y h := by
    simp only [evBirth, SurfaceProfile.ofSheet, sheet, evBirthFn, tripleCapProfile,
      CurveProfile.ofBand, band, smoothTransition.one_of_one_le h.le, birthShape, cupCapFn,
      tripleFn, show t - 1 - 1 = t - 2 by ring]
    ring_nf
  second_below s t y h := by
    simp only [mergeEv, SurfaceProfile.ofSheet, sheet, mergeEvFn, tripleCapProfile,
      CurveProfile.ofBand, band,
      smoothTransition.one_of_one_le (show 1 ≤ 1 - (s - 2) by linarith),
      mergeDelay_of_le (show s - 2 ≤ 2 by linarith), splitShape, capCupFn, tripleFn]
    ring_nf
  below s t y h := by
    simp only [evCancel, evBirth, SurfaceProfile.ofSheet, sheet, ElbowMotion.births, evMotion,
      evBirthFn, smoothTransition.zero_of_nonpos (show s - 2 ≤ 0 by linarith),
      mergeDelay_of_le (show s - 2 ≤ 2 by linarith), birthShape, splitShape, cupCapFn, capCupFn,
      show t - 1 - 1 = t - 2 by ring]
    ring_nf
  above s t y h := by
    simp only [evCancel, mergeEv, SurfaceProfile.ofSheet, sheet, ElbowMotion.births, evMotion,
      mergeEvFn, smoothTransition.one_of_one_le h.le, smoothTransition_one_sub]
    ring_nf

theorem IsStack.mk_comp_mk {ε : Type u} [InvolutiveNeg ε] {X Y : BordismPoints ε} {a : ε}
    {p q : ℝ → ℝ} {γ γ' γ'' : CurveProfile p q} {S : SurfaceProfile γ γ'}
    {T : SurfaceProfile γ' γ''} {R : SurfaceProfile γ γ''} (h : IsStack S T R)
    (hX : IsLineEnd X p a) (hY : IsLineEnd Y q a) :
    ((TwoCell.mk (S.bordism hX hY) : (γ.bordism hX hY : X ⟶ Y) ⟶ γ'.bordism hX hY) ≫
      (TwoCell.mk (T.bordism hX hY) : (γ'.bordism hX hY : X ⟶ Y) ⟶ γ''.bordism hX hY)) =
      (show (γ.bordism hX hY : X ⟶ Y) ⟶ γ''.bordism hX hY from TwoCell.mk (R.bordism hX hY)) :=
  SurfaceProfile.mk_comp_mk S T R hX hY one_lt_two h.first_above h.second_below h.below h.above

variable {ε : Type u} [InvolutiveNeg ε] (a : ε)

theorem emptyId_bordism : emptyIdProfile.bordism (isLineEnd_empty (-a)) (isLineEnd_empty (-a)) =
    MooreBordism.id (BordismPoints.empty (ε := ε)) :=
  CurveProfile.bordism_id (isLineEnd_empty (-a)) exists_bound_emptyFn

theorem pairId_bordism : pairIdProfile.bordism (isLineEnd_pair a) (isLineEnd_pair a) =
    MooreBordism.id ((BordismPoints.point a).disjUnion (BordismPoints.point (-a))) :=
  CurveProfile.bordism_id (isLineEnd_pair a) exists_bound_pairFn

/-- The two points of opposite signs. -/
abbrev pairPoints : BordismPoints ε :=
  tensorObj (BordismPoints.point a) (BordismPoints.point (-a))

/-- The evaluation as a 1-morphism. -/
abbrev evHom : pairPoints a ⟶ SymmetricMonoidalBicategoryData.unit := evaluation a

/-- The coevaluation as a 1-morphism. -/
abbrev coevHom : SymmetricMonoidalBicategoryData.unit ⟶ pairPoints a := coevaluation a

/-- The birth of a circle. -/
def circleBirth : 𝟙 (SymmetricMonoidalBicategoryData.unit (B := BordismPoints ε)) ⟶
    coevHom a ≫ evHom a :=
  eqToHom (C := BordismPoints.empty (ε := ε) ⟶ BordismPoints.empty) (emptyId_bordism a).symm ≫
    TwoCell.mk (birthProfile.bordism _ _) ≫
      eqToHom (C := BordismPoints.empty (ε := ε) ⟶ BordismPoints.empty)
        (coevaluation_comp_evaluation a).symm

/-- The death of a circle. -/
def circleDeath : coevHom a ≫ evHom a ⟶
    𝟙 (SymmetricMonoidalBicategoryData.unit (B := BordismPoints ε)) :=
  eqToHom (C := BordismPoints.empty (ε := ε) ⟶ BordismPoints.empty)
      (coevaluation_comp_evaluation a) ≫
    TwoCell.mk ((birthProfile.reverse 1).bordism _ _) ≫
      eqToHom (C := BordismPoints.empty (ε := ε) ⟶ BordismPoints.empty) (emptyId_bordism a)

/-- The saddles on the elbows. -/
def saddlePair : CellPair (evHom a ≫ coevHom a) (𝟙 (pairPoints a)) :=
  (eqToHom (C := pairPoints a ⟶ pairPoints a) (evaluation_comp_coevaluation a) ≫
      TwoCell.mk ((splitProfile.reverse 1).bordism _ _) ≫
        eqToHom (C := pairPoints a ⟶ pairPoints a) (pairId_bordism a),
    eqToHom (C := pairPoints a ⟶ pairPoints a) (pairId_bordism a).symm ≫
      TwoCell.mk (splitProfile.bordism _ _) ≫
        eqToHom (C := pairPoints a ⟶ pairPoints a) (evaluation_comp_coevaluation a).symm)

theorem cupCap_comp_cup :
    (cupCapProfile.bordism (isLineEnd_empty (-a)) (isLineEnd_empty (-a))).comp
        (cupProfile.bordism (isLineEnd_empty (-a)) (isLineEnd_pair a)) =
      tripleCupProfile.bordism (isLineEnd_empty (-a)) (isLineEnd_pair a) :=
  cupCapProfile.bordism_comp cupProfile tripleCupProfile (isLineEnd_empty (-a))
    (isLineEnd_empty (-a)) (isLineEnd_pair a) (by norm_num [cupCapProfile, cupProfile,
      tripleCupProfile, CurveProfile.ofBand]) ⟨1 / 4, by norm_num, fun t y h ↦ by
      simp only [cupCapProfile, tripleCupProfile, CurveProfile.ofBand, band] at h ⊢
      rw [cupCapFn_eq, tripleFn_of_le (by linarith)], fun t y h ↦ by
      simp only [cupCapProfile, cupProfile, tripleCupProfile, CurveProfile.ofBand, band] at h ⊢
      rw [tripleFn_of_ge (by linarith)]⟩

theorem cup_comp_capCup :
    (cupProfile.bordism (isLineEnd_empty (-a)) (isLineEnd_pair a)).comp
        (capCupProfile.bordism (isLineEnd_pair a) (isLineEnd_pair a)) =
      tripleCupProfile.bordism (isLineEnd_empty (-a)) (isLineEnd_pair a) :=
  cupProfile.bordism_comp capCupProfile tripleCupProfile (isLineEnd_empty (-a))
    (isLineEnd_pair a) (isLineEnd_pair a) (by norm_num [capCupProfile, cupProfile,
      tripleCupProfile, CurveProfile.ofBand]) ⟨1 / 4, by norm_num, fun t y h ↦ by
      simp only [cupProfile, tripleCupProfile, CurveProfile.ofBand, band] at h ⊢
      rw [tripleFn_of_le (by linarith), capCupFn_of_le (by linarith)], fun t y h ↦ by
      simp only [capCupProfile, cupProfile, tripleCupProfile, CurveProfile.ofBand, band] at h ⊢
      rw [tripleFn, capCupFn, elbowFn_of_ge (show 3 / 4 ≤ t by linarith),
        show t - 1 - 1 = t - 2 by ring]
      ring_nf⟩

theorem cap_comp_cupCap :
    (capProfile.bordism (isLineEnd_pair a) (isLineEnd_empty (-a))).comp
        (cupCapProfile.bordism (isLineEnd_empty (-a)) (isLineEnd_empty (-a))) =
      tripleCapProfile.bordism (isLineEnd_pair a) (isLineEnd_empty (-a)) :=
  capProfile.bordism_comp cupCapProfile tripleCapProfile (isLineEnd_pair a)
    (isLineEnd_empty (-a)) (isLineEnd_empty (-a)) (by norm_num [cupCapProfile, capProfile,
      tripleCapProfile, CurveProfile.ofBand]) ⟨1 / 4, by norm_num, fun t y h ↦ by
      simp only [capProfile, tripleCapProfile, CurveProfile.ofBand, band] at h ⊢
      rw [tripleFn_of_le (by linarith), capCupFn_of_le (by linarith)], fun t y h ↦ by
      simp only [cupCapProfile, capProfile, tripleCapProfile, CurveProfile.ofBand, band] at h ⊢
      rw [tripleFn, cupCapFn, elbowFn_of_ge (show 3 / 4 ≤ t by linarith),
        show t - 1 - 1 = t - 2 by ring]
      ring_nf⟩

theorem capCup_comp_cap :
    (capCupProfile.bordism (isLineEnd_pair a) (isLineEnd_pair a)).comp
        (capProfile.bordism (isLineEnd_pair a) (isLineEnd_empty (-a))) =
      tripleCapProfile.bordism (isLineEnd_pair a) (isLineEnd_empty (-a)) :=
  capCupProfile.bordism_comp capProfile tripleCapProfile (isLineEnd_pair a)
    (isLineEnd_pair a) (isLineEnd_empty (-a)) (by norm_num [capCupProfile, capProfile,
      tripleCapProfile, CurveProfile.ofBand]) ⟨1 / 4, by norm_num, fun t y h ↦ by
      simp only [capCupProfile, tripleCapProfile, CurveProfile.ofBand, band] at h ⊢
      rw [tripleFn_of_le (by linarith)], fun t y h ↦ by
      simp only [capCupProfile, capProfile, tripleCapProfile, CurveProfile.ofBand, band] at h ⊢
      rw [tripleFn_of_ge (by linarith)]⟩

theorem emptyId_comp_cup :
    (emptyIdProfile.bordism (isLineEnd_empty (-a)) (isLineEnd_empty (-a))).comp
        (cupProfile.bordism (isLineEnd_empty (-a)) (isLineEnd_pair a)) =
      cupProfile.bordism (isLineEnd_empty (-a)) (isLineEnd_pair a) := by
  rw [emptyId_bordism, MooreBordism.id_comp]

theorem cup_comp_pairId :
    (cupProfile.bordism (isLineEnd_empty (-a)) (isLineEnd_pair a)).comp
        (pairIdProfile.bordism (isLineEnd_pair a) (isLineEnd_pair a)) =
      cupProfile.bordism (isLineEnd_empty (-a)) (isLineEnd_pair a) := by
  rw [pairId_bordism, MooreBordism.comp_id]

theorem cap_comp_emptyId :
    (capProfile.bordism (isLineEnd_pair a) (isLineEnd_empty (-a))).comp
        (emptyIdProfile.bordism (isLineEnd_empty (-a)) (isLineEnd_empty (-a))) =
      capProfile.bordism (isLineEnd_pair a) (isLineEnd_empty (-a)) := by
  rw [emptyId_bordism, MooreBordism.comp_id]

theorem pairId_comp_cap :
    (pairIdProfile.bordism (isLineEnd_pair a) (isLineEnd_pair a)).comp
        (capProfile.bordism (isLineEnd_pair a) (isLineEnd_empty (-a))) =
      capProfile.bordism (isLineEnd_pair a) (isLineEnd_empty (-a)) := by
  rw [pairId_bordism, MooreBordism.id_comp]

section Cast

variable {X Y Z : BordismPoints ε} {K L K' L' K'' L'' : X ⟶ Y}

/-- A 2-morphism is another one up to equalities of its ends. -/
def IsCast (η : K ⟶ L) (F : K' ⟶ L') : Prop :=
  ∃ (p : K = K') (q : L' = L), η = eqToHom p ≫ F ≫ eqToHom q

theorem IsCast.trans {η : K ⟶ L} {F : K' ⟶ L'} {G : K'' ⟶ L''} (h : IsCast η F) (h' : IsCast F G) :
    IsCast η G := by
  obtain ⟨rfl, rfl, rfl⟩ := h
  obtain ⟨rfl, rfl, rfl⟩ := h'
  exact ⟨rfl, rfl, by simp⟩

theorem IsCast.whiskerRight {η : K ⟶ L} {F : K' ⟶ L'} (h : IsCast η F) (g : Y ⟶ Z) :
    IsCast (η ▷ g) (F ▷ g) := by
  obtain ⟨rfl, rfl, rfl⟩ := h
  exact ⟨rfl, rfl, by simp⟩

theorem IsCast.whiskerLeft {η : K ⟶ L} {F : K' ⟶ L'} (h : IsCast η F) (f : Z ⟶ X) :
    IsCast (f ◁ η) (f ◁ F) := by
  obtain ⟨rfl, rfl, rfl⟩ := h
  exact ⟨rfl, rfl, by simp⟩

/-- A pasting of two cast cells through structure cells is the identity of arcs if their composite
is a sweep. -/
theorem eq_id_of_isCast {c A₁ B₁ : X ⟶ Y} {A₀ A₃ B₃ B₂ : X ⟶ Y} (hc : MooreBordism.IsArcs c)
    {η : A₀ ⟶ A₁} {θ : B₁ ⟶ B₂} {F : A₃ ⟶ B₃} {G : B₃ ⟶ A₃} {H : A₃ ⟶ A₃}
    (hη : IsCast η F) (hθ : IsCast θ G) (hv : F ≫ G = H) (hH : TwoCell.IsSweep H) (p₀ : c = A₀)
    (p₁ : A₁ = B₁) (p₂ : B₂ = c) : eqToHom p₀ ≫ η ≫ eqToHom p₁ ≫ θ ≫ eqToHom p₂ = 𝟙 c := by
  obtain ⟨rfl, rfl, rfl⟩ := hη
  obtain ⟨q, rfl, rfl⟩ := hθ
  subst p₀
  have e : eqToHom rfl ≫ (eqToHom rfl ≫ F ≫ eqToHom rfl) ≫ eqToHom p₁ ≫
      (eqToHom q ≫ G ≫ eqToHom rfl) ≫ eqToHom p₂ = H := by
    rw [← hv]
    simp
  exact e.trans (TwoCell.eq_of_isSweep (h := hH) hc _ _)

end Cast

theorem isCast_birth_whiskerRight :
    IsCast (X := BordismPoints.empty) (Y := pairPoints a) (circleBirth a ▷ coevHom a)
      (K' := cupProfile.bordism (isLineEnd_empty (-a)) (isLineEnd_pair a))
      (L' := tripleCupProfile.bordism (isLineEnd_empty (-a)) (isLineEnd_pair a))
      (TwoCell.mk (birthCoev.bordism _ _)) :=
  (IsCast.whiskerRight (X := BordismPoints.empty) (Y := BordismPoints.empty)
    ⟨_, _, rfl⟩ (coevHom a)).trans
    ⟨_, _, birthProfile.mk_whiskerRight cupProfile birthCoev (isLineEnd_empty (-a))
    (isLineEnd_empty (-a)) (isLineEnd_pair a) (ℓ := birthDelay)
    ⟨contDiff_birthDelay, fun s ↦ (birthDelay_mem s).1, 2, fun s hs ↦ birthDelay_of_le hs,
      fun s hs ↦ birthDelay_of_ge (by linarith)⟩ (η := 1 / 4) (by norm_num)
    (fun s t y h ↦ by
      simp only [birthProfile, SurfaceProfile.ofSheet, sheet, emptyFn, birthShape_before h]
      norm_num)
    (fun t y h ↦ by simp [cupProfile, CurveProfile.ofBand, band, emptyFn, elbowFn_of_le h.le])
    (fun s t y h ↦ by
      simp [birthCoev, birthProfile, SurfaceProfile.ofSheet, sheet, birthCoevFn,
        elbowFn_of_le (show t - birthDelay s ≤ 1 / 4 by linarith)])
    (fun s t y h ↦ by
      simp [birthCoev, cupProfile, CurveProfile.ofBand, SurfaceProfile.ofSheet, sheet, band,
        birthCoevFn, birthShape_before h])
    (emptyId_comp_cup a) (cupCap_comp_cup a)⟩

theorem isCast_whiskerLeft_saddle :
    IsCast (X := BordismPoints.empty) (Y := pairPoints a) (coevHom a ◁ (saddlePair a).hom)
      (K' := tripleCupProfile.bordism (isLineEnd_empty (-a)) (isLineEnd_pair a))
      (L' := cupProfile.bordism (isLineEnd_empty (-a)) (isLineEnd_pair a))
      (TwoCell.mk (coevMerge.bordism _ _)) :=
  (IsCast.whiskerLeft (X := pairPoints a) (Y := pairPoints a) (Z := BordismPoints.empty)
    ⟨_, _, rfl⟩ (coevHom a)).trans
    ⟨_, _, SurfaceProfile.mk_whiskerLeft cupProfile (splitProfile.reverse 1) coevMerge
    (isLineEnd_empty (-a)) (isLineEnd_pair a) (isLineEnd_pair a) (η := 1 / 4) (by norm_num)
    (fun t y h ↦ by
      simp only [cupProfile, CurveProfile.ofBand] at h ⊢
      simp [band, pairFn, elbowFn_of_ge (show 3 / 4 ≤ t by linarith)])
    (fun s t y h ↦ by
      simp [splitProfile, SurfaceProfile.reverse, SurfaceProfile.ofSheet, sheet, pairFn,
        splitShape_eq_zero (Or.inl h.le)])
    (fun s t y h ↦ by
      simp only [cupProfile, CurveProfile.ofBand] at h ⊢
      simp [coevMerge, SurfaceProfile.ofSheet, sheet, band, coevMergeFn,
        splitShape_eq_zero (Or.inl (show t - 1 ≤ 1 / 4 by linarith))])
    (fun s t y h ↦ by
      simp only [cupProfile, CurveProfile.ofBand] at h ⊢
      simp [coevMerge, splitProfile, SurfaceProfile.reverse, SurfaceProfile.ofSheet, sheet,
        coevMergeFn, elbowFn_of_ge (show 3 / 4 ≤ t by linarith)])
    (cup_comp_capCup a) (cup_comp_pairId a)⟩

theorem isCast_whiskerLeft_split :
    IsCast (X := BordismPoints.empty) (Y := pairPoints a) (coevHom a ◁ (saddlePair a).inv)
      (K' := cupProfile.bordism (isLineEnd_empty (-a)) (isLineEnd_pair a))
      (L' := tripleCupProfile.bordism (isLineEnd_empty (-a)) (isLineEnd_pair a))
      (TwoCell.mk ((coevMerge.reverse 1).bordism _ _)) :=
  (IsCast.whiskerLeft (X := pairPoints a) (Y := pairPoints a) (Z := BordismPoints.empty)
    ⟨_, _, rfl⟩ (coevHom a)).trans
    ⟨_, _, SurfaceProfile.mk_whiskerLeft cupProfile splitProfile (coevMerge.reverse 1)
    (isLineEnd_empty (-a)) (isLineEnd_pair a) (isLineEnd_pair a) (η := 1 / 4) (by norm_num)
    (fun t y h ↦ by
      simp only [cupProfile, CurveProfile.ofBand] at h ⊢
      simp [band, pairFn, elbowFn_of_ge (show 3 / 4 ≤ t by linarith)])
    (fun s t y h ↦ by
      simp [splitProfile, SurfaceProfile.ofSheet, sheet, pairFn, splitShape_eq_zero (Or.inl h.le)])
    (fun s t y h ↦ by
      simp only [cupProfile, CurveProfile.ofBand] at h ⊢
      simp [coevMerge, SurfaceProfile.reverse, SurfaceProfile.ofSheet, sheet, band, coevMergeFn,
        splitShape_eq_zero (Or.inl (show t - 1 ≤ 1 / 4 by linarith))])
    (fun s t y h ↦ by
      simp only [cupProfile, CurveProfile.ofBand] at h ⊢
      simp [coevMerge, splitProfile, SurfaceProfile.reverse, SurfaceProfile.ofSheet, sheet,
        coevMergeFn, elbowFn_of_ge (show 3 / 4 ≤ t by linarith)])
    (cup_comp_pairId a) (cup_comp_capCup a)⟩

theorem isCast_death_whiskerRight :
    IsCast (X := BordismPoints.empty) (Y := pairPoints a) (circleDeath a ▷ coevHom a)
      (K' := tripleCupProfile.bordism (isLineEnd_empty (-a)) (isLineEnd_pair a))
      (L' := cupProfile.bordism (isLineEnd_empty (-a)) (isLineEnd_pair a))
      (TwoCell.mk ((birthCoev.reverse 1).bordism _ _)) :=
  (IsCast.whiskerRight (X := BordismPoints.empty) (Y := BordismPoints.empty)
    ⟨_, _, rfl⟩ (coevHom a)).trans
    ⟨_, _, (birthProfile.reverse 1).mk_whiskerRight cupProfile (birthCoev.reverse 1)
    (isLineEnd_empty (-a)) (isLineEnd_empty (-a)) (isLineEnd_pair a)
    (ℓ := fun s ↦ birthDelay (1 - s))
    ⟨contDiff_birthDelay.comp (contDiff_const.sub contDiff_id),
      fun s ↦ (birthDelay_mem _).1, 3, fun s hs ↦ birthDelay_of_ge (by linarith),
      fun s hs ↦ birthDelay_of_le (by linarith)⟩ (η := 1 / 4) (by norm_num)
    (fun s t y h ↦ by
      simp only [birthProfile, SurfaceProfile.reverse, SurfaceProfile.ofSheet, sheet, emptyFn,
        birthShape_before h]
      norm_num)
    (fun t y h ↦ by simp [cupProfile, CurveProfile.ofBand, band, emptyFn, elbowFn_of_le h.le])
    (fun s t y h ↦ by
      simp [birthCoev, birthProfile, SurfaceProfile.reverse, SurfaceProfile.ofSheet, sheet,
        birthCoevFn, elbowFn_of_le (show t - birthDelay (1 - s) ≤ 1 / 4 by linarith)])
    (fun s t y h ↦ by
      simp [birthCoev, cupProfile, CurveProfile.ofBand, SurfaceProfile.reverse,
        SurfaceProfile.ofSheet, sheet, band, birthCoevFn, birthShape_before h])
    (cupCap_comp_cup a) (emptyId_comp_cup a)⟩

theorem isCast_whiskerLeft_birth :
    IsCast (X := pairPoints a) (Y := BordismPoints.empty) (evHom a ◁ circleBirth a)
      (K' := capProfile.bordism (isLineEnd_pair a) (isLineEnd_empty (-a)))
      (L' := tripleCapProfile.bordism (isLineEnd_pair a) (isLineEnd_empty (-a)))
      (TwoCell.mk (evBirth.bordism _ _)) :=
  (IsCast.whiskerLeft (X := BordismPoints.empty) (Y := BordismPoints.empty) (Z := pairPoints a)
    ⟨_, _, rfl⟩ (evHom a)).trans
    ⟨_, _, SurfaceProfile.mk_whiskerLeft capProfile birthProfile evBirth
    (isLineEnd_pair a) (isLineEnd_empty (-a)) (isLineEnd_empty (-a)) (η := 1 / 4) (by norm_num)
    (fun t y h ↦ by
      simp only [capProfile, CurveProfile.ofBand] at h ⊢
      simp [band, emptyFn, elbowFn_of_ge (show 3 / 4 ≤ t by linarith)])
    (fun s t y h ↦ by
      simp [birthProfile, SurfaceProfile.ofSheet, sheet, emptyFn,
        birthShape_eq_zero (Or.inl h.le)])
    (fun s t y h ↦ by
      simp only [capProfile, CurveProfile.ofBand] at h ⊢
      simp [evBirth, SurfaceProfile.ofSheet, sheet, band, evBirthFn,
        birthShape_eq_zero (Or.inl (show t - 1 ≤ 1 / 4 by linarith))])
    (fun s t y h ↦ by
      simp only [capProfile, CurveProfile.ofBand] at h ⊢
      simp [evBirth, birthProfile, SurfaceProfile.ofSheet, sheet,
        evBirthFn, elbowFn_of_ge (show 3 / 4 ≤ t by linarith)])
    (cap_comp_emptyId a) (cap_comp_cupCap a)⟩

theorem isCast_whiskerLeft_death :
    IsCast (X := pairPoints a) (Y := BordismPoints.empty) (evHom a ◁ circleDeath a)
      (K' := tripleCapProfile.bordism (isLineEnd_pair a) (isLineEnd_empty (-a)))
      (L' := capProfile.bordism (isLineEnd_pair a) (isLineEnd_empty (-a)))
      (TwoCell.mk ((evBirth.reverse 1).bordism _ _)) :=
  (IsCast.whiskerLeft (X := BordismPoints.empty) (Y := BordismPoints.empty) (Z := pairPoints a)
    ⟨_, _, rfl⟩ (evHom a)).trans
    ⟨_, _, SurfaceProfile.mk_whiskerLeft capProfile (birthProfile.reverse 1) (evBirth.reverse 1)
    (isLineEnd_pair a) (isLineEnd_empty (-a)) (isLineEnd_empty (-a)) (η := 1 / 4) (by norm_num)
    (fun t y h ↦ by
      simp only [capProfile, CurveProfile.ofBand] at h ⊢
      simp [band, emptyFn, elbowFn_of_ge (show 3 / 4 ≤ t by linarith)])
    (fun s t y h ↦ by
      simp [birthProfile, SurfaceProfile.reverse, SurfaceProfile.ofSheet, sheet, emptyFn,
        birthShape_eq_zero (Or.inl h.le)])
    (fun s t y h ↦ by
      simp only [capProfile, CurveProfile.ofBand] at h ⊢
      simp [evBirth, SurfaceProfile.reverse, SurfaceProfile.ofSheet, sheet, band, evBirthFn,
        birthShape_eq_zero (Or.inl (show t - 1 ≤ 1 / 4 by linarith))])
    (fun s t y h ↦ by
      simp only [capProfile, CurveProfile.ofBand] at h ⊢
      simp [evBirth, birthProfile, SurfaceProfile.reverse, SurfaceProfile.ofSheet, sheet,
        evBirthFn, elbowFn_of_ge (show 3 / 4 ≤ t by linarith)])
    (cap_comp_cupCap a) (cap_comp_emptyId a)⟩

theorem isCast_merge_whiskerRight :
    IsCast (X := pairPoints a) (Y := BordismPoints.empty) ((saddlePair a).hom ▷ evHom a)
      (K' := tripleCapProfile.bordism (isLineEnd_pair a) (isLineEnd_empty (-a)))
      (L' := capProfile.bordism (isLineEnd_pair a) (isLineEnd_empty (-a)))
      (TwoCell.mk (mergeEv.bordism _ _)) :=
  (IsCast.whiskerRight (X := pairPoints a) (Y := pairPoints a)
    ⟨_, _, rfl⟩ (evHom a)).trans
    ⟨_, _, (splitProfile.reverse 1).mk_whiskerRight capProfile mergeEv (isLineEnd_pair a)
    (isLineEnd_pair a) (isLineEnd_empty (-a)) (ℓ := mergeDelay)
    ⟨contDiff_mergeDelay, fun s ↦ (mergeDelay_mem s).1, 3,
      fun s hs ↦ mergeDelay_of_le (by linarith), fun s hs ↦ mergeDelay_of_ge hs⟩
    (η := 1 / 4) (by norm_num)
    (fun s t y h ↦ by
      simp [splitProfile, SurfaceProfile.reverse, SurfaceProfile.ofSheet, sheet, pairFn,
        splitShape_before h])
    (fun t y h ↦ by simp [capProfile, CurveProfile.ofBand, band, pairFn, elbowFn_of_le h.le])
    (fun s t y h ↦ by
      simp [mergeEv, splitProfile, SurfaceProfile.reverse, SurfaceProfile.ofSheet, sheet,
        mergeEvFn, elbowFn_of_le (show t - mergeDelay s ≤ 1 / 4 by linarith)])
    (fun s t y h ↦ by
      simp [mergeEv, capProfile, CurveProfile.ofBand, SurfaceProfile.ofSheet, sheet, band,
        mergeEvFn, splitShape_before h])
    (capCup_comp_cap a) (pairId_comp_cap a)⟩

theorem isCast_split_whiskerRight :
    IsCast (X := pairPoints a) (Y := BordismPoints.empty) ((saddlePair a).inv ▷ evHom a)
      (K' := capProfile.bordism (isLineEnd_pair a) (isLineEnd_empty (-a)))
      (L' := tripleCapProfile.bordism (isLineEnd_pair a) (isLineEnd_empty (-a)))
      (TwoCell.mk ((mergeEv.reverse 1).bordism _ _)) :=
  (IsCast.whiskerRight (X := pairPoints a) (Y := pairPoints a)
    ⟨_, _, rfl⟩ (evHom a)).trans
    ⟨_, _, splitProfile.mk_whiskerRight capProfile (mergeEv.reverse 1) (isLineEnd_pair a)
    (isLineEnd_pair a) (isLineEnd_empty (-a)) (ℓ := fun s ↦ mergeDelay (1 - s))
    ⟨contDiff_mergeDelay.comp (contDiff_const.sub contDiff_id), fun s ↦ (mergeDelay_mem _).1, 2,
      fun s hs ↦ mergeDelay_of_ge (by linarith), fun s hs ↦ mergeDelay_of_le (by linarith)⟩
    (η := 1 / 4) (by norm_num)
    (fun s t y h ↦ by
      have h' := splitShape_before (s := 1 - s) h
      rw [show 1 - (1 - s) = s by ring] at h'
      simp [splitProfile, SurfaceProfile.ofSheet, sheet, pairFn, h'])
    (fun t y h ↦ by simp [capProfile, CurveProfile.ofBand, band, pairFn, elbowFn_of_le h.le])
    (fun s t y h ↦ by
      simp [mergeEv, splitProfile, SurfaceProfile.reverse, SurfaceProfile.ofSheet, sheet,
        mergeEvFn, elbowFn_of_le (show t - mergeDelay (1 - s) ≤ 1 / 4 by linarith)])
    (fun s t y h ↦ by
      have h' := splitShape_before (s := 1 - s) h
      rw [show 1 - (1 - s) = s by ring] at h'
      simp [mergeEv, capProfile, CurveProfile.ofBand, SurfaceProfile.reverse,
        SurfaceProfile.ofSheet, sheet, band, mergeEvFn, h'])
    (pairId_comp_cap a) (capCup_comp_cap a)⟩

theorem isSweep_evCancel :
    TwoCell.IsSweep (K := (evHom a : pairPoints a ⟶ BordismPoints.empty)) (K' := evHom a)
        (TwoCell.mk (evCancel.bordism (isLineEnd_pair a) (isLineEnd_empty (-a)))) ∧
      TwoCell.IsSweep (K := (evHom a : pairPoints a ⟶ BordismPoints.empty)) (K' := evHom a)
        (TwoCell.mk ((evCancel.reverse 3).bordism (isLineEnd_pair a) (isLineEnd_empty (-a)))) :=
  evMotion.isSweep evCancel (isLineEnd_pair a) (isLineEnd_empty (-a)) rfl rfl
    (fun t y h ↦ by simp [evMotion, band, pairFn, elbowFn_of_le h])
    (fun t y h ↦ by simp [evMotion, band, emptyFn, elbowFn_of_ge h])

theorem isSweep_coevCancel :
    TwoCell.IsSweep (K := (coevHom a : BordismPoints.empty ⟶ pairPoints a)) (K' := coevHom a)
        (TwoCell.mk (coevCancel.bordism (isLineEnd_empty (-a)) (isLineEnd_pair a))) ∧
      TwoCell.IsSweep (K := (coevHom a : BordismPoints.empty ⟶ pairPoints a)) (K' := coevHom a)
        (TwoCell.mk ((coevCancel.reverse 3).bordism (isLineEnd_empty (-a)) (isLineEnd_pair a))) :=
  coevMotion.isSweep coevCancel (isLineEnd_empty (-a)) (isLineEnd_pair a) rfl rfl
    (fun t y h ↦ by simp [coevMotion, band, emptyFn, elbowFn_of_le h])
    (fun t y h ↦ by simp [coevMotion, band, pairFn, elbowFn_of_ge h])

variable {e' : tensorObj (BordismPoints.point (-a)) (BordismPoints.point a) ⟶
    SymmetricMonoidalBicategoryData.unit}
  {c' : SymmetricMonoidalBicategoryData.unit ⟶
    tensorObj (BordismPoints.point (-a)) (BordismPoints.point a)}
  (d : ElbowCells (BordismPoints.point a) (BordismPoints.point (-a)) (evHom a) (coevHom a) e' c')

/-- A cup and a saddle cancel on the coevaluation. -/
theorem cupSaddle_eq_id (hc : d.cup = circleBirth a) (hs : d.saddle = saddlePair a) :
    d.cupSaddle = 𝟙 (coevHom a) := by
  have hv := IsStack.mk_comp_mk isStack_coevCancel (isLineEnd_empty (-a)) (isLineEnd_pair a)
  have := (isSweep_coevCancel a).1
  simp only [ElbowCells.cupSaddle, hc, hs]
  refine Eq.trans ?_ (eq_id_of_isCast (isArcs_coevaluation a) (isCast_birth_whiskerRight a)
    (isCast_whiskerLeft_saddle a) hv this (MooreBordism.id_comp _).symm
    (MooreBordism.comp_assoc _ _ _) (MooreBordism.comp_id _))
  simp [bicategoricalComp]
  rfl

/-- A cup and a saddle cancel on the evaluation. -/
theorem cupSaddleEv_eq_id (hc : d.cup = circleBirth a) (hs : d.saddle = saddlePair a) :
    d.cupSaddleEv = 𝟙 (evHom a) := by
  simp only [ElbowCells.cupSaddleEv, hc, hs]
  refine Eq.trans ?_ (eq_id_of_isCast (isArcs_evaluation a) (isCast_whiskerLeft_birth a)
    (isCast_merge_whiskerRight a)
    (IsStack.mk_comp_mk isStack_evCancel (isLineEnd_pair a) (isLineEnd_empty (-a)))
    (isSweep_evCancel a).1 (MooreBordism.comp_id _).symm (MooreBordism.comp_assoc _ _ _).symm
    (MooreBordism.id_comp _))
  simp [bicategoricalComp]
  rfl

/-- A saddle and a cap cancel on the coevaluation. -/
theorem saddleCap_eq_id (hc : d.cap = circleDeath a) (hs : d.saddle = saddlePair a) :
    d.saddleCap = 𝟙 (coevHom a) := by
  simp only [ElbowCells.saddleCap, hc, hs]
  refine Eq.trans ?_ (eq_id_of_isCast (isArcs_coevaluation a) (isCast_whiskerLeft_split a)
    (isCast_death_whiskerRight a)
    (IsStack.mk_comp_mk isStack_coevCancel.reverse (isLineEnd_empty (-a)) (isLineEnd_pair a))
    (isSweep_coevCancel a).2 (MooreBordism.comp_id _).symm (MooreBordism.comp_assoc _ _ _).symm
    (MooreBordism.id_comp _))
  simp [bicategoricalComp]
  rfl

/-- A saddle and a cap cancel on the evaluation. -/
theorem saddleCapEv_eq_id (hc : d.cap = circleDeath a) (hs : d.saddle = saddlePair a) :
    d.saddleCapEv = 𝟙 (evHom a) := by
  simp only [ElbowCells.saddleCapEv, hc, hs]
  refine Eq.trans ?_ (eq_id_of_isCast (isArcs_evaluation a) (isCast_split_whiskerRight a)
    (isCast_whiskerLeft_death a)
    (IsStack.mk_comp_mk isStack_evCancel.reverse (isLineEnd_pair a) (isLineEnd_empty (-a)))
    (isSweep_evCancel a).2 (MooreBordism.id_comp _).symm (MooreBordism.comp_assoc _ _ _)
    (MooreBordism.comp_id _))
  simp [bicategoricalComp]
  rfl

end Canon.Bord2
