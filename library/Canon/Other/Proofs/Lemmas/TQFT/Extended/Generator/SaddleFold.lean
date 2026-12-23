import Canon.Other.Proofs.Lemmas.TQFT.Extended.Generator.Fold
import Canon.Other.Proofs.Lemmas.TQFT.Extended.Generator.Morse

/-!
# A saddle beside a strand, followed by a fold

The cell of a saddle on two of three strands, followed by a bordism of arcs which folds them to
one, is conjugate to a family of cubics.

## Main definitions

* `Bord2.CubicBand.IsConcat`: a cubic curve which is one followed by another.
* `Bord2.pairTwoProfile`, `Bord2.mergeTwo`, `Bord2.splitTwo`: the saddles between bands of length
  two.

## Main results

* `Bord2.isConj_saddleFold`.
* `Bord2.isConj_saddleFolds`: the saddle beside a strand as the four families of cubics.
-/

open Set CategoryTheory Bicategory
open scoped ContDiff

noncomputable section

namespace Canon.Bord2

open Real (smoothTransition)
open SymmetricMonoidalBicategoryData

universe u

/-- The curve `Φ` is `Γ` followed by `F`. -/
structure CubicBand.IsConcat {p q r : ℝ} (Φ : CubicBand p r) (Γ : CubicBand p q)
    (F : CubicBand q r) : Prop where
  length_eq : Γ.length + F.length = Φ.length
  first : ∀ t ≤ Γ.length + 1 / 8, Φ.linTerm t = Γ.linTerm t ∧ Φ.constTerm t = Γ.constTerm t
  second : ∀ t, Γ.length - 1 / 8 ≤ t →
    Φ.linTerm t = F.linTerm (t - Γ.length) ∧ Φ.constTerm t = F.constTerm (t - Γ.length)

theorem CubicBand.IsConcat.mirror {p q r : ℝ} {Φ : CubicBand p r} {Γ : CubicBand p q}
    {F : CubicBand q r} (h : Φ.IsConcat Γ F) : Φ.mirror.IsConcat Γ.mirror F.mirror where
  length_eq := h.length_eq
  first t ht := ⟨(h.first t ht).1, congrArg Neg.neg (h.first t ht).2⟩
  second t ht := ⟨(h.second t ht).1, congrArg Neg.neg (h.second t ht).2⟩

theorem isConcat_straightFold : straightFoldBand.IsConcat straightBand foldBand where
  length_eq := by norm_num [straightBand, foldBand, straightFoldBand, topBand]
  first t ht := by
    replace ht : t ≤ 2 + 1 / 8 := ht
    simp only [straightFoldBand, topBand, straightBand, topLin, topConst,
      ramp_of_le (u := 3) (v := 4) (by norm_num) (show t ≤ 3 by linarith),
      ramp_of_le (u := 9 / 4) (v := 11 / 4) (by norm_num) (show t ≤ 9 / 4 by linarith)]
    norm_num
  second t _ := by
    simp only [straightFoldBand, topBand, straightBand, foldBand, sub_add_cancel, and_self]

theorem isConcat_splitFold : splitFoldBand.IsConcat splitBand foldBand where
  length_eq := by norm_num [splitBand, foldBand, splitFoldBand, bottomBand]
  first t ht := bottom_zero_eq (by
    replace ht : t ≤ 2 + 1 / 8 := ht
    linarith)
  second t ht := by
    replace ht : 2 - 1 / 8 ≤ t := ht
    simp only [splitFoldBand, bottomBand, splitBand, foldBand, sub_add_cancel, bottomLin,
      bottomConst, topLin, topConst, splitHalf_eq_zero (Or.inr (show 7 / 4 ≤ t by linarith))]
    exact ⟨by ring, by ring⟩

variable {ε : Type u} [InvolutiveNeg ε] (a : ε) {ρ : ℝ} (hρ : ρ = 1 ∨ ρ = -1)

/-- The cell of a band beside a point, followed by a bordism which is the cubic fold up to a sweep,
is conjugate to that of a family of folded cubics. -/
theorem isConj_saddleFold {γ γ' : CurveProfile pairFn pairFn} {g g' : ℝ → ℝ}
    (hg : ∀ t, g t ≤ 1) (hγ : γ.fn = band g) (hg' : ∀ t, g' t ≤ 1) (hγ' : γ'.fn = band g')
    {Γ Γ' : CubicBand 1 1}
    (hΓ : ∀ t, Γ.linTerm t = (3 + g t) / 4 ∧ Γ.constTerm t = ρ * ((1 - g t) / 4))
    (hΓ' : ∀ t, Γ'.linTerm t = (3 + g' t) / 4 ∧ Γ'.constTerm t = ρ * ((1 - g' t) / 4))
    (hlen : γ.length = Γ.length) (hlen' : γ'.length = Γ'.length) (hl : Γ'.length = Γ.length)
    (S : SurfaceProfile γ γ') {G : ℝ × ℝ → ℝ} (hS : S.fn = sheet G) (hG : ∀ x, G x ≤ 1)
    (hT : ∀ s t, G (s, t) = (1 - smoothTransition s) * g t + smoothTransition s * g' t)
    {F Φ Φ' : CubicBand 1 (-1)} (h : Φ.IsConcat Γ F) (h' : Φ'.IsConcat Γ' F)
    (hreg : IsRegularFunction (blendFn Γ.fn Γ'.fn))
    (hreg' : IsRegularFunction (blendFn Φ.fn Φ'.fn)) :
    TwoCell.IsConj
      (tensorHom₂ (TwoCell.mk (S.bordism (isLineEnd_pair a) (isLineEnd_pair a)) :
          (γ.bordism (isLineEnd_pair a) (isLineEnd_pair a) : pairPoints a ⟶ pairPoints a) ⟶
            γ'.bordism (isLineEnd_pair a) (isLineEnd_pair a))
        (𝟙 (𝟙 (BordismPoints.point a))) ▷ (strandArcs hρ a ≫ foldHom a F))
      (strandArcs hρ a ◁ (TwoCell.mk ((Φ.blend Φ' hreg').bordism (isLineEnd_triple a)
          (isLineEnd_point_cubic a)) :
        (Φ.profile.bordism _ _ : triplePoints a ⟶ BordismPoints.point a) ⟶
          Φ'.profile.bordism _ _)) := by
  have hs := isConj_strand hρ a γ Γ hg hγ hΓ hlen hg' hγ' hΓ' hlen' S (Γ.blend Γ' hreg) hG hS
    (fun s t y ↦ by
      simp only [CubicBand.blend, blendFn, CubicBand.fn, cubicFn, (hΓ t).1, (hΓ t).2, (hΓ' t).1,
        (hΓ' t).2, hT]
      ring)
  refine (TwoCell.isConj_assoc _ _ _).symm.trans ((hs.whiskerRight (foldHom a F)).trans
    ((TwoCell.isConj_middle _ _ _).trans (TwoCell.IsConj.whiskerLeft ?_ _)))
  rw [(Γ.blend Γ' hreg).mk_whiskerRight F.profile (Φ.blend Φ' hreg') (isLineEnd_triple a)
    (isLineEnd_triple a) (isLineEnd_point_cubic a) (ℓ := fun _ ↦ Γ.length)
    ⟨contDiff_const, fun _ ↦ Γ.length_nonneg, 0, fun _ _ ↦ rfl, fun _ _ ↦ hl.symm⟩
    (η := 1 / 8) (by norm_num) (fun s t y ht ↦ ?_) (fun t y ht ↦ ?_) (fun s t y ht ↦ ?_)
    (fun s t y ht ↦ ?_) (concat_bordism h) (concat_bordism h')]
  · exact TwoCell.isConj_sweep_comp _ _ _
  · simp only [CubicBand.blend, blendFn, CubicBand.fn, cubicFn, (Γ.after t ht.le).1,
      (Γ.after t ht.le).2, (Γ'.after t (hl.symm ▸ ht.le)).1, (Γ'.after t (hl.symm ▸ ht.le)).2,
      cubicEnd]
    ring_nf
  · simp only [CubicBand.profile, CubicBand.fn, cubicFn, (F.before t ht.le).1,
      (F.before t ht.le).2, cubicEnd, add_zero]
  · simp only [CubicBand.blend, blendFn, CubicBand.fn, cubicFn, (h.first t ht.le).1,
      (h.first t ht.le).2, (h'.first t (hl.symm ▸ ht.le)).1, (h'.first t (hl.symm ▸ ht.le)).2]
  · simp only [CubicBand.blend, CubicBand.profile, blendFn, CubicBand.fn, cubicFn,
      (h.second t ht.le).1, (h.second t ht.le).2, (h'.second t (hl.symm ▸ ht.le)).1,
      (h'.second t (hl.symm ▸ ht.le)).2, hl]
    ring_nf
where
  concat_bordism {Γ : CubicBand 1 1} {Φ F : CubicBand 1 (-1)} (h : Φ.IsConcat Γ F) :
      (Γ.profile.bordism (isLineEnd_triple a) (isLineEnd_triple a)).comp
          (F.profile.bordism (isLineEnd_triple a) (isLineEnd_point_cubic a)) =
        Φ.profile.bordism (isLineEnd_triple a) (isLineEnd_point_cubic a) :=
    Γ.profile.bordism_comp F.profile Φ.profile _ _ _ h.length_eq ⟨1 / 8, by norm_num,
      fun t y ht ↦ by
        simp only [CubicBand.profile] at ht ⊢
        simp only [CubicBand.fn, cubicFn, (h.first t ht.le).1, (h.first t ht.le).2],
      fun t y ht ↦ by
        simp only [CubicBand.profile] at ht ⊢
        simp only [CubicBand.fn, cubicFn, (h.second t ht.le).1, (h.second t ht.le).2]⟩

/-- Two straight strands of length two. -/
def pairTwoProfile : CurveProfile pairFn pairFn :=
  { pairIdProfile with
    length := 2
    length_nonneg := by norm_num
    exists_collar := ⟨1, one_pos, fun _ _ _ ↦ rfl, fun _ _ _ ↦ rfl⟩ }

/-- The saddle from two straight strands of length two to two elbows. -/
def splitTwo : SurfaceProfile pairTwoProfile capCupProfile :=
  { splitProfile with }

/-- The saddle from two elbows to two straight strands of length two. -/
def mergeTwo : SurfaceProfile capCupProfile pairTwoProfile :=
  { splitProfile.reverse 1 with }

/-- The saddles are those between bands of length two. -/
theorem isConj_saddlePair_two :
    TwoCell.IsConj (saddlePair a).hom
        (TwoCell.mk (mergeTwo.bordism (isLineEnd_pair a) (isLineEnd_pair a)) :
          (capCupProfile.bordism _ _ : pairPoints a ⟶ pairPoints a) ⟶
            pairTwoProfile.bordism _ _) ∧
      TwoCell.IsConj (saddlePair a).inv
        (TwoCell.mk (splitTwo.bordism (isLineEnd_pair a) (isLineEnd_pair a)) :
          (pairTwoProfile.bordism _ _ : pairPoints a ⟶ pairPoints a) ⟶
            capCupProfile.bordism _ _) :=
  ⟨(@TwoCell.isConj_sweep_comp _ _ _ _ _ _ _ _ _ _ _ (TwoCell.isSweep_eqToHom _)
        (TwoCell.isSweep_eqToHom _)).trans (TwoCell.isConj_reshape rfl rfl rfl),
    (@TwoCell.isConj_sweep_comp _ _ _ _ _ _ _ _ _ _ _ (TwoCell.isSweep_eqToHom _)
        (TwoCell.isSweep_eqToHom _)).trans (TwoCell.isConj_reshape rfl rfl rfl)⟩

/-- Conjugate cells beside a strand, whiskered by bordisms between which there is a sweep. -/
theorem isConj_beside {P Q X Y : BordismPoints ε} {K L K' L' : P ⟶ Q} {η : K ⟶ L} {θ : K' ⟶ L'}
    (h : TwoCell.IsConj η θ) {M M' : tensorObj Q X ⟶ Y} (κ : M ⟶ M') (hκ : TwoCell.IsSweep κ) :
    TwoCell.IsConj (tensorHom₂ η (𝟙 (𝟙 X)) ▷ M) (tensorHom₂ θ (𝟙 (𝟙 X)) ▷ M') :=
  ((h.sumHom₂ (.refl _)).whiskerRight M).trans
    (@TwoCell.isConj_whiskerRight_of_isSweep _ _ _ _ _ _ _ _ _ _ κ hκ)

theorem isBelow_straightBand : straightBand.IsBelow splitBand := fun t y hy ↦ by
  simp only [straightBand, splitBand]
  nlinarith [(splitHalf_mem t).1, (abs_lt.1 hy).2]

variable {M : tensorObj (pairPoints a) (BordismPoints.point a) ⟶ BordismPoints.point a}

/-- A saddle beside a strand, followed by a bordism which is the upper fold up to a sweep, is
conjugate to the family of folded cubics. -/
theorem isConj_saddleFolds (h : ∃ κ : M ⟶ strandArcs (Or.inl rfl) a ≫ foldHom a foldBand,
      TwoCell.IsSweep κ) :
    TwoCell.IsConj (tensorHom₂ (saddlePair a).hom (𝟙 (𝟙 (BordismPoints.point a))) ▷ M)
        (strandArcs (Or.inl rfl) a ◁ (TwoCell.mk ((splitFoldBand.blend straightFoldBand
            isBelow_straightFold.regular.1).bordism (isLineEnd_triple a)
            (isLineEnd_point_cubic a)) :
          (splitFoldBand.profile.bordism _ _ : triplePoints a ⟶ BordismPoints.point a) ⟶
            straightFoldBand.profile.bordism _ _)) ∧
      TwoCell.IsConj (tensorHom₂ (saddlePair a).inv (𝟙 (𝟙 (BordismPoints.point a))) ▷ M)
        (strandArcs (Or.inl rfl) a ◁ (TwoCell.mk ((straightFoldBand.blend splitFoldBand
            isBelow_straightFold.regular.2).bordism (isLineEnd_triple a)
            (isLineEnd_point_cubic a)) :
          (straightFoldBand.profile.bordism _ _ : triplePoints a ⟶ BordismPoints.point a) ⟶
            splitFoldBand.profile.bordism _ _)) := by
  obtain ⟨κ, hκ⟩ := h
  have hc : ∀ t, capCupFn t ≤ 1 := fun t ↦ (capCupFn_mem_Icc t).2
  have eΓ : ∀ t, splitBand.linTerm t = (3 + capCupFn t) / 4 ∧
      splitBand.constTerm t = 1 * ((1 - capCupFn t) / 4) := fun t ↦ by
    simp only [splitBand, splitHalf_eq, splitShape]
    exact ⟨by ring, by ring⟩
  have eΓ' : ∀ t, straightBand.linTerm t = (3 + 1) / 4 ∧
      straightBand.constTerm t = 1 * ((1 - 1) / 4) := fun t ↦ by norm_num [straightBand]
  constructor
  · refine (isConj_beside (isConj_saddlePair_two a).1 κ hκ).trans
      (isConj_saddleFold a _ hc rfl (fun _ ↦ le_rfl) rfl eΓ eΓ' rfl rfl rfl _
        (G := fun x ↦ 1 + smoothTransition (1 - x.1) * -splitShape x.2) rfl
        (fun x ↦ splitFn_le _ _) (fun s t ↦ ?_) isConcat_splitFold isConcat_straightFold
        isBelow_straightBand.regular.1 _)
    simp only [smoothTransition_one_sub, splitShape]
    ring
  · refine (isConj_beside (isConj_saddlePair_two a).2 κ hκ).trans
      (isConj_saddleFold a _ (fun _ ↦ le_rfl) rfl hc rfl eΓ' eΓ rfl rfl rfl _
        (G := fun x ↦ 1 + smoothTransition x.1 * -splitShape x.2) rfl
        (fun x ↦ splitFn_le _ _) (fun s t ↦ ?_) isConcat_straightFold isConcat_splitFold
        isBelow_straightBand.regular.2 _)
    simp only [splitShape]
    ring

/-- A saddle beside a strand, followed by a bordism which is the lower fold up to a sweep, is
conjugate to the reflected family of folded cubics. -/
theorem isConj_saddleFolds_mirror
    (h : ∃ κ : M ⟶ strandArcs (Or.inr rfl) a ≫ foldHom a foldBand.mirror, TwoCell.IsSweep κ) :
    TwoCell.IsConj (tensorHom₂ (saddlePair a).inv (𝟙 (𝟙 (BordismPoints.point a))) ▷ M)
        (strandArcs (Or.inr rfl) a ◁ (TwoCell.mk ((straightFoldBand.mirror.blend
            splitFoldBand.mirror isBelow_straightFold.mirror.regular.1).bordism (isLineEnd_triple a)
            (isLineEnd_point_cubic a)) :
          (straightFoldBand.mirror.profile.bordism _ _ :
              triplePoints a ⟶ BordismPoints.point a) ⟶
            splitFoldBand.mirror.profile.bordism _ _)) ∧
      TwoCell.IsConj (tensorHom₂ (saddlePair a).hom (𝟙 (𝟙 (BordismPoints.point a))) ▷ M)
        (strandArcs (Or.inr rfl) a ◁ (TwoCell.mk ((splitFoldBand.mirror.blend
            straightFoldBand.mirror isBelow_straightFold.mirror.regular.2).bordism
            (isLineEnd_triple a) (isLineEnd_point_cubic a)) :
          (splitFoldBand.mirror.profile.bordism _ _ : triplePoints a ⟶ BordismPoints.point a) ⟶
            straightFoldBand.mirror.profile.bordism _ _)) := by
  obtain ⟨κ, hκ⟩ := h
  have hc : ∀ t, capCupFn t ≤ 1 := fun t ↦ (capCupFn_mem_Icc t).2
  have eΓ : ∀ t, splitBand.mirror.linTerm t = (3 + capCupFn t) / 4 ∧
      splitBand.mirror.constTerm t = -1 * ((1 - capCupFn t) / 4) := fun t ↦ by
    simp only [CubicBand.mirror, splitBand, splitHalf_eq, splitShape]
    exact ⟨by ring, by ring⟩
  have eΓ' : ∀ t, straightBand.mirror.linTerm t = (3 + 1) / 4 ∧
      straightBand.mirror.constTerm t = -1 * ((1 - 1) / 4) := fun t ↦ by
    norm_num [CubicBand.mirror, straightBand]
  constructor
  · refine (isConj_beside (isConj_saddlePair_two a).2 κ hκ).trans
      (isConj_saddleFold a _ (fun _ ↦ le_rfl) rfl hc rfl eΓ' eΓ rfl rfl rfl _
        (G := fun x ↦ 1 + smoothTransition x.1 * -splitShape x.2) rfl
        (fun x ↦ splitFn_le _ _) (fun s t ↦ ?_) isConcat_straightFold.mirror
        isConcat_splitFold.mirror isBelow_straightBand.mirror.regular.1 _)
    simp only [splitShape]
    ring
  · refine (isConj_beside (isConj_saddlePair_two a).1 κ hκ).trans
      (isConj_saddleFold a _ hc rfl (fun _ ↦ le_rfl) rfl eΓ eΓ' rfl rfl rfl _
        (G := fun x ↦ 1 + smoothTransition (1 - x.1) * -splitShape x.2) rfl
        (fun x ↦ splitFn_le _ _) (fun s t ↦ ?_) isConcat_splitFold.mirror
        isConcat_straightFold.mirror isBelow_straightBand.mirror.regular.2 _)
    simp only [smoothTransition_one_sub, splitShape]
    ring

end Canon.Bord2
