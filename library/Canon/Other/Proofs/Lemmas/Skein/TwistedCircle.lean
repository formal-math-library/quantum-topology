import Canon.Other.Proofs.Lemmas.Skein.KinkValue
import Canon.Other.Proofs.Lemmas.Skein.FramedLink.SpaceKnot

/-!
# The class of a circle with one positive twist

Two smooth families turn the closed positive kink into a circle whose framing makes one turn, so
that circle has the class of the kink.
-/

noncomputable section

open Real Set Module
open scoped Manifold ContDiff

namespace Canon.Skein.Closure

/-- The derivative of a curve given in the coordinates of the kink. -/
lemma hasDerivAt_pt {u w z : ℝ → ℝ} {u' w' z' t : ℝ} (hu : HasDerivAt u u' t)
    (hw : HasDerivAt w w' t) (hz : HasDerivAt z z' t) :
    HasDerivAt (fun s => pt (u s) (w s) (z s)) (pt u' w' z') t := by
  refine hasDerivAt_iff_hasFDerivAt.2 (hasFDerivWithinAt_univ.1 (hasFDerivWithinAt_euclidean.2
    fun i => hasFDerivWithinAt_univ.2 ?_))
  fin_cases i
  · exact ((hu.add hw).div_const 2).hasFDerivAt.congr_fderiv (by ext; simp)
  · exact ((hw.sub hu).div_const 2).hasFDerivAt.congr_fderiv (by ext; simp)
  · exact hz.hasFDerivAt.congr_fderiv (by ext; simp)

/-- Smooth coordinates give a smooth curve. -/
lemma contDiff_pt {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {u w z : F → ℝ}
    (hu : ContDiff ℝ ∞ u) (hw : ContDiff ℝ ∞ w) (hz : ContDiff ℝ ∞ z) :
    ContDiff ℝ ∞ fun t => pt (u t) (w t) (z t) :=
  contDiff_euclidean.2 fun j => by fin_cases j <;> simp <;> fun_prop

/-- Independence of two vectors in the coordinates of the kink. -/
lemma linearIndependent_pt {u' w' z' a b c : ℝ} (h : u' * c - z' * a ≠ 0 ∨ w' * c - z' * b ≠ 0) :
    LinearIndependent ℝ ![pt u' w' z', pt a b c] := by
  by_cases h1 : pt u' w' z' 0 * pt a b c 2 - pt u' w' z' 2 * pt a b c 0 = 0
  · refine linearIndependent_pair_of_minor 1 2 fun h2 => ?_
    simp only [pt_zero, pt_one, pt_two] at h1 h2
    rcases h with h | h <;> exact h (by linarith)
  · exact linearIndependent_pair_of_minor 0 2 h1

/-- The vertical vector in the coordinates of the kink. -/
lemma pt_zero_zero_one : pt 0 0 1 = EuclideanSpace.single (2 : Fin 3) (1 : ℝ) := by
  ext i; fin_cases i <;> simp

/-- The height of the kink deformed to the cosine. -/
def liftedZ (σ t : ℝ) : ℝ := (1 - σ) * zcoord t + σ * cn t

/-- The height of the kink is periodic and its deformations are smooth. -/
lemma contDiff_liftedZ : ContDiff ℝ ∞ fun p : ℝ × ℝ => liftedZ p.1 p.2 :=
  ((contDiff_const.sub contDiff_fst).mul (contDiff_zcoord.comp contDiff_snd)).add
    (contDiff_fst.mul (contDiff_cn.comp contDiff_snd))

/-- The rounded first coordinate is smooth. -/
lemma contDiff_oneU : ContDiff ℝ ∞ fun p : ℝ × ℝ => oneU p.1 p.2 :=
  ((contDiff_const.sub contDiff_fst).mul (contDiff_ucoord.comp contDiff_snd)).add
    (contDiff_fst.mul (contDiff_const.mul (contDiff_sn.comp contDiff_snd)))

/-- The kink with its coordinates rounded and its height deformed to the cosine. -/
lemma isSpaceKnot_lifted {σ : ℝ} (h₀ : 0 ≤ σ) (h₁ : σ ≤ 1) :
    IsSpaceKnot (fun t => pt (oneU σ t) (wcoord t) (liftedZ σ t)) fun _ => pt 0 0 1 := by
  refine ⟨contDiff_pt (contDiff_oneU.comp (contDiff_const.prodMk contDiff_id)) contDiff_wcoord
    (contDiff_liftedZ.comp (contDiff_const.prodMk contDiff_id)), contDiff_const,
    fun t => ⟨by simp [oneU, liftedZ, wcoord, zcoord, ucoord_add_one, sn_add_one, cn_add_one], rfl⟩,
    fun s t e => ?_, fun t => ?_⟩
  · obtain ⟨hu, hw, hz⟩ := pt_eq_iff.1 e
    have hS : sn s = sn t := le_antisymm (not_lt.1 fun h => (oneU_lt h₀ h₁ h).ne hu.symm)
      (not_lt.1 fun h => (oneU_lt h₀ h₁ h).ne hu)
    refine exists_eq_add_int hS ?_
    by_cases h0 : sn s = 0
    · have hs := sn_sq_add_cn_sq s
      have ht := sn_sq_add_cn_sq t
      rw [← hS, h0] at ht
      rw [h0] at hs
      rcases sq_eq_sq_iff_eq_or_eq_neg.1 (show cn s ^ 2 = cn t ^ 2 by linarith) with h | h
      · exact h
      · exfalso
        have hb : 0 < bend 0 := bend_pos (by norm_num)
        rcases sq_eq_one_iff.1 (show cn t ^ 2 = 1 by linarith) with h1 | h1 <;>
          · rw [h1] at h
            simp only [liftedZ, zcoord, wcoord, ← hS, h0, h, h1] at hz
            norm_num [Real.smoothTransition.zero_of_nonpos,
              Real.smoothTransition.one_of_one_le] at hz
            rcases h₀.lt_or_eq with hσ | hσ <;> nlinarith
    · simp only [wcoord, ← hS] at hw
      exact mul_left_cancel₀ (mul_ne_zero (by norm_num) h0) hw
  · obtain ⟨a, ha, hd⟩ := deriv_ucoord t
    have hu : HasDerivAt (oneU σ)
        ((1 - σ) * (2 * π * cn t * a) + σ * (4 * (2 * π * cn t))) t :=
      (((contDiff_ucoord.differentiable (by simp) t).hasDerivAt.congr_deriv hd).const_mul
        (1 - σ)).add (((hasDerivAt_sn t).const_mul 4).const_mul σ)
    have hw : HasDerivAt wcoord
        (8 * (2 * π * cn t) * cn t + 8 * sn t * -(2 * π * sn t)) t :=
      ((hasDerivAt_sn t).const_mul 8).mul (hasDerivAt_cn t)
    have hz : HasDerivAt (liftedZ σ) (deriv (liftedZ σ) t) t :=
      ((contDiff_liftedZ.comp (contDiff_const.prodMk contDiff_id)).differentiable
        (by simp) t).hasDerivAt
    rw [(hasDerivAt_pt hu hw hz).deriv]
    refine linearIndependent_pt ?_
    simp only [mul_one, mul_zero, sub_zero]
    have hsq := sn_sq_add_cn_sq t
    by_cases hc : cn t = 0
    · right
      rw [hc] at hsq ⊢
      nlinarith [pi_pos]
    · left
      rw [show (1 - σ) * (2 * π * cn t * a) + σ * (4 * (2 * π * cn t)) =
        2 * π * cn t * ((1 - σ) * a + σ * 4) by ring]
      refine mul_ne_zero (mul_ne_zero (by positivity) hc) (ne_of_gt ?_)
      rcases h₀.lt_or_eq with hσ | hσ
      · nlinarith
      · rw [← hσ]; linarith

/-- The lifted kink opened to a circle while its framing turns. -/
lemma isSpaceKnot_opened {σ : ℝ} (h₁ : σ ≤ 1) :
    IsSpaceKnot (fun t => pt (4 * sn t) ((1 - σ) * wcoord t) (cn t))
      fun t => pt 0 (-(σ * sn t)) 1 := by
  refine ⟨contDiff_pt (contDiff_const.mul contDiff_sn) (contDiff_const.mul contDiff_wcoord)
    contDiff_cn, contDiff_pt contDiff_const (contDiff_const.mul contDiff_sn).neg contDiff_const,
    fun t => ⟨by simp [wcoord, sn_add_one, cn_add_one], by simp [sn_add_one]⟩, fun s t e => ?_,
    fun t => ?_⟩
  · obtain ⟨hu, -, hz⟩ := pt_eq_iff.1 e
    exact exists_eq_add_int (mul_left_cancel₀ (by norm_num) hu) hz
  · have hw : HasDerivAt wcoord
        (8 * (2 * π * cn t) * cn t + 8 * sn t * -(2 * π * sn t)) t :=
      ((hasDerivAt_sn t).const_mul 8).mul (hasDerivAt_cn t)
    rw [(hasDerivAt_pt ((hasDerivAt_sn t).const_mul 4) (hw.const_mul (1 - σ))
      (hasDerivAt_cn t)).deriv]
    refine linearIndependent_pt ?_
    have hsq := sn_sq_add_cn_sq t
    by_cases hc : cn t = 0
    · right
      rw [hc] at hsq ⊢
      have h1 : sn t ^ 2 = 1 := by linarith
      intro h
      have : (-(2 * π) : ℝ) * (8 * (1 - σ) + σ) = 0 := by
        linear_combination h + 2 * π * (8 * (1 - σ) + σ) * h1
      rcases mul_eq_zero.1 this with h' | h'
      · linarith [pi_pos]
      · linarith
    · left
      simp only [mul_one, mul_zero, sub_zero]
      exact mul_ne_zero (by norm_num) (mul_ne_zero (by positivity) hc)

/-- The linear change of coordinates that lays the opened kink into the horizontal plane. -/
def layFlat : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun p => !₂[2 * p 2, (p 0 - p 1) / 2, p 0 + p 1]
      map_add' := fun p q => by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun c p => by ext i; fin_cases i <;> simp <;> ring
      invFun := fun p => !₂[(p 2 + 2 * p 1) / 2, (p 2 - 2 * p 1) / 2, p 0 / 2]
      left_inv := fun p => by ext i; fin_cases i <;> simp <;> ring
      right_inv := fun p => by ext i; fin_cases i <;> simp <;> ring }

/-- The change of coordinates on the coordinates of the kink. -/
lemma layFlat_pt (u w z : ℝ) : layFlat (pt u w z) = !₂[2 * z, u / 2, w] := by
  show !₂[2 * pt u w z 2, (pt u w z 0 - pt u w z 1) / 2, pt u w z 0 + pt u w z 1] = _
  ext i; fin_cases i <;> simp <;> ring

/-- The change of coordinates is a positive embedding of space. -/
lemma isPositiveEmbedding_layFlat : IsPositiveEmbedding (standardOrientation 3) layFlat := by
  have hd : 0 < Matrix.det (Matrix.of fun i j => layFlat (EuclideanSpace.single j 1) i) := by
    have h : ∀ j, layFlat (EuclideanSpace.single j 1) =
        !₂[2 * (EuclideanSpace.single j (1 : ℝ) : EuclideanSpace ℝ (Fin 3)) 2,
          ((EuclideanSpace.single j (1 : ℝ) : EuclideanSpace ℝ (Fin 3)) 0 -
            (EuclideanSpace.single j (1 : ℝ) : EuclideanSpace ℝ (Fin 3)) 1) / 2,
          (EuclideanSpace.single j (1 : ℝ) : EuclideanSpace ℝ (Fin 3)) 0 +
            (EuclideanSpace.single j (1 : ℝ) : EuclideanSpace ℝ (Fin 3)) 1] := fun _ => rfl
    simp [Matrix.det_fin_three, h]
    norm_num
  refine ⟨layFlat.toHomeomorph.isOpenEmbedding, layFlat.contDiff.contMDiff,
    finrank_euclideanSpace_fin, fun p => ?_⟩
  have h := isPositiveFrame_affine 0 layFlat hd finrank_euclideanSpace_fin p
  rwa [show (fun q => (0 : EuclideanSpace ℝ (Fin 3)) + layFlat q) = ⇑layFlat from
    funext fun q => zero_add _, zero_add] at h

/-- A circle of radius two in the horizontal plane. -/
def twistedCirclePoint (t : ℝ) : EuclideanSpace ℝ (Fin 3) := !₂[2 * cn t, 2 * sn t, 0]

/-- A framing of the horizontal circle that turns once. -/
def twistedCircleFrame (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[cn t * cn t, cn t * sn t, -sn t]

/-- The framing of the flattened kink deformed to the normal one. -/
lemma isSpaceKnot_flat {u : ℝ} (h₁ : u ≤ 1) :
    IsSpaceKnot twistedCirclePoint
      fun t => (1 - u) • !₂[(2 : ℝ), 0, -sn t] + u • twistedCircleFrame t := by
  have hsm : ContDiff ℝ ∞ twistedCirclePoint := contDiff_euclidean.2 fun j => by
    have := contDiff_sn; have := contDiff_cn
    fin_cases j <;> simp [twistedCirclePoint] <;> fun_prop
  refine ⟨hsm, contDiff_euclidean.2 fun j => ?_,
    fun t => ⟨by simp [twistedCirclePoint, sn_add_one, cn_add_one],
      by simp [twistedCircleFrame, sn_add_one, cn_add_one]⟩, fun s t e => ?_, fun t => ?_⟩
  · have := contDiff_sn; have := contDiff_cn
    fin_cases j <;> simp [twistedCircleFrame] <;> fun_prop
  · have e0 := congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 0) e
    have e1 := congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 1) e
    simp [twistedCirclePoint] at e0 e1
    exact exists_eq_add_int e1 e0
  · have hd : HasDerivAt twistedCirclePoint
        !₂[2 * -(2 * π * sn t), 2 * (2 * π * cn t), 0] t := by
      refine hasDerivAt_iff_hasFDerivAt.2 (hasFDerivWithinAt_univ.1
        (hasFDerivWithinAt_euclidean.2 fun i => hasFDerivWithinAt_univ.2 ?_))
      fin_cases i
      · exact ((hasDerivAt_cn t).const_mul 2).hasFDerivAt.congr_fderiv (by ext; simp)
      · exact ((hasDerivAt_sn t).const_mul 2).hasFDerivAt.congr_fderiv (by ext; simp)
      · exact (hasDerivAt_const t (0 : ℝ)).hasFDerivAt.congr_fderiv (by ext; simp)
    rw [hd.deriv]
    have hsq := sn_sq_add_cn_sq t
    by_cases hc : cn t = 0
    · refine linearIndependent_pair_of_minor 0 2 ?_
      rw [hc] at hsq
      have hs : sn t ≠ 0 := fun h => by rw [h] at hsq; norm_num at hsq
      simp [twistedCircleFrame, hc]
      exact ⟨hs, fun h => hs (by linarith)⟩
    · refine linearIndependent_pair_of_minor 0 1 ?_
      simp [twistedCircleFrame]
      intro h
      have h' : (2 * (2 * π) * cn t) * ((1 - u) * 2 + u) = 0 := by
        linear_combination -h - 4 * π * u * cn t * hsq
      rcases mul_eq_zero.1 h' with h'' | h''
      · exact hc ((mul_eq_zero.1 h'').resolve_left (by positivity))
      · linarith

/-- The horizontal circle with the turning framing is a framed knot. -/
lemma isSpaceKnot_twistedCircle : IsSpaceKnot twistedCirclePoint twistedCircleFrame := by
  have h := isSpaceKnot_flat (u := 1) le_rfl
  simp only [sub_self, zero_smul, one_smul, zero_add] at h
  exact h

/-- The circle with one positive twist has the class of the kink. -/
theorem mk_twistedCircle {R : Type*} [CommRing R] (A : Rˣ) :
    SkeinModule.mk (standardOrientation 3) R A (spaceKnot isSpaceKnot_twistedCircle) =
      ((A : R) ^ 3 * ((A : R) ^ 2 + (↑A⁻¹ : R) ^ 2)) •
        SkeinModule.mk (standardOrientation 3) R A (FramedLink.emptyLink _ _) := by
  have hf : ContMDiff (𝓡 3) (𝓡 3) ∞ layFlat := layFlat.contDiff.contMDiff
  have ho := isPositiveEmbedding_layFlat.isOrientationPreserving
  have h1 : kink.IsIsotopic (spaceKnot (isSpaceKnot_lifted (σ := 1) zero_le_one le_rfl)) := by
    have hk : kink = spaceKnot (isSpaceKnot_lifted (σ := 0) le_rfl zero_le_one) := by
      show (⟨1, _, _⟩ : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3))) = ⟨1, _, _⟩
      congr 1
      funext i t
      have e : pt (ucoord t) (wcoord t) (zcoord t) =
          pt (oneU 0 t) (wcoord t) (liftedZ 0 t) := by
        congr 1
        · simp [oneU]
        · simp [liftedZ]
      show spaceFramedPoint (pt (ucoord t) (wcoord t) (zcoord t)) (EuclideanSpace.single 2 1) =
        spaceFramedPoint _ _
      rw [e, pt_zero_zero_one]
    rw [hk]
    exact isIsotopic_spaceKnot
      (fun x => pt (oneU x.1 x.2) (wcoord x.2) (liftedZ x.1 x.2)) (fun _ => pt 0 0 1)
      (contDiff_pt contDiff_oneU (contDiff_wcoord.comp contDiff_snd) contDiff_liftedZ)
      contDiff_const (fun u hu => isSpaceKnot_lifted hu.1 hu.2) (fun t => ⟨rfl, rfl⟩)
      fun t => ⟨rfl, rfl⟩
  have h2 : (spaceKnot (isSpaceKnot_lifted (σ := 1) zero_le_one le_rfl)).IsIsotopic
      (spaceKnot (isSpaceKnot_opened (σ := 1) le_rfl)) :=
    isIsotopic_spaceKnot (fun x => pt (4 * sn x.2) ((1 - x.1) * wcoord x.2) (cn x.2))
      (fun x => pt 0 (-(x.1 * sn x.2)) 1)
      (contDiff_pt (contDiff_const.mul (contDiff_sn.comp contDiff_snd))
        ((contDiff_const.sub contDiff_fst).mul (contDiff_wcoord.comp contDiff_snd))
        (contDiff_cn.comp contDiff_snd))
      (contDiff_pt contDiff_const (contDiff_fst.mul (contDiff_sn.comp contDiff_snd)).neg
        contDiff_const)
      (fun u hu => isSpaceKnot_opened hu.2) (fun t => ⟨by simp [oneU, liftedZ], by simp⟩)
      fun t => ⟨rfl, rfl⟩
  have hsn : ContDiff ℝ ∞ fun x : ℝ × ℝ => sn x.2 := contDiff_sn.comp contDiff_snd
  have hcn : ContDiff ℝ ∞ fun x : ℝ × ℝ => cn x.2 := contDiff_cn.comp contDiff_snd
  have hflat : ((spaceKnot (isSpaceKnot_opened (σ := 1) le_rfl)).map hf
      layFlat.injective ho.injective_mfderiv) =
        spaceKnot (isSpaceKnot_flat (u := 0) zero_le_one) := by
    show (⟨1, _, _⟩ : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3))) = ⟨1, _, _⟩
    congr 1
    funext i t
    refine Bundle.TotalSpace.ext ?_ (heq_of_eq ?_)
    · show layFlat (pt (4 * sn t) ((1 - 1) * wcoord t) (cn t)) = twistedCirclePoint t
      rw [layFlat_pt]
      ext k; fin_cases k <;> simp [twistedCirclePoint]; ring
    · show mfderiv (𝓡 3) (𝓡 3) layFlat _ (pt 0 (-(1 * sn t)) 1) = _
      rw [mfderiv_eq_fderiv, layFlat.fderiv]
      show layFlat (pt 0 (-(1 * sn t)) 1) =
        (1 - (0 : ℝ)) • !₂[(2 : ℝ), 0, -sn t] + (0 : ℝ) • twistedCircleFrame t
      rw [layFlat_pt]
      ext k; fin_cases k <;> simp
  have h3 : ((spaceKnot (isSpaceKnot_opened (σ := 1) le_rfl)).map hf
      layFlat.injective ho.injective_mfderiv).IsIsotopic (spaceKnot isSpaceKnot_twistedCircle) := by
    rw [hflat]
    refine isIsotopic_spaceKnot (fun x => twistedCirclePoint x.2)
      (fun x => (1 - x.1) • !₂[(2 : ℝ), 0, -sn x.2] + x.1 • twistedCircleFrame x.2) ?_ ?_
      (fun u hu => isSpaceKnot_flat hu.2) (fun t => ⟨rfl, rfl⟩) fun t => ⟨rfl, by simp⟩ <;>
    · refine contDiff_euclidean.2 fun j => ?_
      fin_cases j <;> simp [twistedCirclePoint, twistedCircleFrame] <;> fun_prop
  rw [← SkeinModule.mk_eq_mk_of_isIsotopic h3,
    ← SkeinModule.map_mk (R := R) (A := A) hf layFlat.injective ho,
    ← SkeinModule.mk_eq_mk_of_isIsotopic h2, ← SkeinModule.mk_eq_mk_of_isIsotopic h1,
    mk_closedKink, map_smul, SkeinModule.map_mk (R := R) (A := A) hf layFlat.injective ho]
  congr 1
  exact SkeinModule.mk_eq_mk_of_isIsotopic
    (FramedLink.isIsotopic_of_band_eq (Equiv.refl _) fun i => i.elim0)

end Canon.Skein.Closure

end
