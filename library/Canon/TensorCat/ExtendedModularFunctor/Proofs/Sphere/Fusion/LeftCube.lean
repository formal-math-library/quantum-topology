/-
The map of the cube over the left ball in a fusion.
-/
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Handle.Absorption
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Sphere.Fusion.ConeMap
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Sphere.Fusion.Heights
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Sphere.Fusion.Shape

/-!
# The left ball of a fusion in the cube

The disc about the place `3 / 4` is squashed and spread over the ellipse, the core is magnified
and pushed down to the seam along the stretched collar.  Nothing moves far from the ellipse along
the row, and below the height `223 / 400` only the first coordinate is scaled.

## Main definitions

* `BordismPresentation.ModularFunctor.FusionShape.leftCube δ`.

## Main results

* `BordismPresentation.ModularFunctor.FusionShape.image_leftCube`: the image of the slice of
  heights `(0, 1]` is the part below the graph of the seam.
-/

open scoped ContDiff Topology
open Set Filter Function RibbonGraphB

noncomputable section

namespace BordismPresentation.ModularFunctor

namespace FusionShape

variable (σ : FusionShape)

/-- The progress of the left map from `223 / 400` to `14 / 25`. -/
def leftStep (z : ℝ) : ℝ :=
  smoothStep (223 / 400) (14 / 25) z

theorem leftStep_of_le {z : ℝ} (h : z ≤ 223 / 400) : leftStep z = 0 :=
  smoothStep_of_le (by norm_num) h

theorem leftStep_of_ge {z : ℝ} (h : 14 / 25 ≤ z) : leftStep z = 1 :=
  smoothStep_of_ge (by norm_num) h

theorem contDiff_leftStep : ContDiff ℝ ∞ leftStep :=
  contDiff_smoothStep _ _

theorem leftStep_mem (z : ℝ) : leftStep z ∈ Icc (0 : ℝ) 1 :=
  ⟨smoothStep_nonneg _ _ _, smoothStep_le_one _ _ _⟩

/-- One within `1 / 6` of the plane of the row, zero beyond `1 / 4`. -/
def rowWindow (x : ℝ) : ℝ :=
  1 - smoothStep (1 / 36) (1 / 16) ((x - 1 / 2) ^ 2)

theorem rowWindow_mem (x : ℝ) : rowWindow x ∈ Icc (0 : ℝ) 1 :=
  ⟨by rw [rowWindow]; linarith [smoothStep_le_one (1 / 36) (1 / 16) ((x - 1 / 2) ^ 2)],
    by rw [rowWindow]; linarith [smoothStep_nonneg (1 / 36) (1 / 16) ((x - 1 / 2) ^ 2)]⟩

theorem rowWindow_of_near {x : ℝ} (h : |x - 1 / 2| ≤ 1 / 6) : rowWindow x = 1 := by
  rw [rowWindow, smoothStep_of_le (by norm_num)
    (by nlinarith [abs_nonneg (x - 1 / 2), sq_abs (x - 1 / 2)]), sub_zero]

theorem rowWindow_of_far {x : ℝ} (h : 1 / 4 ≤ |x - 1 / 2|) : rowWindow x = 0 := by
  rw [rowWindow, smoothStep_of_ge (by norm_num) (by nlinarith [sq_abs (x - 1 / 2)]), sub_self]

theorem contDiff_rowWindow : ContDiff ℝ ∞ rowWindow :=
  contDiff_const.sub ((contDiff_smoothStep _ _).comp ((contDiff_id.sub contDiff_const).pow 2))

/-- The half width to which the disc is spread. -/
def spreadWidth (p : ℝ × ℝ × ℝ) : ℝ :=
  σ.left + (σ.wE - σ.left) * (leftStep p.2.2 * rowWindow p.1)

theorem contDiff_spreadWidth : ContDiff ℝ ∞ σ.spreadWidth :=
  contDiff_const.add (contDiff_const.mul ((contDiff_leftStep.comp contDiff_snd.snd).mul
    (contDiff_rowWindow.comp contDiff_fst)))

theorem left_lt_wE : σ.left < σ.wE :=
  lt_of_le_of_lt σ.left_mem.2 (lt_trans (by norm_num) σ.wE_mem.1)

theorem spreadWidth_mem (p : ℝ × ℝ × ℝ) : σ.spreadWidth p ∈ Icc σ.left σ.wE := by
  have h1 := leftStep_mem p.2.2
  have h2 := rowWindow_mem p.1
  have h := σ.left_lt_wE
  constructor <;> simp only [spreadWidth]
  · nlinarith [mul_nonneg h1.1 h2.1]
  · nlinarith [mul_le_one₀ h1.2 h2.1 h2.2]

/-- The spreading of the disc along the row. -/
def spreadMap (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (p.1, 3 / 4 + kink σ.left (σ.spreadWidth p) (1 / 4) (p.2.1 - 3 / 4), p.2.2)

theorem left_lt_quarter : σ.left < 1 / 4 :=
  lt_of_le_of_lt σ.left_mem.2 (by norm_num)

theorem continuous_spreadMap : Continuous σ.spreadMap :=
  continuous_fst.prodMk ((continuous_const.add (continuous_const.kink
    σ.contDiff_spreadWidth.continuous
    ((continuous_fst.comp continuous_snd).sub continuous_const) (fun _ => σ.left_mem.1)
    fun _ => σ.left_lt_quarter)).prodMk (continuous_snd.comp continuous_snd))

theorem bijective_spreadMap : Bijective σ.spreadMap := by
  have hw : ∀ p, 0 < σ.spreadWidth p ∧ σ.spreadWidth p < 1 / 4 := fun p =>
    ⟨σ.left_mem.1.trans_le (σ.spreadWidth_mem p).1,
      lt_of_le_of_lt (σ.spreadWidth_mem p).2 σ.wE_mem.2⟩
  refine bijective_iff_has_inverse.2 ⟨fun p =>
    (p.1, 3 / 4 + kink (σ.spreadWidth p) σ.left (1 / 4) (p.2.1 - 3 / 4), p.2.2),
    fun p => ?_, fun p => ?_⟩
  · have e : σ.spreadWidth (σ.spreadMap p) = σ.spreadWidth p := rfl
    simp only [e]
    simp only [spreadMap, add_sub_cancel_left]
    rw [kink_kink σ.left_mem.1 (hw p).1 σ.left_lt_quarter (hw p).2]
    simp
  · simp only [spreadMap, add_sub_cancel_left]
    rw [show ∀ y, σ.spreadWidth (p.1, y, p.2.2) = σ.spreadWidth p from fun _ => rfl,
      kink_kink (hw p).1 σ.left_mem.1 (hw p).2 σ.left_lt_quarter]
    simp

theorem spreadMap_of_far {p : ℝ × ℝ × ℝ}
    (h : 1 / 4 ≤ |p.2.1 - 3 / 4| ∨ 1 / 4 ≤ |p.1 - 1 / 2| ∨ p.2.2 ≤ 223 / 400) :
    σ.spreadMap p = p := by
  rcases h with h | h | h
  · rw [spreadMap, kink_of_ge (by rwa [Real.norm_eq_abs])]
    simp
  · rw [spreadMap, spreadWidth, rowWindow_of_far h, mul_zero, mul_zero, add_zero,
      kink_self σ.left_mem.1.ne']
    simp
  · rw [spreadMap, spreadWidth, leftStep_of_le h, zero_mul, mul_zero, add_zero,
      kink_self σ.left_mem.1.ne']
    simp

/-- The factor of magnification over the left ball. -/
def leftFactor (z : ℝ) : ℝ :=
  1 + (8 / σ.wE - 1) * leftStep z

theorem one_le_eight_div : 1 ≤ 8 / σ.wE := by
  rw [one_le_div σ.wE_pos]
  linarith [σ.wE_mem.2]

theorem leftFactor_mem (z : ℝ) : σ.leftFactor z ∈ Icc (1 : ℝ) (8 / σ.wE) := by
  have h := leftStep_mem z
  have := σ.one_le_eight_div
  constructor <;> simp only [leftFactor] <;> nlinarith [h.1, h.2]

theorem contDiff_leftFactor : ContDiff ℝ ∞ σ.leftFactor :=
  contDiff_const.add (contDiff_const.mul contDiff_leftStep)

variable (δ : ℝ)

/-- The change of the height: down to the seam over the core, none outside the ellipse. -/
def pushDown (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (p.1, p.2.1, (1 - σ.rim ‖σ.ell p‖) * seamHeight (topShift δ p.2.2) + σ.rim ‖σ.ell p‖ * p.2.2)

theorem continuous_pushDown : Continuous (σ.pushDown δ) :=
  continuous_fst.prodMk ((continuous_fst.comp continuous_snd).prodMk
    (((continuous_const.sub (σ.continuous_rim.comp σ.continuous_ell.norm)).mul
      (contDiff_seamHeight.continuous.comp
        (contDiff_shiftUp.continuous.comp (continuous_snd.comp continuous_snd)))).add
      ((σ.continuous_rim.comp σ.continuous_ell.norm).mul (continuous_snd.comp continuous_snd))))

variable {δ}

theorem pushDown_of_low (hδ : 0 < δ) (hδ' : δ ≤ 1 / 4) {p : ℝ × ℝ × ℝ} (h : p.2.2 ≤ 223 / 400) :
    σ.pushDown δ p = p := by
  have e : topShift δ p.2.2 = p.2.2 := topShift_of_le hδ (by linarith)
  simp only [pushDown, e, seamHeight_of_le h]
  refine Prod.ext rfl (Prod.ext rfl ?_)
  show _ = p.2.2
  ring

theorem pushDown_of_ge {p : ℝ × ℝ × ℝ} (h : 1 ≤ ‖σ.ell p‖) : σ.pushDown δ p = p := by
  simp [pushDown, σ.rim_of_ge h]

theorem strictMono_pushHeight (hδ : 0 < δ) (r : ℝ) :
    StrictMono fun z => (1 - σ.rim r) * seamHeight (topShift δ z) + σ.rim r * z := by
  intro a b hab
  obtain ⟨h0, h1⟩ := σ.rim_mem r
  have hs := strictMono_seamHeight (strictMono_topShift hδ hab)
  rcases h0.eq_or_lt with h | h
  · simpa [← h] using hs
  · nlinarith [mul_lt_mul_of_pos_left hab h, mul_le_mul_of_nonneg_left hs.le (sub_nonneg.2 h1)]

theorem injective_pushDown (hδ : 0 < δ) : Injective (σ.pushDown δ) := by
  intro p q h
  simp only [pushDown, Prod.mk.injEq] at h
  obtain ⟨hx, hy, hz⟩ := h
  have e : σ.ell p = σ.ell q := by simp [ell, hx, hy]
  rw [e] at hz
  exact Prod.ext hx (Prod.ext hy ((σ.strictMono_pushHeight hδ _).injective hz))

theorem image_pushDown (hδ : 0 < δ) (hδ' : δ ≤ 1 / 4) :
    σ.pushDown δ '' cubeSlice = {p | 0 < p.2.2 ∧ p.2.2 ≤ σ.seamGraph ‖σ.ell p‖} := by
  have h0 : ∀ r, (1 - σ.rim r) * seamHeight (topShift δ 0) + σ.rim r * 0 = 0 := fun r => by
    rw [topShift_of_le hδ (by linarith), seamHeight_of_le (by norm_num)]
    ring
  have h1 : ∀ r, (1 - σ.rim r) * seamHeight
      (topShift δ 1) + σ.rim r * 1 = σ.seamGraph r := fun r => by
    rw [topShift_one hδ, seamHeight_two, seamGraph]
    ring
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨p, ⟨hp, hp'⟩, rfl⟩
    refine ⟨?_, ?_⟩
    · refine lt_of_eq_of_lt (h0 ‖σ.ell p‖).symm ?_
      exact σ.strictMono_pushHeight hδ _ hp
    · refine le_of_le_of_eq ((σ.strictMono_pushHeight hδ ‖σ.ell p‖).monotone hp') ?_
      exact (h1 _).trans (by simp [pushDown, ell])
  · rintro p ⟨hp, hp'⟩
    set r := ‖σ.ell p‖
    obtain ⟨t, ht, e⟩ := intermediate_value_Icc zero_le_one
      (show ContinuousOn
        (fun z => (1 - σ.rim r) * seamHeight (topShift δ z) + σ.rim r * z) (Icc 0 1)
        from ((continuous_const.mul (contDiff_seamHeight.continuous.comp
          contDiff_shiftUp.continuous)).add (continuous_const.mul continuous_id)).continuousOn)
      (show p.2.2 ∈ Icc _ _ from ⟨(h0 r).trans_le hp.le, hp'.trans_eq (h1 r).symm⟩)
    have ht0 : 0 < t := ht.1.lt_of_ne fun h => by
      rw [← h] at e
      linarith [h0 r]
    refine ⟨(p.1, p.2.1, t), ⟨ht0, ht.2⟩, Prod.ext rfl (Prod.ext rfl ?_)⟩
    exact e

/-- **The map of the cube over the left ball.** -/
def leftCube (δ : ℝ) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  σ.pushDown δ (σ.magnify σ.leftFactor (σ.spreadMap (squashMap (3 / 4) p)))

theorem continuous_leftCube : Continuous (σ.leftCube δ) :=
  (σ.continuous_pushDown δ).comp ((σ.continuous_magnify
    σ.contDiff_leftFactor.continuous).comp
      (σ.continuous_spreadMap.comp (continuous_squashMap _)))

theorem injective_leftCube (hδ : 0 < δ) : Injective (σ.leftCube δ) :=
  (σ.injective_pushDown hδ).comp ((σ.bijective_magnify σ.leftFactor_mem).injective.comp
    (σ.bijective_spreadMap.injective.comp (bijective_squashMap _).injective))

/-- **The image** of the left ball lies below the graph of the seam. -/
theorem image_leftCube (hδ : 0 < δ) (hδ' : δ ≤ 1 / 4) :
    σ.leftCube δ '' cubeSlice = {p | 0 < p.2.2 ∧ p.2.2 ≤ σ.seamGraph ‖σ.ell p‖} := by
  have hs : ∀ {g : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}, Bijective g → (∀ p, (g p).2.2 = p.2.2) →
      g '' cubeSlice = cubeSlice := fun {g} hg hh => by
    refine Subset.antisymm ?_ fun p hp => ?_
    · rintro _ ⟨p, hp, rfl⟩
      simpa [cubeSlice, hh] using hp
    · obtain ⟨q, rfl⟩ := hg.surjective p
      exact ⟨q, by simpa [cubeSlice, hh] using hp, rfl⟩
  rw [show σ.leftCube δ =
      σ.pushDown δ ∘ σ.magnify σ.leftFactor ∘ σ.spreadMap ∘ squashMap (3 / 4) from rfl,
    image_comp, image_comp, image_comp, hs (bijective_squashMap _) fun _ => rfl,
    hs σ.bijective_spreadMap fun _ => rfl,
    hs (σ.bijective_magnify σ.leftFactor_mem) fun _ => rfl, σ.image_pushDown hδ hδ']

/-- Far from the ellipse along the row nothing moves. -/
theorem leftCube_of_far {p : ℝ × ℝ × ℝ} (h : 1 / 4 ≤ |p.2.1 - 3 / 4|) : σ.leftCube δ p = p := by
  have he : 1 ≤ ‖σ.ell p‖ := σ.one_le_norm_ell (Or.inl (σ.wE_mem.2.le.trans h))
  rw [leftCube, squashMap_of_far (Or.inl (le_trans (by norm_num) h)),
    σ.spreadMap_of_far (Or.inl h), σ.magnify_of_ge (σ.core_mem.2.le.trans he), σ.pushDown_of_ge he]

/-- Far across the row nothing moves either. -/
theorem leftCube_of_outside {p : ℝ × ℝ × ℝ}
    (h : 3 ≤ |p.1 - 1 / 2| + |p.2.1 - 1 / 2|) : σ.leftCube δ p = p := by
  rcases le_or_gt 2 |p.1 - 1 / 2| with hx | hx
  · have he : 1 ≤ ‖σ.ell p‖ := σ.one_le_norm_ell (Or.inr (le_trans (by norm_num) hx))
    rw [leftCube, squashMap_of_far (Or.inr hx),
      σ.spreadMap_of_far (Or.inr (Or.inl (le_trans (by norm_num) hx))),
      σ.magnify_of_ge (σ.core_mem.2.le.trans he), σ.pushDown_of_ge he]
  · refine σ.leftCube_of_far ?_
    have : |p.2.1 - 1 / 2| ≤ |p.2.1 - 3 / 4| + 1 / 4 := by
      refine le_trans (le_of_eq (congrArg abs ?_)) ((abs_add_le _ _).trans_eq
        (congrArg _ (abs_of_nonneg (show (0 : ℝ) ≤ 1 / 4 by norm_num))))
      ring
    linarith

/-- Up to `223 / 400` only the squashing is left. -/
theorem leftCube_of_low (hδ : 0 < δ) (hδ' : δ ≤ 1 / 4) {p : ℝ × ℝ × ℝ} (h : p.2.2 ≤ 223 / 400) :
    σ.leftCube δ p = squashMap (3 / 4) p := by
  have hz : (squashMap (3 / 4) p).2.2 = p.2.2 := rfl
  rw [leftCube, σ.spreadMap_of_far (Or.inr (Or.inr (hz.trans_le h))),
    σ.magnify_of_one (by rw [leftFactor, hz, leftStep_of_le h, mul_zero, add_zero]),
    σ.pushDown_of_low hδ hδ' (hz.trans_le h)]

/-- The left map keeps the sides of the plane of the row. -/
theorem leftCube_side (p : ℝ × ℝ × ℝ) :
    ∃ c > (0 : ℝ), (σ.leftCube δ p).1 - 1 / 2 = c * (p.1 - 1 / 2) := by
  obtain ⟨c₁, hc₁, e₁⟩ := squashMap_side (3 / 4) p
  obtain ⟨c₂, hc₂, e₂⟩ := σ.magnify_side σ.leftFactor_mem (σ.spreadMap (squashMap (3 / 4) p))
  exact ⟨c₂ * c₁, mul_pos hc₂ hc₁, e₂.trans (by
    rw [show (σ.spreadMap (squashMap (3 / 4) p)).1 = (squashMap (3 / 4) p).1 from rfl, e₁,
      mul_assoc])⟩

/-- **Near the axis of the disc** the left map is linear in the disc and runs along the profile of
heights: this is the coordinate of the arc. -/
theorem leftCube_core {p : ℝ × ℝ × ℝ} (hy : |p.2.1 - 3 / 4| ≤ σ.left) (hx : |p.1 - 1 / 2| ≤ 1)
    (hr : ‖σ.ell (σ.spreadMap (squashMap (3 / 4) p))‖ ≤ 1 / 60) :
    σ.leftCube δ p = (1 / 2 + σ.leftFactor p.2.2 * (p.1 - 1 / 2) / 8,
      3 / 4 + σ.leftFactor p.2.2 *
        (σ.spreadWidth (squashMap (3 / 4) p) / σ.left * (p.2.1 - 3 / 4)),
      seamHeight (topShift δ p.2.2)) := by
  have hsq : squashMap (3 / 4) p = (1 / 2 + 1 / 8 * (p.1 - 1 / 2), p.2) := by
    rw [squashMap_of_abs_le hx, squashFactor_of_near (hy.trans σ.left_mem.2)]
  have hsp : σ.spreadMap (squashMap (3 / 4) p) = (1 / 2 + 1 / 8 * (p.1 - 1 / 2),
      3 / 4 + σ.spreadWidth (squashMap (3 / 4) p) / σ.left * (p.2.1 - 3 / 4), p.2.2) := by
    rw [hsq, spreadMap, kink_of_le σ.left_mem.1 σ.left_lt_quarter (by rwa [Real.norm_eq_abs]),
      smul_eq_mul]
  rw [leftCube, σ.magnify_of_le hr, pushDown, σ.ell_ellPoint]
  have hk : ‖σ.leftFactor (σ.spreadMap (squashMap (3 / 4) p)).2.2 •
      σ.ell (σ.spreadMap (squashMap (3 / 4) p))‖ ≤ σ.core := by
    rw [norm_smul, Real.norm_of_nonneg (by linarith [(σ.leftFactor_mem
      (σ.spreadMap (squashMap (3 / 4) p)).2.2).1])]
    refine le_trans ?_
      (σ.mul_lt_core (σ.leftFactor_mem (σ.spreadMap (squashMap (3 / 4) p)).2.2)).le
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right hr (by linarith [(σ.leftFactor_mem
      (σ.spreadMap (squashMap (3 / 4) p)).2.2).1])
  rw [σ.rim_of_le hk, hsp]
  simp only [ellPoint, ell, Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> dsimp only
  · ring
  · field_simp [σ.wE_pos.ne', σ.left_mem.1.ne']
    ring
  · ring

/-- **The disc** goes linearly to the ellipse and on to the graph of the seam. -/
theorem leftCube_disc (hδ : 0 < δ) {w : ℂ} (hw : ‖w‖ ≤ 1) :
    σ.leftCube δ (1 / 2 - w.im, 3 / 4 + σ.left * w.re, 1) =
      σ.ellPoint (kink (1 / 60) (1 / 60 * (8 / σ.wE)) σ.core w) (σ.seamGraph ‖w‖) := by
  set p : ℝ × ℝ × ℝ := (1 / 2 - w.im, 3 / 4 + σ.left * w.re, 1) with hp
  have hy : |p.2.1 - 3 / 4| ≤ σ.left := by
    simp only [hp, add_sub_cancel_left, abs_mul, abs_of_pos σ.left_mem.1]
    exact mul_le_of_le_one_right σ.left_mem.1.le ((Complex.abs_re_le_norm w).trans hw)
  have hx : |p.1 - 1 / 2| ≤ 1 := by
    simp only [hp, sub_sub_cancel_left, abs_neg]
    exact (Complex.abs_im_le_norm w).trans hw
  have hsq : squashMap (3 / 4) p = (1 / 2 - w.im / 8, 3 / 4 + σ.left * w.re, 1) := by
    rw [squashMap_of_abs_le hx, squashFactor_of_near (hy.trans σ.left_mem.2)]
    refine Prod.ext ?_ rfl
    simp [hp]
    ring
  have hwin : rowWindow (1 / 2 - w.im / 8) = 1 := rowWindow_of_near (by
    rw [sub_sub_cancel_left, abs_neg, abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 8)]
    linarith [(Complex.abs_im_le_norm w).trans hw])
  have hsp : σ.spreadMap (squashMap (3 / 4) p) = σ.ellPoint w 1 := by
    have hwid : σ.spreadWidth (1 / 2 - w.im / 8, 3 / 4 + σ.left * w.re, 1) = σ.wE := by
      simp only [spreadWidth]
      rw [leftStep_of_ge (by norm_num), hwin]
      ring
    rw [hsq, spreadMap, hwid, add_sub_cancel_left,
      kink_of_le σ.left_mem.1 σ.left_lt_quarter (by
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos σ.left_mem.1]
        exact mul_le_of_le_one_right σ.left_mem.1.le ((Complex.abs_re_le_norm w).trans hw)),
      smul_eq_mul, ← mul_assoc, div_mul_cancel₀ _ σ.left_mem.1.ne']
    rfl
  have hk : σ.leftFactor 1 = 8 / σ.wE := by
    rw [leftFactor, leftStep_of_ge (by norm_num)]
    ring
  rw [leftCube, hsp, pushDown, σ.rim_ell_magnify σ.leftFactor_mem, σ.ell_ellPoint]
  simp only [magnify, σ.ell_ellPoint]
  rw [show (σ.ellPoint w 1).2.2 = 1 from rfl, hk,
    show ∀ u, (σ.ellPoint u 1).2.2 = 1 from fun _ => rfl, topShift_one hδ, seamHeight_two]
  refine Prod.ext rfl (Prod.ext rfl ?_)
  simp [ellPoint, seamGraph]
  ring

end FusionShape

end BordismPresentation.ModularFunctor

end
