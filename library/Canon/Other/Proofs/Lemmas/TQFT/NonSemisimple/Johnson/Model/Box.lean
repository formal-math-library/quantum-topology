import Canon.Other.Proofs.Lemmas.Manifold.Punctured.Sum
import Canon.Other.Proofs.Lemmas.Manifold.LocalDiffeomorph
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Johnson.Model.Spots

/-!
# The box across the top sheet round some point legs

A copy of space round the place where neighbouring point legs rise through the top sheet of the
model: its first coordinate is across the sheet, the second along the row of the legs and the
third along the height, and the lines of the first coordinate over the middle axis are legs.

## Main definitions

* `Canon.JohnsonModel.boxMap`

## Main results

* `Canon.JohnsonModel.boxMap_chart`: it is an injective positive chart.
* `Canon.JohnsonModel.sign_spaceLevel_boxMap`: the sign of the level is that of the first
  coordinate.
* `Canon.JohnsonModel.boxMap_axis`: lines over the middle axis are legs.
-/

noncomputable section

open Real Set Function
open scoped Manifold ContDiff

namespace Canon.JohnsonModel

open HandlebodyProfile (edge edge_pos)
open StandardSurface (Space holeAbscissa)

/-- The line squashed into the interval of radius one, `1/2` going to `2/3`. -/
def boxSpan (t : ℝ) : ℝ := t / √(5 / 16 + t ^ 2)

/-- The line squashed into the interval of radius `3/40`. -/
def boxRise (t : ℝ) : ℝ := 3 / 40 * (t / √(1 + t ^ 2))

/-- The box round the legs about the abscissa `mid`, with `w` between neighbouring legs. -/
def boxMap (mid w : ℝ) (y : Space) : Space :=
  !₂[mid + 3 / 2 * w * boxSpan (y 1), 3 / 10 + boxRise (y 0) + boxRise (y 2),
    Layout.lift (3 / 10 + boxRise (y 0))]

lemma boxSpan_half : boxSpan (1 / 2) = 2 / 3 := by
  rw [boxSpan, show (5 / 16 + (1 / 2 : ℝ) ^ 2) = (3 / 4) ^ 2 by norm_num,
    sqrt_sq (by norm_num)]
  norm_num

lemma boxSpan_neg (t : ℝ) : boxSpan (-t) = -boxSpan t := by simp [boxSpan, neg_div]

/-- A quotient `t / √(c + t²)` is odd, increasing and less than one in size. -/
lemma ratio_facts {c : ℝ} (hc : 0 < c) (t : ℝ) :
    |t / √(c + t ^ 2)| < 1 ∧
      HasDerivAt (fun s => s / √(c + s ^ 2)) (c / (√(c + t ^ 2) * (c + t ^ 2))) t := by
  have hp : 0 < c + t ^ 2 := by positivity
  have hs := Real.sqrt_pos.2 hp
  constructor
  · rw [abs_div, abs_of_pos hs, div_lt_one hs, ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg t) (by linarith)
  · refine ((hasDerivAt_id t).div (((hasDerivAt_pow 2 t).const_add c).sqrt hp.ne')
    hs.ne').congr_deriv
      ?_
    have h2 : √(c + t ^ 2) ^ 2 = c + t ^ 2 := Real.sq_sqrt hp.le
    simp only [id, Nat.cast_ofNat]
    rw [h2]
    field_simp
    rw [h2]
    ring

lemma strictMono_ratio {c : ℝ} (hc : 0 < c) : StrictMono fun t : ℝ => t / √(c + t ^ 2) :=
  strictMono_of_hasDerivAt_pos (fun t => (ratio_facts hc t).2) fun t => by
    have : 0 < c + t ^ 2 := by positivity
    positivity

lemma strictMono_boxRise : StrictMono boxRise := fun _ _ h =>
  mul_lt_mul_of_pos_left (strictMono_ratio one_pos h) (by norm_num)

lemma strictMono_boxSpan : StrictMono boxSpan := strictMono_ratio (by norm_num)

lemma boxRise_mem (t : ℝ) : boxRise t ∈ Ioo (-(3 / 40) : ℝ) (3 / 40) := by
  obtain ⟨h1, h2⟩ := abs_lt.1 (ratio_facts one_pos t).1
  constructor <;> unfold boxRise <;> linarith

lemma boxSpan_mem (t : ℝ) : boxSpan t ∈ Ioo (-1 : ℝ) 1 :=
  abs_lt.1 (ratio_facts (by norm_num) t).1

/-- Where the box lies. -/
lemma boxMap_mem {mid w : ℝ} (hw : 0 < w) (y : Space) :
    boxMap mid w y 0 ∈ Ioo (mid - 3 / 2 * w) (mid + 3 / 2 * w) ∧
      boxMap mid w y 1 ∈ Ioo (3 / 20 : ℝ) (9 / 20) := by
  obtain ⟨a, b⟩ := boxSpan_mem (y 1)
  obtain ⟨c, d⟩ := boxRise_mem (y 0)
  obtain ⟨c', d'⟩ := boxRise_mem (y 2)
  simp only [boxMap, PiLp.toLp_apply, Matrix.cons_val]
  exact ⟨⟨by nlinarith, by nlinarith⟩, by linarith, by linarith⟩

lemma lift_lt_lift_iff {s t : ℝ} (hs : s ∈ Icc (1 / 10 : ℝ) (1 / 2))
    (ht : t ∈ Icc (1 / 10 : ℝ) (1 / 2)) : Layout.lift s < Layout.lift t ↔ s < t := by
  rw [Layout.lift, Layout.lift, mul_lt_mul_iff_right₀ Layout.depth_pos]
  exact (strictMonoOn_ramp (by norm_num)).lt_iff_lt hs ht

/-- The box is embedded. -/
lemma injective_boxMap {mid w : ℝ} (hw : 0 < w) : Injective (boxMap mid w) := fun y y' h => by
  have h0 := congrArg (fun q : Space => q 0) h
  have h1 := congrArg (fun q : Space => q 1) h
  have h2 := congrArg (fun q : Space => q 2) h
  simp only [boxMap, PiLp.toLp_apply, Matrix.cons_val] at h0 h1 h2
  have e1 : y 1 = y' 1 := strictMono_boxSpan.injective
    (mul_left_cancel₀ (by positivity : (3 / 2 * w) ≠ 0) (add_left_cancel h0))
  have hm : ∀ t, (3 / 10 + boxRise t) ∈ Icc (1 / 10 : ℝ) (1 / 2) := fun t =>
    ⟨by linarith [(boxRise_mem t).1], by linarith [(boxRise_mem t).2]⟩
  have e0 : y 0 = y' 0 := strictMono_boxRise.injective (by
    rcases lt_trichotomy (3 / 10 + boxRise (y 0)) (3 / 10 + boxRise (y' 0)) with e | e | e
    · exact absurd h2 ((lift_lt_lift_iff (hm _) (hm _)).2 e).ne
    · linarith
    · exact absurd h2 ((lift_lt_lift_iff (hm _) (hm _)).2 e).ne')
  have e2 : y 2 = y' 2 := strictMono_boxRise.injective (by rw [e0] at h1; linarith)
  ext i
  fin_cases i <;> assumption

lemma deriv_lift_pos {h : ℝ} (hh : h ∈ Ioo (1 / 10 : ℝ) (1 / 2)) :
    ∃ d, 0 < d ∧ HasDerivAt Layout.lift d h := by
  have hd := ((smoothTransition.contDiff (n := 1)).differentiable one_ne_zero
    ((h - 1 / 10) / (1 / 2 - 1 / 10))).hasDerivAt.comp h
      (((hasDerivAt_id h).sub_const (1 / 10 : ℝ)).div_const (1 / 2 - 1 / 10))
  refine ⟨_, ?_, hd.const_mul Layout.depth⟩
  exact mul_pos Layout.depth_pos (mul_pos (deriv_smoothTransition_pos
    (div_pos (by linarith [hh.1]) (by norm_num))
    ((div_lt_one (by norm_num)).2 (by linarith [hh.2]))) (by norm_num))

/-- The box is a positive chart. -/
theorem boxMap_chart {mid w : ℝ} (hw : 0 < w) :
    IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (boxMap mid w) ∧
      IsOrientationPreserving (standardOrientation 3) (standardOrientation 3) (boxMap mid w) := by
  have hs : ∀ c : ℝ, 0 < c → ContDiff ℝ ∞ fun t : ℝ => t / √(c + t ^ 2) := fun c hc =>
    contDiff_id.div ((contDiff_const.add (contDiff_id.pow 2)).sqrt fun t => by positivity)
      fun t => (Real.sqrt_pos.2 (by positivity)).ne'
  have hsm : ContDiff ℝ ∞ (boxMap mid w) := by
    have hr : ContDiff ℝ ∞ boxRise := contDiff_const.mul (hs 1 one_pos)
    have hspan : ContDiff ℝ ∞ boxSpan := hs (5 / 16) (by norm_num)
    refine contDiff_euclidean.2 fun i => ?_
    fin_cases i
    · exact contDiff_const.add (contDiff_const.mul (hspan.comp (by fun_prop)))
    · exact (contDiff_const.add (hr.comp (by fun_prop))).add (hr.comp (by fun_prop))
    · exact Layout.contDiff_lift.comp (contDiff_const.add (hr.comp (by fun_prop)))
  have key : ∀ y, ∃ D : Space →L[ℝ] Space,
      0 < LinearMap.det D.toLinearMap ∧ HasFDerivAt (boxMap mid w) D y := fun y => by
    obtain ⟨d, hd, hdl⟩ := deriv_lift_pos (h := 3 / 10 + boxRise (y 0))
      ⟨by linarith [(boxRise_mem (y 0)).1], by linarith [(boxRise_mem (y 0)).2]⟩
    set a := 3 / 2 * w * ((5 / 16) / (√(5 / 16 + y 1 ^ 2) * (5 / 16 + y 1 ^ 2)))
    set q : ℝ → ℝ := fun t => 3 / 40 * (1 / (√(1 + t ^ 2) * (1 + t ^ 2)))
    have hq : ∀ t, 0 < q t := fun t => by
      have : (0 : ℝ) < 1 + t ^ 2 := by positivity
      positivity
    have hp : ∀ i : Fin 3, HasFDerivAt (fun z : Space => z i)
        (EuclideanSpace.proj i : Space →L[ℝ] ℝ) y := fun i =>
      (EuclideanSpace.proj i : Space →L[ℝ] ℝ).hasFDerivAt
    have hr : ∀ t, HasDerivAt boxRise (q t) t := fun t =>
      (ratio_facts one_pos t).2.const_mul (3 / 40)
    let R : Fin 3 → Space →L[ℝ] ℝ :=
      ![a • EuclideanSpace.proj 1, q (y 0) • EuclideanSpace.proj 0 + q
        (y 2) • EuclideanSpace.proj 2,
        d • q (y 0) • EuclideanSpace.proj 0]
    refine ⟨(EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi R), ?_, ?_⟩
    · have ha : 0 < a := by positivity
      rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis,
        Matrix.det_fin_three]
      simp [LinearMap.toMatrix_apply, R]
      nlinarith [mul_pos ha (mul_pos hd (mul_pos (hq (y 0)) (hq (y 2))))]
    · rw [← hasFDerivWithinAt_univ, hasFDerivWithinAt_piLp]
      intro i
      refine HasFDerivAt.hasFDerivWithinAt ?_
      fin_cases i
      · refine (((ratio_facts (by norm_num) (y 1)).2.comp_hasFDerivAt y (hp 1)).const_mul
          (3 / 2 * w)).const_add mid |>.congr_fderiv ?_
        ext v
        simp [R, a]
        ring
      · refine ((((hr (y 0)).comp_hasFDerivAt y (hp 0)).const_add (3 / 10)).add
          ((hr (y 2)).comp_hasFDerivAt y (hp 2))).congr_fderiv ?_
        ext v
        simp [R]
      · refine (hdl.comp_hasFDerivAt y
          (((hr (y 0)).comp_hasFDerivAt y (hp 0)).const_add (3 / 10))).congr_fderiv ?_
        ext v
        simp [R]
  refine ⟨fun y => isLocalDiffeomorphAt_of_injOn isOpen_univ hsm.contMDiff.contMDiffOn
    (injective_boxMap hw).injOn (fun z _ => ?_) (mem_univ y), fun y => ?_⟩
  · obtain ⟨D, hD, hz⟩ := key z
    rw [mfderiv_eq_fderiv, hz.fderiv]
    exact (Module.End.isUnit_iff (D.toLinearMap : Space →ₗ[ℝ] Space)).1
      ((LinearMap.isUnit_iff_isUnit_det _).2 hD.ne'.isUnit)
  · obtain ⟨D, hD, hz⟩ := key y
    exact PuncturedSum.preservesOrientationAt_of_hasFDerivAt 2 hz hD

/-- Inside the rim and away from the holes the sign of the level is that of the first coordinate. -/
theorem sign_spaceLevel_boxMap {g : ℕ} (hg : 0 < g) {mid w : ℝ} (hw : 0 < w)
    (hlo : -(1 / 2) ≤ mid - 3 / 2 * w) (hhi : mid + 3 / 2 * w ≤ 1) (y : Space) :
    SignType.sign (spaceLevel g (boxMap mid w y)) = SignType.sign (y 0) := by
  obtain ⟨⟨a, b⟩, c, d⟩ := boxMap_mem (mid := mid) hw y
  have hg' : (1 : ℝ) ≤ g := by exact_mod_cast hg
  rw [spaceLevel_eq_of_far (by nlinarith) fun i _ => by
    have : (3 : ℝ) ≤ holeAbscissa i := Layout.three_le_holeAbscissa i
    nlinarith]
  set t := 3 / 10 + boxRise (y 0)
  have htd : t = 3 / 10 + boxRise (y 0) := rfl
  have ht : t ∈ Icc (1 / 10 : ℝ) (1 / 2) :=
    ⟨by linarith [(boxRise_mem (y 0)).1], by linarith [(boxRise_mem (y 0)).2]⟩
  show SignType.sign (Layout.lift t ^ 2 - edge) = _
  have hmid : Layout.lift (3 / 10) = √edge := by
    rw [Layout.lift, Layout.depth, ramp]
    norm_num [smoothTransition_half]
    ring
  have h3 : (3 / 10 : ℝ) ∈ Icc (1 / 10 : ℝ) (1 / 2) := by norm_num
  have hz : 3 / 10 + boxRise 0 = (3 / 10 : ℝ) := by simp [boxRise]
  have he := Real.sq_sqrt edge_pos.le
  rcases lt_trichotomy (y 0) 0 with h | h | h
  · have hlt : t < 3 / 10 := by linarith [strictMono_boxRise h]
    have := (lift_lt_lift_iff ht h3).2 hlt
    rw [hmid] at this
    rw [sign_neg h, sign_eq_neg_one_iff]
    nlinarith [Layout.lift_nonneg t]
  · rw [show t = 3 / 10 by simp [t, h, boxRise], hmid, h, he, sub_self]
  · have hlt : 3 / 10 < t := by linarith [strictMono_boxRise h]
    have := (lift_lt_lift_iff h3 ht).2 hlt
    rw [hmid] at this
    rw [sign_pos h, sign_pos]
    nlinarith [Real.sqrt_nonneg edge]

/-- The line over a point of the middle axis is vertical in the drawing and at the depth of legs. -/
lemma boxMap_axis (mid w : ℝ) (y : Space) (hy : y 2 = 0) :
    boxMap mid w y = !₂[mid + 3 / 2 * w * boxSpan (y 1), 3 / 10 + boxRise (y 0),
      Layout.lift (3 / 10 + boxRise (y 0))] := by
  simp [boxMap, hy, boxRise]

end Canon.JohnsonModel

end
