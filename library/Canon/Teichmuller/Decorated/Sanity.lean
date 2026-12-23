/-
Tests for decorated Teichmüller space and signed lengths.
-/
import Canon.Teichmuller.Decorated
import Canon.Teichmuller.FiniteArea.Sanity
import Canon.Lemmas.ComparisonTheorems.PennerAnalytic.AnalyticClosure
import Canon.Lemmas.Hyperbolic.SphereCusp
import Canon.Lemmas.FurtherNotions.Fricke.MatrixAnalytic
import Canon.Lemmas.Skein.TwicePuncturedPlaneSign
import Canon.Lemmas.Teichmuller.Penner.PtolemyRelation
import Mathlib.Analysis.Calculus.Deriv.Abs

/-!
# Tests for decorated Teichmüller space

Example: the plane without `0` and `1`, uniformised by the level two group, with horocycles of
lengths `h₀` at `0` and `h` at `∞`.  The negative real axis is an arc between these cusps of signed
length `log (4 / (h h₀))`, which is negative when the horocycles are long.  Failures: a matrix of
the wrong width is no cusp coordinate, the empty set has no signed length and the junk value `0`.
-/

noncomputable section

namespace Teichmuller.DecoratedSanity

open UpperHalfPlane Topology Filter
open scoped MatrixGroups

open Hyperbolic.Pleated Surface Surface.PointPush FareySet.Modular FiniteAreaSanity

/-- The inclusion of the plane without two points in the sphere. -/
abbrev incl : twicePuncturedPlane → OnePoint ℂ :=
  Surface.TwicePuncturedPlane.toSphere

/-- The punctured surface of the example. -/
theorem isPuncturedSurface_incl : Surface.IsPuncturedSurface incl 0 3 :=
  Surface.TwicePuncturedPlane.isPuncturedSurface_toSphere

/-- The puncture at infinity. -/
def inftyPuncture : Puncture incl :=
  ⟨OnePoint.infty, by rintro ⟨z, hz⟩; exact OnePoint.coe_ne_infty _ hz⟩

/-- The puncture at zero. -/
def zeroPuncture : Puncture incl :=
  ⟨((0 : ℂ) : OnePoint ℂ), Surface.TwicePuncturedPlane.coe_zero_notMem_range_toSphere⟩

/-! ### The projection near the imaginary axis and the cusps -/

/-- The distance from `0` of the image of a point of the strip outside the two small discs. -/
theorem norm_planeProj {z : ℍ} (h1 : |z.re| ≤ 1)
    (h2 : |z.re| ≤ z.re * z.re + z.im * z.im) :
    ‖(planeProj z : ℂ)‖ = z.re * z.re + z.im * z.im := by
  obtain ⟨h1', h1''⟩ := abs_le.1 h1
  rcases le_total 0 z.re with hx | hx
  · rw [abs_of_nonneg hx] at h2
    have hz : z ∈ sphereTile 0 := by
      refine ⟨by simpa using hx, by simpa using h1'', ?_⟩
      simp only [Fin.val_zero, Nat.cast_zero, add_zero]
      nlinarith
    have e : sphereProj z = IdealRealization.mk sphereSide 0 (tileCoord 0 z hz) :=
      (sphereProjFun_eq z 1 0 (by rw [one_smul]; exact hz)).trans
        (congrArg _ (tileCoord_congr (one_smul _ z) _ _))
    change ‖((spherePlaneHomeo (sphereProj z) : twicePuncturedPlane) : ℂ)‖ = _
    rw [e]
    change ‖upperPoint (tileCoord 0 z hz)‖ = _
    rw [(norm_upperPoint _).1, distZero]
    obtain ⟨e0, -, e2⟩ := tileCoord_apply 0 z hz
    rw [e0, e2]
    have hd : (0 : ℝ) < 1 + z.im ^ 2 - z.re * (1 - z.re) := by
      nlinarith [sq_nonneg (z.re - 1 / 2), sq_nonneg z.im]
    simp only [Fin.val_zero, Nat.cast_zero, add_zero]
    field_simp
    ring
  · rw [abs_of_nonpos hx] at h2
    have hz : z ∈ sphereTile 1 := by
      refine ⟨?_, ?_, ?_⟩ <;> simp only [Fin.val_one, Nat.cast_one] <;> nlinarith
    have e : sphereProj z = IdealRealization.mk sphereSide 1 (tileCoord 1 z hz) :=
      (sphereProjFun_eq z 1 1 (by rw [one_smul]; exact hz)).trans
        (congrArg _ (tileCoord_congr (one_smul _ z) _ _))
    change ‖((spherePlaneHomeo (sphereProj z) : twicePuncturedPlane) : ℂ)‖ = _
    rw [e]
    change ‖starRingEnd ℂ (upperPoint (idealSwap (tileCoord 1 z hz)))‖ = _
    rw [RCLike.norm_conj, (norm_upperPoint _).1, distZero]
    obtain ⟨-, e1, e2⟩ := tileCoord_apply 1 z hz
    change (1 - (tileCoord 1 z hz).1 1) / (1 - (tileCoord 1 z hz).1 2) = _
    rw [e1, e2]
    have hd : (0 : ℝ) < 1 + z.im ^ 2 - (z.re + 1) * (1 - (z.re + 1)) := by
      nlinarith [sq_nonneg (z.re + 1 / 2), sq_nonneg z.im]
    simp only [Fin.val_one, Nat.cast_one]
    field_simp
    ring

/-- The imaginary axis covers the negative real axis. -/
theorem planeProj_axis {z : ℍ} (hz : z.re = 0) :
    (planeProj z : ℂ) = ((-(z.im * z.im) : ℝ) : ℂ) := by
  have h0 : z ∈ sphereTile 0 := by
    refine ⟨?_, ?_, ?_⟩ <;> simp [hz, mul_self_nonneg]
  have e : sphereProj z = IdealRealization.mk sphereSide 0 (tileCoord 0 z h0) :=
    (sphereProjFun_eq z 1 0 (by rw [one_smul]; exact h0)).trans
      (congrArg _ (tileCoord_congr (one_smul _ z) _ _))
  change ((spherePlaneHomeo (sphereProj z) : twicePuncturedPlane) : ℂ) = _
  rw [e]
  change upperPoint (tileCoord 0 z h0) = _
  obtain ⟨e0, e1, e2⟩ := tileCoord_apply 0 z h0
  have hd : (0 : ℝ) < 1 + z.im ^ 2 := by positivity
  have hp : distZero (tileCoord 0 z h0) = z.im * z.im := by
    rw [distZero, e0, e2]
    simp [hz]
    field_simp
    ring
  have hq : distOne (tileCoord 0 z h0) = 1 + z.im * z.im := by
    rw [distOne, e1, e2]
    simp [hz]
    field_simp
  have hr : planeRe (tileCoord 0 z h0) = -(z.im * z.im) := by
    rw [planeRe, hp, hq]; ring
  refine Complex.ext hr ?_
  simp [upperPoint, hp, hr]

/-- Translations by even integers do not change the projection. -/
theorem planeProj_shift (n : ℤ) (z : ℍ) :
    planeProj ((2 * n : ℝ) +ᵥ z) = planeProj z :=
  congrArg spherePlaneHomeo (sphereProj_eq_of_translate n (by simp [add_comm]) (by simp))

/-- The inversion in the coordinates. -/
theorem turn_smul_eq (z : ℍ) : FiniteAreaSanity.turn • z = ModularGroup.S • z := by
  refine UpperHalfPlane.ext ?_
  rw [coe_turn_smul, UpperHalfPlane.modular_S_smul, neg_div, one_div]
  exact (inv_neg).symm

/-- The same about the cusp `0`. -/
theorem planeProj_turn_shift (n : ℤ) (z : ℍ) :
    planeProj (FiniteAreaSanity.turn • ((2 * n : ℝ) +ᵥ z)) = planeProj (FiniteAreaSanity.turn • z) := by
  refine congrArg spherePlaneHomeo ?_
  rw [turn_smul_eq, turn_smul_eq, ← sphereFlipMap_proj, ← sphereFlipMap_proj,
    sphereProj_eq_of_translate (z := z) n (by simp [add_comm]) (by simp)]

/-- An even translation moves a point into the strip. -/
theorem exists_shift (z : ℍ) : ∃ n : ℤ, |((2 * n : ℝ) +ᵥ z).re| ≤ 1 := by
  refine ⟨-⌊(z.re + 1) / 2⌋, ?_⟩
  have := Int.floor_le ((z.re + 1) / 2)
  have := Int.lt_floor_add_one ((z.re + 1) / 2)
  rw [abs_le]
  simp
  constructor <;> linarith

/-- High points go far out. -/
theorem le_norm_planeProj {z : ℍ} (hz : 1 ≤ z.im) :
    z.im * z.im ≤ ‖(planeProj z : ℂ)‖ := by
  obtain ⟨n, hn⟩ := exists_shift z
  rw [← planeProj_shift n z, norm_planeProj hn (hn.trans ?_)]
  · have := mul_self_nonneg ((2 * n : ℝ) +ᵥ z).re
    simp at this ⊢
    linarith
  · have := mul_self_nonneg ((2 * n : ℝ) +ᵥ z).re
    simp at this ⊢
    nlinarith

/-- The inverses of high points go near `0`. -/
theorem norm_planeProj_turn_le {z : ℍ} (hz : 1 ≤ z.im) :
    ‖(planeProj (FiniteAreaSanity.turn • z) : ℂ)‖ ≤ 1 / (z.im * z.im) := by
  obtain ⟨n, hn⟩ := exists_shift z
  rw [← planeProj_turn_shift n z]
  set w := (2 * n : ℝ) +ᵥ z with hw
  have hy : w.im = z.im := by simp [hw]
  set m := w.re * w.re + w.im * w.im with hm
  have h1 : 1 ≤ m := by nlinarith [mul_self_nonneg w.re]
  have hre : (FiniteAreaSanity.turn • w).re = -w.re / m := by
    rw [← coe_re, coe_turn_smul]
    simp [Complex.div_re, Complex.normSq_apply, hm]
  have him : (FiniteAreaSanity.turn • w).im = w.im / m := by
    rw [← coe_im, coe_turn_smul]
    simp [Complex.normSq_apply, hm, neg_div]
  have hnorm : (FiniteAreaSanity.turn • w).re * (FiniteAreaSanity.turn • w).re + (FiniteAreaSanity.turn • w).im * (FiniteAreaSanity.turn • w).im = 1 / m := by
    rw [hre, him]
    field_simp
    rw [hm]
    ring
  rw [norm_planeProj]
  · rw [hnorm]
    exact one_div_le_one_div_of_le (by nlinarith) (by nlinarith [mul_self_nonneg w.re])
  · rw [hre, abs_div, abs_neg, abs_of_pos (lt_of_lt_of_le one_pos h1), div_le_one (by linarith)]
    linarith
  · rw [hnorm, hre, abs_div, abs_neg, abs_of_pos (lt_of_lt_of_le one_pos h1)]
    exact div_le_div_of_nonneg_right hn (by linarith)

/-! ### Cusp coordinates -/

/-- The coordinate at the cusp `∞`. -/
def inftyCoord : SL(2, ℝ) := dil (Real.log 2 / 2)

/-- The coordinate at the cusp `0`. -/
def zeroCoord : SL(2, ℝ) := FiniteAreaSanity.turn * dil (Real.log 2 / 2)

/-- The coordinate at infinity doubles. -/
theorem coe_inftyCoord_smul (z : ℍ) : ((inftyCoord • z : ℍ) : ℂ) = 2 * (z : ℂ) := by
  rw [inftyCoord, dil_smul_coe, show 2 * (Real.log 2 / 2) = Real.log 2 by ring,
    Real.exp_log two_pos]
  norm_num

/-- The coordinate at infinity turns the translation by `t` into that by `2t`. -/
theorem inftyCoord_smul_vadd (t : ℝ) (z : ℍ) :
    inftyCoord • (t +ᵥ z) = (2 * t) +ᵥ inftyCoord • z :=
  UpperHalfPlane.ext (by simp [coe_inftyCoord_smul, mul_add])

/-- Translations by less than `2` are no symmetries. -/
theorem exists_ne_of_lt {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ z : ℍ, sphereProj ((2 * t) +ᵥ inftyCoord • z) ≠ sphereProj (inftyCoord • z) := by
  refine ⟨UpperHalfPlane.I, fun h => ?_⟩
  set u := inftyCoord • UpperHalfPlane.I
  have hu : 1 < u.im := by
    rw [← coe_im, coe_inftyCoord_smul]; simp
  obtain ⟨γ, hγ⟩ := sphereProj_eq_iff.1 h
  obtain ⟨n, hn, -⟩ := smul_eq_translate_of_one_lt_im γ.2 hu (by
    show 1 < ((γ : SL(2, ℤ)) • u).im
    rw [show (γ : SL(2, ℤ)) • u = (2 * t) +ᵥ u from hγ]
    simpa using hu)
  rw [show (γ : SL(2, ℤ)) • u = (2 * t) +ᵥ u from hγ] at hn
  simp only [vadd_re] at hn
  have ht' : t = n := by linarith
  obtain ⟨h0, h1⟩ := ht
  rw [ht'] at h0 h1
  norm_cast at h0 h1
  omega

/-- The coordinate at infinity is one of the cusp at the puncture `∞`. -/
theorem isCuspCoordinate_infty : IsCuspCoordinate incl planeProj inftyPuncture inftyCoord := by
  refine ⟨?_, fun z => ?_, fun t ht => ?_⟩
  · refine OnePoint.tendsto_coe_infty.comp ?_
    rw [Filter.coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact,
      ← tendsto_norm_atTop_iff_cobounded]
    refine tendsto_atTop_mono' _ ?_ tendsto_comap
    filter_upwards [preimage_mem_comap (Ici_mem_atTop 1)] with z hz
    have hy : (inftyCoord • z).im = 2 * z.im := by
      rw [← coe_im, coe_inftyCoord_smul]; simp
    have hz' : 1 ≤ z.im := hz
    refine le_trans ?_ (le_norm_planeProj (by linarith))
    rw [hy]
    nlinarith
  · have := planeProj_shift 1 (inftyCoord • z)
    rw [inftyCoord_smul_vadd]
    simpa using this
  · obtain ⟨z, hz⟩ := exists_ne_of_lt ht
    exact ⟨z, fun h => hz (spherePlaneHomeo.injective (by rw [inftyCoord_smul_vadd] at h; exact h))⟩

/-- The coordinate at zero is one of the cusp at the puncture `0`. -/
theorem isCuspCoordinate_zero : IsCuspCoordinate incl planeProj zeroPuncture zeroCoord := by
  refine ⟨?_, fun z => ?_, fun t ht => ?_⟩
  · refine (OnePoint.continuous_coe.tendsto (0 : ℂ)).comp ?_
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (.of_forall fun z => norm_nonneg _) ?_
      (tendsto_inv_atTop_zero.comp (tendsto_comap (f := UpperHalfPlane.im)))
    filter_upwards [preimage_mem_comap (Ici_mem_atTop 1)] with z hz
    have hy : (inftyCoord • z).im = 2 * z.im := by
      rw [← coe_im, coe_inftyCoord_smul]; simp
    have hz' : 1 ≤ z.im := hz
    rw [zeroCoord, mul_smul]
    refine (norm_planeProj_turn_le (z := inftyCoord • z) (by linarith)).trans ?_
    rw [hy, Function.comp_apply, one_div]
    exact inv_anti₀ z.im_pos (by nlinarith)
  · rw [zeroCoord, mul_smul, mul_smul]
    change planeProj (FiniteAreaSanity.turn • inftyCoord • ((1 : ℝ) +ᵥ z)) = planeProj (FiniteAreaSanity.turn • inftyCoord • z)
    have := planeProj_turn_shift 1 (inftyCoord • z)
    rw [inftyCoord_smul_vadd]
    simpa using this
  · obtain ⟨z, hz⟩ := exists_ne_of_lt ht
    refine ⟨z, fun h => hz ?_⟩
    rw [zeroCoord, mul_smul, mul_smul] at h
    change planeProj (FiniteAreaSanity.turn • inftyCoord • (t +ᵥ z)) = planeProj (FiniteAreaSanity.turn • inftyCoord • z) at h
    rw [inftyCoord_smul_vadd] at h
    have h' := spherePlaneHomeo.injective h
    rw [turn_smul_eq, turn_smul_eq, ← sphereFlipMap_proj, ← sphereFlipMap_proj] at h'
    exact sphereFlipMap_involutive.injective h'

/-- The identity is no cusp coordinate: the least translation is by `2`, not `1`. -/
theorem not_isCuspCoordinate_one : ¬ IsCuspCoordinate incl planeProj inftyPuncture 1 := by
  rintro ⟨-, h, -⟩
  obtain ⟨z, hz⟩ := exists_ne_of_lt (t := 1 / 2) ⟨by norm_num, by norm_num⟩
  refine hz (spherePlaneHomeo.injective ?_)
  have := h (inftyCoord • z)
  rw [one_smul, one_smul] at this
  rw [show (2 : ℝ) * (1 / 2) = 1 by norm_num]
  exact this

/-- On the plane without `0`, covered by `z ↦ exp (2 π i z)`, the identity is a coordinate at the
cusp `0`. -/
theorem isCuspCoordinate_exp :
    IsCuspCoordinate (Subtype.val : {w : ℂ // w ≠ 0} → ℂ)
      (fun z => ⟨Complex.exp (2 * Real.pi * Complex.I * z), Complex.exp_ne_zero _⟩)
      ⟨0, by simp⟩ 1 := by
  refine ⟨?_, fun z => Subtype.ext ?_, fun t ht => ⟨UpperHalfPlane.I, fun h => ?_⟩⟩
  · rw [tendsto_zero_iff_norm_tendsto_zero]
    have he : ∀ z : ℍ, ‖Complex.exp (2 * Real.pi * Complex.I * ((1 : SL(2, ℝ)) • z : ℍ))‖ =
        Real.exp (-(2 * Real.pi * z.im)) := fun z => by
      rw [one_smul, Complex.norm_exp]
      simp
    simp only [he]
    exact Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_comap.const_mul_atTop (by positivity))
  · rw [one_smul, one_smul, Complex.exp_eq_exp_iff_exists_int]
    exact ⟨1, by simp only [coe_vadd]; push_cast; ring⟩
  · rw [one_smul, one_smul, Subtype.mk.injEq, Complex.exp_eq_exp_iff_exists_int] at h
    obtain ⟨n, hn⟩ := h
    have hn' : (2 * Real.pi * Complex.I) * (t : ℂ) = (2 * Real.pi * Complex.I) * (n : ℂ) := by
      rw [coe_vadd] at hn
      linear_combination hn
    have : t = n := by exact_mod_cast mul_left_cancel₀ Complex.two_pi_I_ne_zero hn'
    obtain ⟨h0, h1⟩ := ht
    rw [this] at h0 h1
    norm_cast at h0 h1
    omega

/-- There the doubled coordinate, in which `1 / 2` is a period, is none: horocycles would get
twice their length. -/
theorem not_isCuspCoordinate_exp (g : SL(2, ℝ)) (hg : ∀ z : ℍ, ((g • z : ℍ) : ℂ) = 2 * z) :
    ¬ IsCuspCoordinate (Subtype.val : {w : ℂ // w ≠ 0} → ℂ)
      (fun z => ⟨Complex.exp (2 * Real.pi * Complex.I * z), Complex.exp_ne_zero _⟩)
      ⟨0, by simp⟩ g := by
  rintro ⟨-, -, h⟩
  obtain ⟨z, hz⟩ := h (1 / 2) ⟨by norm_num, by norm_num⟩
  refine hz (Subtype.ext ?_)
  simp only [hg, coe_vadd]
  rw [Complex.exp_eq_exp_iff_exists_int]
  exact ⟨1, by push_cast; ring⟩

/-- The horocycle of length `h` closes up after the length `h`: a point of it and its translate by
the period, at distance `d`, bound a horocyclic segment of length `2 sinh (d / 2)`. -/
theorem two_mul_sinh_dist_liftedHorocycle (g : SL(2, ℝ)) {h : ℝ} {z : ℍ}
    (hz : z ∈ liftedHorocycle g h) :
    2 * Real.sinh (dist z (g • ((1 : ℝ) +ᵥ g⁻¹ • z)) / 2) = h := by
  obtain ⟨w, hw, rfl⟩ := hz
  have hw' : w.im = 1 / h := hw
  have hpos := w.im_pos
  have hh : 0 < h := by rw [hw'] at hpos; exact one_div_pos.1 hpos
  rw [inv_smul_smul, dist_smul, UpperHalfPlane.sinh_half_dist, Complex.dist_eq]
  simp only [coe_vadd, vadd_im, Real.sqrt_mul_self hpos.le]
  rw [show (w : ℂ) - ((1 : ℝ) + (w : ℂ)) = -1 by push_cast; ring, norm_neg, norm_one, hw']
  field_simp

/-! ### The signed length of the negative real axis -/

/-- The negative real axis. -/
def negativeAxis : Set twicePuncturedPlane :=
  {w | (w : ℂ).im = 0 ∧ (w : ℂ).re < 0}

/-- The point of the imaginary axis at height `exp s`. -/
def axisPoint (s : ℝ) : ℍ := UpperHalfPlane.mk ⟨0, Real.exp s⟩ (Real.exp_pos s)

/-- The arc over the axis. -/
def axisArc : C(ℝ, twicePuncturedPlane) :=
  planeProj.comp ⟨axisPoint, (isometry_vertical_line 0).continuous⟩

/-- The values of the arc. -/
theorem coe_axisArc (s : ℝ) : (axisArc s : ℂ) = ((-Real.exp (2 * s) : ℝ) : ℂ) := by
  rw [show axisArc s = planeProj (axisPoint s) from rfl, planeProj_axis rfl, two_mul, Real.exp_add]
  rfl

/-- The arc is an embedding. -/
theorem isEmbedding_axisArc : IsEmbedding axisArc := by
  have hc : Continuous fun w : {w : twicePuncturedPlane // (w : ℂ).re < 0} =>
      Real.log (-(w.1 : ℂ).re) / 2 :=
    ((by fun_prop : Continuous fun w : {w : twicePuncturedPlane // (w : ℂ).re < 0} =>
      -(w.1 : ℂ).re).log fun w => by simpa using w.2.ne).div_const _
  have hr : ∀ s, (axisArc s : ℂ).re < 0 := fun s => by
    rw [coe_axisArc, Complex.ofReal_re]; linarith [Real.exp_pos (2 * s)]
  have he : IsEmbedding fun s => (⟨axisArc s, hr s⟩ : {w : twicePuncturedPlane // (w : ℂ).re < 0}) :=
    .of_leftInverse (f := fun w : {w : twicePuncturedPlane // (w : ℂ).re < 0} =>
      Real.log (-(w.1 : ℂ).re) / 2) (fun s => by
      show Real.log (-(axisArc s : ℂ).re) / 2 = s
      rw [coe_axisArc, Complex.ofReal_re, neg_neg, Real.log_exp]; ring) hc
      (axisArc.continuous.subtype_mk hr)
  exact IsEmbedding.subtypeVal.comp he

/-- The arc runs over the negative real axis. -/
theorem range_axisArc : Set.range axisArc = negativeAxis := by
  ext w
  constructor
  · rintro ⟨s, rfl⟩
    simp only [negativeAxis, Set.mem_ofPred_eq, coe_axisArc, Complex.ofReal_im, Complex.ofReal_re]
    exact ⟨trivial, by linarith [Real.exp_pos (2 * s)]⟩
  · rintro ⟨h1, h2⟩
    refine ⟨Real.log (-(w : ℂ).re) / 2, Subtype.ext ?_⟩
    rw [coe_axisArc, show 2 * (Real.log (-(w : ℂ).re) / 2) = Real.log (-(w : ℂ).re) by ring,
      Real.exp_log (by linarith), neg_neg]
    exact Complex.ext rfl (by simpa using h1.symm)

/-- A point of decorated space with horocycles of lengths `h` at every puncture but `0`, and `h₀`
at `0`. -/
def decorated (h h₀ : {r : ℝ // 0 < r}) : DecoratedSpace incl :=
  open Classical in
  ⟨FiniteAreaSpace.mk _ isFiniteAreaUniformization_planeProj,
    fun q => if q = zeroPuncture then h₀ else h⟩

/-- The two punctures differ. -/
theorem inftyPuncture_ne : inftyPuncture ≠ zeroPuncture := fun h =>
  OnePoint.infty_ne_coe _ (congrArg Subtype.val h)

/-- The height in the coordinate at infinity of a point of the axis. -/
theorem infty_im (s : ℝ) : (inftyCoord⁻¹ • axisPoint s).im = Real.exp s / 2 := by
  have : ((inftyCoord • inftyCoord⁻¹ • axisPoint s : ℍ) : ℂ) = _ := coe_inftyCoord_smul _
  rw [smul_inv_smul] at this
  have h2 := congrArg Complex.im this
  simp [axisPoint] at h2
  change (inftyCoord⁻¹ • UpperHalfPlane.mk ⟨0, Real.exp s⟩ (Real.exp_pos s)).im = _
  linarith

/-- The height in the coordinate at zero of a point of the axis. -/
theorem zero_im (s : ℝ) : (zeroCoord⁻¹ • axisPoint s).im = Real.exp (-s) / 2 := by
  have ht : FiniteAreaSanity.turn • axisPoint (-s) = axisPoint s := by
    refine UpperHalfPlane.ext ?_
    rw [coe_turn_smul]
    refine Complex.ext ?_ ?_ <;>
      (simp [axisPoint, Complex.div_re, Complex.div_im, Complex.normSq_apply, Real.exp_neg]; try field_simp)
  have he : zeroCoord • inftyCoord⁻¹ • axisPoint (-s) = axisPoint s := by
    rw [zeroCoord, mul_smul]
    exact (congrArg (FiniteAreaSanity.turn • ·) (smul_inv_smul inftyCoord _)).trans ht
  rw [← he, inv_smul_smul]
  exact infty_im (-s)

/-- The coordinate at zero is the one at infinity after a half turn. -/
theorem zero_turn (z : ℍ) : zeroCoord⁻¹ • z = inftyCoord⁻¹ • FiniteAreaSanity.turn • z := by
  have ht : ∀ u : ℍ, FiniteAreaSanity.turn • FiniteAreaSanity.turn • u = u := fun u => UpperHalfPlane.ext (by
    have := UpperHalfPlane.ne_zero u
    rw [coe_turn_smul, coe_turn_smul]; field_simp)
  rw [inv_smul_eq_iff, zeroCoord, mul_smul]
  exact ((congrArg (FiniteAreaSanity.turn • ·) (smul_inv_smul inftyCoord _)).trans (ht z)).symm

/-- **The signed length of the negative real axis** is `log (4 / (h h₀))`. -/
theorem hasSignedLength_axis (h h₀ : {r : ℝ // 0 < r}) :
    DecoratedSpace.HasSignedLength (decorated h h₀) negativeAxis
      (Real.log (4 / ((h : ℝ) * h₀))) := by
  have hd := h.2
  have hd₀ := h₀.2
  refine ⟨planeProj, isFiniteAreaUniformization_planeProj, axisArc,
    ⟨axisPoint, (isometry_vertical_line 0).continuous⟩,
    fun s => axisPoint (s + Real.log ((h₀ : ℝ) / 2)), zeroCoord, inftyCoord, zeroPuncture,
    inftyPuncture, rfl, isEmbedding_axisArc, range_axisArc, fun t => rfl, isCuspCoordinate_zero,
    isCuspCoordinate_infty, (isometry_vertical_line 0).comp (isometry_add_right _), ?_, ?_, ?_,
    ?_, ?_, ?_⟩
  · exact tendsto_comap_iff.2 (((Real.tendsto_exp_atTop.comp
      tendsto_neg_atBot_atTop).atTop_div_const two_pos).congr fun s => (zero_im s).symm)
  · exact tendsto_comap_iff.2
      ((Real.tendsto_exp_atTop.atTop_div_const two_pos).congr fun s => (infty_im s).symm)
  · refine tendsto_comap_iff.2 ?_
    simp only [Function.comp_def, zero_im]
    exact (Real.tendsto_exp_atTop.comp (tendsto_neg_atBot_atTop.comp
      (tendsto_atBot_add_const_right _ _ tendsto_id))).atTop_div_const two_pos
  · refine tendsto_comap_iff.2 ?_
    simp only [Function.comp_def, infty_im]
    exact (Real.tendsto_exp_atTop.comp
      (tendsto_atTop_add_const_right _ _ tendsto_id)).atTop_div_const two_pos
  · refine ⟨zeroCoord⁻¹ • axisPoint (0 + Real.log ((h₀ : ℝ) / 2)), ?_, smul_inv_smul _ _⟩
    change (zeroCoord⁻¹ • axisPoint _).im = 1 / (decorated h h₀).horocycleLength zeroPuncture
    rw [zero_im, show ((decorated h h₀).horocycleLength zeroPuncture : ℝ) = h₀ from
      congrArg Subtype.val (if_pos rfl), zero_add, Real.exp_neg,
      Real.exp_log (by positivity)]
    field_simp
  · refine ⟨inftyCoord⁻¹ • axisPoint (Real.log (4 / ((h : ℝ) * h₀)) + Real.log ((h₀ : ℝ) / 2)), ?_,
      smul_inv_smul _ _⟩
    change (inftyCoord⁻¹ • axisPoint _).im = 1 / (decorated h h₀).horocycleLength inftyPuncture
    rw [infty_im, show ((decorated h h₀).horocycleLength inftyPuncture : ℝ) = h from
      congrArg Subtype.val (if_neg inftyPuncture_ne), Real.exp_add,
      Real.exp_log (by positivity), Real.exp_log (by positivity)]
    field_simp
    ring

/-- Some arc has a signed length at some point: the horocycles exist. -/
theorem exists_hasSignedLength :
    ∃ (x : DecoratedSpace Surface.TwicePuncturedPlane.toSphere)
      (A : Set Surface.TwicePuncturedPlane.opens) (δ : ℝ),
      DecoratedSpace.HasSignedLength x A δ :=
  ⟨decorated ⟨1, one_pos⟩ ⟨1, one_pos⟩, negativeAxis, _, hasSignedLength_axis _ _⟩

/-- Long horocycles overlap and the signed length is negative. -/
theorem hasSignedLength_axis_neg :
    DecoratedSpace.HasSignedLength (decorated ⟨4, four_pos⟩ ⟨4, four_pos⟩) negativeAxis
      (-Real.log 4) := by
  convert hasSignedLength_axis ⟨4, four_pos⟩ ⟨4, four_pos⟩ using 1
  rw [← Real.log_inv]
  norm_num

/-- A failure: the empty set has no signed length, and the value `0`. -/
theorem signedLength_empty (h h₀ : {r : ℝ // 0 < r}) :
    (∀ δ, ¬ DecoratedSpace.HasSignedLength (decorated h h₀) ∅ δ) ∧
      DecoratedSpace.signedLength (decorated h h₀) ∅ = 0 := by
  have hn : ∀ δ, ¬ DecoratedSpace.HasSignedLength (decorated h h₀) ∅ δ := by
    rintro δ ⟨-, -, a, -, -, -, -, -, -, -, -, ha, -⟩
    exact Set.eq_empty_iff_forall_notMem.1 ha _ ⟨0, rfl⟩
  refine ⟨hn, ?_⟩
  rw [DecoratedSpace.signedLength, show {δ | DecoratedSpace.HasSignedLength (decorated h h₀) ∅ δ} = ∅
    from Set.eq_empty_iff_forall_notMem.2 hn, Real.sSup_empty]

/-- Forgetting the horocycles is continuous, and so is each horocycle length. -/
theorem continuous_forget_horocycleLength (q : Puncture incl) :
    Continuous (fun x : DecoratedSpace incl => x.forget) ∧
      Continuous fun x : DecoratedSpace incl => x.horocycleLength q :=
  have h : Continuous fun x : DecoratedSpace incl => (x.forget, x.horocycleLength) :=
    continuous_induced_dom
  ⟨continuous_fst.comp h, ((continuous_apply q).comp continuous_snd).comp h⟩

/-- Some arc has a negative signed length at some point. -/
theorem exists_hasSignedLength_neg :
    ∃ (x : DecoratedSpace Surface.TwicePuncturedPlane.toSphere)
      (A : Set Surface.TwicePuncturedPlane.opens) (δ : ℝ),
      δ < 0 ∧ DecoratedSpace.HasSignedLength x A δ :=
  ⟨_, negativeAxis, _, neg_lt_zero.2 (Real.log_pos (by norm_num)), hasSignedLength_axis_neg⟩

/-- Some point gives the empty set the value `0`, the stated default. -/
theorem exists_signedLength_empty :
    ∃ x : DecoratedSpace Surface.TwicePuncturedPlane.toSphere,
      DecoratedSpace.signedLength x ∅ = 0 :=
  ⟨_, (signedLength_empty ⟨1, one_pos⟩ ⟨1, one_pos⟩).2⟩

/-- Two points with one metric and other horocycles are told apart by the topology. -/
theorem exists_not_inseparable :
    ∃ x y : DecoratedSpace Surface.TwicePuncturedPlane.toSphere,
      x.forget = y.forget ∧ ¬ Inseparable x y :=
  ⟨decorated ⟨1, one_pos⟩ ⟨1, one_pos⟩, decorated ⟨1, one_pos⟩ ⟨2, two_pos⟩, rfl, fun h => by
    have := (h.map (continuous_forget_horocycleLength zeroPuncture).2).eq
    norm_num [decorated, Subtype.ext_iff] at this⟩

/-- A horocycle length is an analytic function. -/
theorem isRealAnalytic_horocycleLength (q : Puncture incl) :
    DecoratedSpace.IsRealAnalytic fun x : DecoratedSpace incl => (x.horocycleLength q : ℝ) :=
  fun _ => ⟨0, 1, Fin.elim0, fun _ => q, fun v => v.2 0,
    (((ContinuousLinearMap.proj 0).comp (ContinuousLinearMap.snd ℝ (Fin 0 → ℝ) (Fin 1 → ℝ))).analyticAt _), .of_forall fun _ => rfl⟩

/-- The horocycle at infinity in the coordinate is the line of height `2 / h`. -/
theorem mem_liftedHorocycle_infty (h : ℝ) (z : ℍ) :
    z ∈ liftedHorocycle inftyCoord h ↔ z.im = 2 / h := by
  constructor
  · rintro ⟨w, hw, rfl⟩
    rw [← coe_im, coe_inftyCoord_smul]
    simp [show w.im = 1 / h from hw]
    ring
  · intro hz
    refine ⟨inftyCoord⁻¹ • z, ?_, smul_inv_smul _ _⟩
    have := coe_inftyCoord_smul (inftyCoord⁻¹ • z)
    rw [smul_inv_smul] at this
    have h2 := congrArg Complex.im this
    simp [hz] at h2
    show (inftyCoord⁻¹ • z).im = 1 / h
    rw [div_eq_mul_inv] at h2
    rw [one_div]
    linarith

/-- The identity fixes every puncture and every point. -/
theorem map_refl (x : DecoratedSpace incl) : DecoratedSpace.map (Homeomorph.refl _) x = x := by
  have hd : Dense (Set.range incl) := by
    have := (dense_univ (X := OnePoint ℂ)).sdiff_finite isPuncturedSurface_incl.2.2.1
    rwa [← Set.compl_eq_univ_sdiff, compl_compl] at this
  refine DecoratedSpace.ext (FiniteAreaSanity.map_refl_trans (Homeomorph.refl _)
    (Homeomorph.refl _) _).1 (funext fun q => ?_)
  refine congrArg x.horocycleLength ?_
  have : (comap incl (𝓝 q.1)).NeBot :=
    comap_neBot fun t ht => by
      obtain ⟨_, hy, s, rfl⟩ := mem_closure_iff_nhds.1 (hd q.1) t ht
      exact ⟨s, hy⟩
  have he : ∃ q' : Puncture incl,
      Tendsto (fun s => incl ((Homeomorph.refl twicePuncturedPlane).symm s))
        (comap incl (𝓝 q.1)) (𝓝 q'.1) := ⟨q, tendsto_comap⟩
  rw [DecoratedSpace.punctureMap, dif_pos he]
  exact Subtype.ext (tendsto_nhds_unique he.choose_spec tendsto_comap)

/-- The puncture at one. -/
def onePuncture : Puncture incl :=
  ⟨((1 : ℂ) : OnePoint ℂ), Surface.TwicePuncturedPlane.coe_one_notMem_range_toSphere⟩

/-- The values of `w ↦ 1 / (1 - w)` avoid `0` and `1`. -/
theorem cycle_mem (w : twicePuncturedPlane) : (1 - (w : ℂ))⁻¹ ∈ twicePuncturedPlane := by
  obtain ⟨h0, h1⟩ := mem_twicePuncturedPlane.1 w.2
  exact mem_twicePuncturedPlane.2 ⟨inv_ne_zero (sub_ne_zero.2 h1.symm),
    fun h => h0 (by simpa using h)⟩

/-- The values of `w ↦ 1 - 1 / w` avoid `0` and `1`. -/
theorem cycle_symm_mem (w : twicePuncturedPlane) : 1 - (w : ℂ)⁻¹ ∈ twicePuncturedPlane := by
  obtain ⟨h0, h1⟩ := mem_twicePuncturedPlane.1 w.2
  exact mem_twicePuncturedPlane.2 ⟨fun h => h1 (inv_eq_one.1 (sub_eq_zero.1 h).symm),
    fun h => h0 (by simpa using h)⟩

/-- The homeomorphism `w ↦ 1 / (1 - w)`, which sends `0` to `1`, `1` to `∞` and `∞` to `0`. -/
def cycle : twicePuncturedPlane ≃ₜ twicePuncturedPlane where
  toFun w := ⟨(1 - (w : ℂ))⁻¹, cycle_mem w⟩
  invFun w := ⟨1 - (w : ℂ)⁻¹, cycle_symm_mem w⟩
  left_inv w := Subtype.ext (by simp)
  right_inv w := Subtype.ext (by simp)
  continuous_toFun := ((continuous_const.sub continuous_subtype_val).inv₀ fun w =>
    sub_ne_zero.2 (mem_twicePuncturedPlane.1 w.2).2.symm).subtype_mk cycle_mem
  continuous_invFun := (continuous_const.sub
    (continuous_subtype_val.inv₀ fun w => (mem_twicePuncturedPlane.1 w.2).1)).subtype_mk
      cycle_symm_mem

/-- The action pushes forward: the horocycle that was at `0` is moved to `1`. -/
theorem map_cycle (x : DecoratedSpace incl) :
    (DecoratedSpace.map cycle x).horocycleLength onePuncture =
      x.horocycleLength zeroPuncture := by
  refine congrArg x.horocycleLength ?_
  have hlim : Tendsto (fun s => incl (cycle.symm s)) (comap incl (𝓝 onePuncture.1))
      (𝓝 zeroPuncture.1) := by
    refine (OnePoint.continuous_coe.tendsto (0 : ℂ)).comp ?_
    have h1 : Tendsto (fun s : twicePuncturedPlane => (s : ℂ)) (comap incl (𝓝 onePuncture.1))
        (𝓝 1) := by
      rw [OnePoint.isOpenEmbedding_coe.isInducing.nhds_eq_comap (1 : ℂ)]
      exact tendsto_comap_iff.2 tendsto_comap
    have h2 : Tendsto (fun s : twicePuncturedPlane => 1 - (s : ℂ)⁻¹)
        (comap incl (𝓝 onePuncture.1)) (𝓝 (1 - 1⁻¹)) :=
      tendsto_const_nhds.sub (h1.inv₀ one_ne_zero)
    rw [inv_one, sub_self] at h2
    exact h2
  have hd : Dense (Set.range incl) := by
    have := (dense_univ (X := OnePoint ℂ)).sdiff_finite isPuncturedSurface_incl.2.2.1
    rwa [← Set.compl_eq_univ_sdiff, compl_compl] at this
  have : (comap incl (𝓝 onePuncture.1)).NeBot :=
    comap_neBot fun t ht => by
      obtain ⟨_, hy, s, rfl⟩ := mem_closure_iff_nhds.1 (hd onePuncture.1) t ht
      exact ⟨s, hy⟩
  have he : ∃ q' : Puncture incl,
      Tendsto (fun s => incl (cycle.symm s)) (comap incl (𝓝 onePuncture.1)) (𝓝 q'.1) :=
    ⟨_, hlim⟩
  rw [DecoratedSpace.punctureMap, dif_pos he]
  exact Subtype.ext (tendsto_nhds_unique he.choose_spec hlim)

/-- The cycle of the punctures moves an unequal decoration: the length at `1` becomes the one
that was at `0`, not the one at `∞`. -/
theorem exists_map_cycle :
    ∃ x : DecoratedSpace incl, x.horocycleLength inftyPuncture ≠ x.horocycleLength zeroPuncture ∧
      (DecoratedSpace.map cycle x).horocycleLength onePuncture =
        x.horocycleLength zeroPuncture :=
  ⟨decorated ⟨1, one_pos⟩ ⟨2, two_pos⟩,
    by simpa [decorated, Subtype.ext_iff] using fun h : (inftyPuncture : OnePoint ℂ) = zeroPuncture =>
      inftyPuncture_ne (Subtype.ext h), map_cycle _⟩

/-- A failure: the distance of a horocycle length from `1` is continuous and not real-analytic. -/
theorem not_isRealAnalytic_abs :
    ¬ DecoratedSpace.IsRealAnalytic
      fun x : DecoratedSpace incl => |(x.horocycleLength zeroPuncture : ℝ) - 1| := by
  intro h
  classical
  let x : {r : ℝ // 0 < r} → DecoratedSpace incl := fun r =>
    ⟨FiniteAreaSpace.mk _ isFiniteAreaUniformization_planeProj,
      Function.update (fun _ => ⟨1, one_pos⟩) zeroPuncture r⟩
  have hx : Continuous x := continuous_induced_rng.2 <| continuous_const.prodMk
    (Continuous.update continuous_const zeroPuncture continuous_id)
  obtain ⟨k, m, c, q, G, hG, hev⟩ := h (x ⟨1, one_pos⟩)
  let L : ℝ → (Fin k → ℝ) × (Fin m → ℝ) := fun t =>
    (fun i => FiniteAreaSpace.lengthFunction (c i) (x ⟨1, one_pos⟩).forget,
      fun j => if q j = zeroPuncture then t else 1)
  have hL : AnalyticAt ℝ L 1 := analyticAt_const.prod <| AnalyticAt.pi fun j => by
    by_cases hj : q j = zeroPuncture <;> simp only [hj, if_true, if_false]
    · exact analyticAt_id
    · exact analyticAt_const
  have hL1 : L 1 = (fun i => FiniteAreaSpace.lengthFunction (c i) (x ⟨1, one_pos⟩).forget,
      fun j => ((x ⟨1, one_pos⟩).horocycleLength (q j) : ℝ)) := by
    refine Prod.ext rfl (funext fun j => ?_)
    by_cases hj : q j = zeroPuncture <;> simp [L, x, hj]
  have hGL : AnalyticAt ℝ (fun t => G (L t)) 1 :=
    (show AnalyticAt ℝ G (L 1) by rw [hL1]; exact hG).comp hL
  have he : (fun t => G (L t)) =ᶠ[𝓝 1] fun t : ℝ => |t - 1| := by
    have h1 := (hx.tendsto (⟨1, one_pos⟩ : {r : ℝ // 0 < r})).eventually hev
    rw [nhds_subtype_eq_comap, Filter.eventually_comap] at h1
    filter_upwards [h1, Ioi_mem_nhds one_pos] with t ht htpos
    have := ht ⟨t, htpos⟩ rfl
    rw [show |t - 1| = |((x ⟨t, htpos⟩).horocycleLength zeroPuncture : ℝ) - 1| by simp [x], this]
    congr 1
    refine Prod.ext rfl (funext fun j => ?_)
    by_cases hj : q j = zeroPuncture <;> simp [L, x, hj]
  have hd : DifferentiableAt ℝ (fun t : ℝ => |t - 1|) 1 :=
    (hGL.differentiableAt.congr_of_eventuallyEq he.symm)
  have : DifferentiableAt ℝ (fun t : ℝ => |t|) 0 := by
    have h2 : DifferentiableAt ℝ (fun t : ℝ => |t - 1|) (0 + 1) := by rwa [zero_add]
    simpa [Function.comp_def] using h2.comp 0 (differentiableAt_id.add_const 1)
  exact not_differentiableAt_abs_zero this

/-! ### The signed length of the negative real axis is one number -/

/-- `φ` straightens a cusp of `p`: `p` is invariant under the unit translation in this chart. -/
def IsPeriodicChart {S : Type*} (p : ℍ → S) (φ : ℍ ≃ᵢ ℍ) : Prop :=
  ∀ z, p (φ ((1 : ℝ) +ᵥ z)) = p (φ z)

/-- The points high up in a chart. -/
def top (φ : ℍ → ℍ) : Filter ℍ :=
  map φ atImInfty

/-- Two projections are related by a homeomorphism of the plane over the surface and an isometry
that has the same effect on the cusps. -/
def SameCusps {S : Type*} (p q : ℍ → S) : Prop :=
  ∃ (K : ℍ ≃ₜ ℍ) (g : ℍ ≃ᵢ ℍ), (∀ z, q (K z) = p z) ∧
    (∀ x y, q (g x) = q (g y) ↔ p x = p y) ∧
    ∀ φ, IsPeriodicChart p φ → map K (top φ) = top (φ.trans g)

/-- The horizontal line at height `Y`. -/
theorem continuous_line {Y : ℝ} (hY : 0 < Y) :
    Continuous fun x : ℝ => UpperHalfPlane.mk ⟨x, Y⟩ hY := by
  rw [isEmbedding_coe.continuous_iff]
  exact Complex.equivRealProdCLM.symm.continuous.comp
    ((continuous_id.prodMk continuous_const) : Continuous fun x : ℝ => (x, Y))

/-- A point above the level is carried above the level: a homeomorphism commuting with the
translation and joined to the identity by such ones keeps the upper end. -/
theorem map_atImInfty_of_isotopy {G : unitInterval × ℍ → ℍ} (hG : Continuous G)
    (e : unitInterval → ℍ ≃ₜ ℍ) (he : ∀ t z, e t z = G (t, z)) (h0 : ∀ z, e 0 z = z)
    (hT : ∀ t z, e t ((1 : ℝ) +ᵥ z) = (1 : ℝ) +ᵥ e t z) :
    map (e 1) atImInfty = atImInfty := by
  have hTn : ∀ (t : unitInterval) (n : ℤ) (z : ℍ), e t ((n : ℝ) +ᵥ z) = (n : ℝ) +ᵥ e t z := by
    intro t n
    induction n using Int.induction_on with
    | zero => simp
    | succ n ih =>
      intro z
      rw [Int.cast_add, Int.cast_one, add_comm, add_vadd, add_vadd, hT, ih]
    | pred n ih =>
      intro z
      refine vadd_left_cancel (1 : ℝ) ?_
      rw [← hT, vadd_vadd, vadd_vadd]
      simpa using ih z
  have hTn' : ∀ (t : unitInterval) (n : ℤ) (z : ℍ),
      (e t).symm ((n : ℝ) +ᵥ z) = (n : ℝ) +ᵥ (e t).symm z := fun t n z => (e t).injective <| by
    rw [(e t).apply_symm_apply, hTn, (e t).apply_symm_apply]
  have hline : ∀ (Y : ℝ) (hY : 0 < Y) (z : ℍ), z.im = Y → ∃ n : ℤ, ∃ x ∈ Set.Icc (0 : ℝ) 1,
      z = (n : ℝ) +ᵥ UpperHalfPlane.mk ⟨x, Y⟩ hY := by
    intro Y hY z hz
    refine ⟨⌊z.re⌋, Int.fract z.re, ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, ?_⟩
    exact UpperHalfPlane.ext (Complex.ext (by simp [Int.floor_add_fract]) (by simpa using hz))
  -- high points come from high points
  have hback : ∀ Y : ℝ, 0 < Y → ∃ M, ∀ w : ℍ, M < w.im → Y < ((e 1).symm w).im := by
    intro Y hY
    let γ : unitInterval × Set.Icc (0 : ℝ) 1 → ℝ := fun q =>
      (G (q.1, UpperHalfPlane.mk ⟨q.2, Y⟩ hY)).im
    have hγ : Continuous γ := by
      refine continuous_im.comp (hG.comp (continuous_fst.prodMk ?_))
      exact (continuous_line hY).comp (continuous_subtype_val.comp continuous_snd)
    obtain ⟨M, hM⟩ := (isCompact_range hγ).bddAbove
    refine ⟨max M 0, ?_⟩
    have hM0 : (0 : ℝ) ≤ max M 0 := le_max_right _ _
    set w₀ : ℍ := UpperHalfPlane.mk ⟨0, max M 0 + 1⟩ (show (0 : ℝ) < max M 0 + 1 by linarith)
    set U : Set ℍ := {w | max M 0 < w.im}
    have hU : IsPreconnected U := by
      rw [isEmbedding_coe.toIsInducing.isPreconnected_image.symm]
      have : (↑) '' U = {c : ℂ | max M 0 < c.im} := by
        ext c
        exact ⟨by rintro ⟨w, hw, rfl⟩; exact hw,
          fun hc => ⟨⟨c, lt_of_le_of_lt hM0 hc⟩, hc, rfl⟩⟩
      rw [this]
      exact (convex_halfSpace_im_gt _).isPreconnected
    have havoid : ∀ t w, w ∈ U → ((e t).symm w).im ≠ Y := by
      intro t w hw hwY
      obtain ⟨n, x, hx, hxe⟩ := hline Y hY _ hwY
      have hwim : w.im = γ (t, ⟨x, hx⟩) := by
        rw [← (e t).apply_symm_apply w, hxe, hTn]
        simp [γ, he]
      have := hM ⟨(t, ⟨x, hx⟩), rfl⟩
      have : max M 0 < w.im := hw
      have := le_max_left M 0
      linarith
    have hside : ∀ t, (∀ w ∈ U, Y < ((e t).symm w).im) ∨ ∀ w ∈ U, ((e t).symm w).im < Y := by
      intro t
      by_contra hc
      push Not at hc
      obtain ⟨⟨a, ha, ha'⟩, b, hb, hb'⟩ := hc
      obtain ⟨c, hc, hce⟩ := hU.intermediate_value ha hb
        (continuous_im.comp (e t).symm.continuous).continuousOn ⟨ha', hb'⟩
      exact havoid t c hc hce
    have hw₀ : w₀ ∈ U := show max M 0 < max M 0 + 1 by linarith
    set C : Set unitInterval := {t | ∃ z : ℍ, Y < z.im ∧ max M 0 < (G (t, z)).im}
    set D : Set unitInterval := {t | ∃ z : ℍ, z.im < Y ∧ max M 0 < (G (t, z)).im}
    have hopen : ∀ P : ℍ → Prop, IsOpen {t | ∃ z : ℍ, P z ∧ max M 0 < (G (t, z)).im} := fun P => by
      rw [show {t | ∃ z : ℍ, P z ∧ max M 0 < (G (t, z)).im} =
        ⋃ z ∈ {z | P z}, (fun t => (G (t, z)).im) ⁻¹' Set.Ioi (max M 0) by
          ext t; simp only [Set.mem_iUnion, Set.mem_preimage, Set.mem_Ioi, Set.mem_ofPred_eq, exists_prop]]
      exact isOpen_biUnion fun z _ => isOpen_Ioi.preimage
        (continuous_im.comp (hG.comp (continuous_id.prodMk continuous_const)))
    have hcd : Cᶜ = D := by
      ext t
      constructor
      · intro ht
        rcases hside t with h | h
        · exact absurd ⟨_, h w₀ hw₀, by rw [← he, (e t).apply_symm_apply]; exact hw₀⟩ ht
        · exact ⟨_, h w₀ hw₀, by rw [← he, (e t).apply_symm_apply]; exact hw₀⟩
      · rintro ⟨a, ha, ha'⟩ ⟨b, hb, hb'⟩
        rw [← he] at ha' hb'
        rcases hside t with h | h
        · have := h _ ha'; rw [(e t).symm_apply_apply] at this; linarith
        · have := h _ hb'; rw [(e t).symm_apply_apply] at this; linarith
    have hC : IsClopen C := ⟨isOpen_compl_iff.1 (hcd ▸ hopen _), hopen _⟩
    rcases isClopen_iff.1 hC with hC' | hC'
    · exfalso
      have hz : (0 : unitInterval) ∈ C := by
        refine ⟨UpperHalfPlane.mk ⟨0, max M 0 + Y + 1⟩
          (show (0 : ℝ) < max M 0 + Y + 1 by linarith), ?_, ?_⟩
        · show Y < max M 0 + Y + 1; linarith
        · rw [← he, h0]; show max M 0 < max M 0 + Y + 1; linarith
      rw [hC'] at hz
      exact hz
    · intro w hw
      obtain ⟨z, hz, hz'⟩ : (1 : unitInterval) ∈ C := hC' ▸ Set.mem_univ _
      rcases hside 1 with h | h
      · exact h w hw
      · rw [← he] at hz'
        have := h _ hz'
        rw [(e 1).symm_apply_apply] at this
        linarith
  refine le_antisymm ?_ ?_
  · refine tendsto_comap_iff.2 (tendsto_atTop.2 fun Y => ?_)
    set Y' := max Y 1
    have hY' : 0 < Y' := lt_of_lt_of_le one_pos (le_max_right _ _)
    obtain ⟨B, hB⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
      (f := fun x => ((e 1).symm (UpperHalfPlane.mk ⟨x, Y'⟩ hY')).im)
      (continuous_im.comp ((e 1).symm.continuous.comp (continuous_line hY'))).continuousOn
    obtain ⟨M, hM⟩ := hback (max B 1) (lt_of_lt_of_le one_pos (le_max_right _ _))
    set V : Set ℍ := {z | max B 1 < z.im}
    have hV : IsPreconnected V := by
      rw [isEmbedding_coe.toIsInducing.isPreconnected_image.symm]
      have : (↑) '' V = {c : ℂ | max B 1 < c.im} := by
        ext c
        exact ⟨by rintro ⟨w, hw, rfl⟩; exact hw,
          fun hc => ⟨⟨c, (lt_of_lt_of_le one_pos (le_max_right B 1)).trans hc⟩, hc, rfl⟩⟩
      rw [this]
      exact (convex_halfSpace_im_gt _).isPreconnected
    filter_upwards [preimage_mem_comap (Ioi_mem_atTop (max B 1))] with z (hz : max B 1 < z.im)
    refine (le_max_left Y 1).trans (not_lt.1 fun hlt : (e 1 z).im < Y' => ?_)
    set w : ℍ := UpperHalfPlane.mk ⟨0, max M Y' + 1⟩
      (show (0 : ℝ) < max M Y' + 1 by linarith [le_max_right M Y']) with hw
    have hwV : (e 1).symm w ∈ V := hM w (show M < max M Y' + 1 by linarith [le_max_left M Y'])
    obtain ⟨u, hu, hu'⟩ := hV.intermediate_value hz hwV
      (continuous_im.comp (e 1).continuous).continuousOn
      (show Y' ∈ Set.Icc (e 1 z).im (e 1 ((e 1).symm w)).im by
        rw [(e 1).apply_symm_apply]
        exact ⟨hlt.le, show Y' ≤ max M Y' + 1 by linarith [le_max_right M Y']⟩)
    obtain ⟨n, x, hx, hxe⟩ := hline Y' hY' (e 1 u) hu'
    have hBx := hB x hx
    have : u.im = ((e 1).symm (UpperHalfPlane.mk ⟨x, Y'⟩ hY')).im := by
      rw [← (e 1).symm_apply_apply u, hxe, hTn', vadd_im]
    rw [Real.norm_eq_abs, ← this, abs_of_pos u.im_pos] at hBx
    have : max B 1 < u.im := hu
    have := le_max_left B 1
    linarith
  · intro A hA
    obtain ⟨Y, hY⟩ := (atImInfty_mem _).1 (mem_map.1 hA)
    obtain ⟨M, hM⟩ := hback (max Y 1) (lt_of_lt_of_le one_pos (le_max_right _ _))
    refine (atImInfty_mem _).2 ⟨M + 1, fun w hw => ?_⟩
    have := hY ((e 1).symm w) ((le_max_left _ _).trans (hM w (by linarith)).le)
    rwa [Set.mem_preimage, (e 1).apply_symm_apply] at this

/-- A homeomorphism isotopic to the identity lifts to one that keeps every cusp. -/
theorem exists_lift_of_isotopic {S : Type*} [TopologicalSpace S] {p : ℍ → S}
    (hp : IsFiniteAreaUniformization p) {h : S ≃ₜ S} (hh : h.IsotopicB (Homeomorph.refl S)) :
    ∃ G : ℍ ≃ₜ ℍ, (∀ z, p (G z) = h (p z)) ∧
      ∀ φ, IsPeriodicChart p φ → map G (top φ) = top φ := by
  have cov := FiniteAreaSanity.isCoveringMap hp
  obtain ⟨⟨Δ, -, hq, hloc, hf⟩, -⟩ := hp
  obtain ⟨F⟩ := hh
  set H : C(unitInterval × ℍ, S) :=
    ⟨fun q => F (unitInterval.symm q.1, p q.2), by fun_prop⟩ with hH
  have H0 : ∀ a, H (0, a) = p ((ContinuousMap.id ℍ) a) := fun a => by
    simp only [hH, ContinuousMap.coe_mk, unitInterval.symm_zero]
    exact F.apply_one _
  set L := cov.liftHomotopy H (ContinuousMap.id ℍ) H0 with hLdef
  have hL : ∀ q, p (L q) = F (unitInterval.symm q.1, p q.2) :=
    congrFun (cov.liftHomotopy_lifts H (ContinuousMap.id ℍ) H0)
  have hL0 : ∀ z, L (0, z) = z := cov.liftHomotopy_zero H (ContinuousMap.id ℍ) H0
  have hhom : ∀ t, IsHomeomorph fun x => F (unitInterval.symm t, x) := fun t => F.prop' _
  have hLc : ∀ t, Continuous fun z => L (t, z) := fun t => by fun_prop
  have hinv : ∀ t, Function.Bijective fun z => L (t, z) := by
    intro t
    set k := (hhom t).homeomorph
    obtain ⟨M, ⟨hM0, hM⟩, -⟩ := cov.existsUnique_continuousMap_lifts
      (A := ℍ) ⟨fun z => k.symm (p z), k.symm.continuous.comp cov.continuous⟩
      (L (t, UpperHalfPlane.I)) UpperHalfPlane.I
      (by simp [hL]; exact (k.symm_apply_apply _).symm)
    have hMp : ∀ z, p (M z) = k.symm (p z) := congrFun hM
    have hleft : (fun z => M (L (t, z))) = id := by
      refine cov.eq_of_comp_eq (M.continuous.comp (hLc t)) continuous_id ?_ UpperHalfPlane.I hM0
      funext z
      simp only [Function.comp_apply, hMp, hL]
      exact k.symm_apply_apply _
    have hright : (fun z => L (t, M z)) = id := by
      refine cov.eq_of_comp_eq ((hLc t).comp M.continuous) continuous_id ?_
        (L (t, UpperHalfPlane.I)) (by simp [hM0])
      funext z
      simp only [Function.comp_apply, hL, hMp]
      exact k.apply_symm_apply _
    exact ⟨Function.LeftInverse.injective (g := M) (congrFun hleft), fun z => ⟨M z, congrFun hright z⟩⟩
  have hlocal : ∀ t, IsLocalHomeomorph fun z => L (t, z) := by
    intro t
    refine IsLocalHomeomorph.of_comp (g := p) ?_ hloc (hLc t)
    rw [show p ∘ (fun z => L (t, z)) = (fun x => F (unitInterval.symm t, x)) ∘ p from
      funext fun z => hL (t, z)]
    exact (hhom t).homeomorph.isLocalHomeomorph.comp hloc
  let e : unitInterval → ℍ ≃ₜ ℍ := fun t =>
    (Equiv.ofBijective _ (hinv t)).toHomeomorphOfContinuousOpen (hLc t) (hlocal t).isOpenMap
  refine ⟨e 1, fun z => (hL (1, z)).trans (by
    simp only [unitInterval.symm_one]; exact F.apply_zero _), fun φ hφ => ?_⟩
  let G : unitInterval × ℍ → ℍ := fun q => φ.symm (L (q.1, φ q.2))
  have hG : Continuous G := φ.symm.continuous.comp
    (L.continuous.comp (continuous_fst.prodMk (φ.continuous.comp continuous_snd)))
  let e' : unitInterval → ℍ ≃ₜ ℍ := fun t =>
    (φ.toHomeomorph.trans (e t)).trans φ.symm.toHomeomorph
  have hT : ∀ t z, e' t ((1 : ℝ) +ᵥ z) = (1 : ℝ) +ᵥ e' t z := by
    intro t z
    set τ : ℍ → ℍ := fun u => φ ((1 : ℝ) +ᵥ φ.symm u) with hτ
    have hτc : Continuous τ := φ.continuous.comp
      ((isometry_real_vadd 1).continuous.comp φ.symm.continuous)
    have hτp : ∀ u, p (τ u) = p u := fun u =>
      (hφ (φ.symm u)).trans (congrArg p (φ.apply_symm_apply u))
    have key : (fun q : unitInterval × ℍ => L (q.1, τ q.2)) = fun q => τ (L q) := by
      refine cov.eq_of_comp_eq (L.continuous.comp (continuous_fst.prodMk
        (hτc.comp continuous_snd))) (hτc.comp L.continuous) ?_ (0, UpperHalfPlane.I)
        (by simp [hL0])
      funext q
      simp [hL, hτp]
    have h1 := congrFun key (t, φ z)
    simp only [hτ, φ.symm_apply_apply] at h1
    exact φ.injective ((φ.apply_symm_apply _).trans (h1.trans rfl))
  have hmap := map_atImInfty_of_isotopy hG e' (fun t z => rfl)
    (fun z => (congrArg φ.symm (hL0 (φ z))).trans (φ.symm_apply_apply z)) hT
  calc map (e 1) (top φ) = map (φ ∘ e' 1) atImInfty := by
        rw [top, Filter.map_map]
        exact congrArg (fun f => map f atImInfty) (funext fun z => (φ.apply_symm_apply _).symm)
    _ = top φ := by rw [← Filter.map_map, hmap]; rfl

/-- Representatives of one point of the Teichmüller space have the same cusps. -/
theorem sameCusps_of_mk_eq {S : Type*} [TopologicalSpace S]
    {p q : {p : ℍ → S // IsFiniteAreaUniformization p}}
    (hpq : Quot.mk (IsotopicMetrics (S := S)) p = Quot.mk _ q) : SameCusps p.1 q.1 := by
  have hgen := Quot.eqvGen_exact hpq
  clear hpq
  induction hgen with
  | rel a b hab =>
    obtain ⟨h, g, hh, e⟩ := hab
    obtain ⟨G, hG, hGm⟩ := exists_lift_of_isotopic a.2 hh
    refine ⟨G.symm.trans g.toHomeomorph, g, fun z => ?_, fun x y => ?_, fun φ hφ => ?_⟩
    · show b.1 (g (G.symm z)) = a.1 z
      rw [← show h (a.1 (G.symm z)) = b.1 (g (G.symm z)) from congrFun e _, ← hG,
        G.apply_symm_apply]
    · rw [← show h (a.1 x) = b.1 (g x) from congrFun e _,
        ← show h (a.1 y) = b.1 (g y) from congrFun e _, h.injective.eq_iff]
    · have : map G.symm (top φ) = top φ := by
        conv_lhs => rw [← hGm φ hφ]
        rw [Filter.map_map]
        simp [Function.comp_def]
      calc map (G.symm.trans g.toHomeomorph) (top φ) = map g (map G.symm (top φ)) :=
            Filter.map_map.symm
        _ = top (φ.trans g) := by rw [this, top, Filter.map_map]; rfl
  | refl a =>
    exact ⟨Homeomorph.refl ℍ, IsometryEquiv.refl ℍ, fun z => rfl, fun x y => Iff.rfl,
      fun φ _ => Filter.map_id⟩
  | symm a b _ ih =>
    obtain ⟨K, g, hK, hper, hmap⟩ := ih
    refine ⟨K.symm, g.symm, fun z => by rw [← hK, K.apply_symm_apply],
      fun x y => by simpa using (hper (g.symm x) (g.symm y)).symm, fun φ hφ => ?_⟩
    · have hφ' : IsPeriodicChart a.1 (φ.trans g.symm) := fun z =>
        (hper _ _).1 (by simpa using hφ z)
      have := hmap _ hφ'
      rw [show ((φ.trans g.symm).trans g) = φ from IsometryEquiv.ext fun z => by simp] at this
      rw [← this, Filter.map_map]
      simp [Function.comp_def]
  | trans a b d _ _ ih₁ ih₂ =>
    obtain ⟨K, g, hK, hper, hmap⟩ := ih₁
    obtain ⟨K', g', hK', hper', hmap'⟩ := ih₂
    refine ⟨K.trans K', g.trans g', fun z => (hK' _).trans (hK z),
      fun x y => (hper' _ _).trans (hper x y), fun φ hφ => ?_⟩
    · calc map (K.trans K') (top φ) = map K' (map K (top φ)) :=
            Filter.map_map.symm
        _ = top (φ.trans (g.trans g')) := by
          rw [hmap φ hφ, hmap' (φ.trans g) fun z => (hper _ _).2 (hφ z)]; rfl

/-- The cosine of the distance, in coordinates. -/
theorem cosh_dist_mul (z x : ℍ) : Real.cosh (dist z x) * (2 * z.im * x.im) =
    (z.re - x.re) ^ 2 + z.im ^ 2 + x.im ^ 2 := by
  have := z.im_pos
  have := x.im_pos
  rw [UpperHalfPlane.cosh_dist, Complex.dist_eq, Complex.sq_norm, Complex.normSq_apply]
  simp
  field_simp
  ring

/-- The ratio of the heights of two points is read off from their distances to a far point. -/
theorem tendsto_cosh_div {α : Type*} {l : Filter α} (z z' : ℍ) {x : α → ℍ}
    (hx : Tendsto x l atImInfty) :
    Tendsto (fun a => Real.cosh (dist z (x a)) / Real.cosh (dist z' (x a))) l
      (𝓝 (z'.im / z.im)) := by
  have hv : Tendsto (fun a => (x a).im) l atTop := (tendsto_comap_iff (g := UpperHalfPlane.im)).1 hx
  have hy := z.im_pos
  have hy' := z'.im_pos
  set N : ℍ → α → ℝ := fun w a => (w.re - (x a).re) ^ 2 + w.im ^ 2 + (x a).im ^ 2 with hN
  have hNpos : ∀ w a, 0 < N w a := fun w a => by have := (x a).im_pos; simp only [hN]; positivity
  suffices h : Tendsto (fun a => N z a / N z' a) l (𝓝 1) by
    refine ((h.mul_const (z'.im / z.im)).congr fun a => ?_).trans (by rw [one_mul])
    have := (x a).im_pos
    have := hNpos z' a
    have := Real.cosh_pos (dist z' (x a))
    simp only [hN, ← cosh_dist_mul]
    field_simp
  set A := |z'.re - z.re|
  set B := (z'.re - z.re) ^ 2 + |z.im ^ 2 - z'.im ^ 2|
  have hb : ∀ a, ‖N z a / N z' a - 1‖ ≤ A / (x a).im + B / ((x a).im * (x a).im) := by
    intro a
    have hva := (x a).im_pos
    have hN' := hNpos z' a
    set u := z'.re - (x a).re with hu
    have h1 : |N z a - N z' a| ≤ 2 * A * |u| + B := by
      rw [show N z a - N z' a = -2 * (z'.re - z.re) * u + (z'.re - z.re) ^ 2 +
        (z.im ^ 2 - z'.im ^ 2) by simp only [hN, hu]; ring, abs_le]
      have e1 : |-2 * (z'.re - z.re) * u| = 2 * A * |u| := by
        rw [abs_mul, abs_mul]; norm_num [A]
      constructor <;> nlinarith [abs_le.1 e1.le, le_abs_self (z.im ^ 2 - z'.im ^ 2),
        neg_abs_le (z.im ^ 2 - z'.im ^ 2), sq_nonneg (z'.re - z.re)]
    have h2 : 2 * |u| * (x a).im ≤ N z' a := by
      simp only [hN]
      nlinarith [sq_nonneg (|u| - (x a).im), sq_abs u, sq_nonneg z'.im]
    have h3 : (x a).im * (x a).im ≤ N z' a := by
      simp only [hN]
      nlinarith [sq_nonneg (z'.re - (x a).re), sq_nonneg z'.im]
    rw [div_sub_one hN'.ne', Real.norm_eq_abs, abs_div, abs_of_pos hN']
    refine (div_le_div_of_nonneg_right h1 hN'.le).trans ?_
    rw [add_div]
    refine add_le_add ?_ (div_le_div_of_nonneg_left (by positivity) (by positivity) h3)
    rw [div_le_div_iff₀ hN' hva]
    nlinarith [abs_nonneg (z'.re - z.re)]
  refine tendsto_iff_norm_sub_tendsto_zero.2 ?_
  refine squeeze_zero (fun a => norm_nonneg _) hb ?_
  simpa using (tendsto_const_nhds.div_atTop hv).add
    (tendsto_const_nhds.div_atTop (hv.atTop_mul_atTop₀ hv))

/-- An isometry that sends some curve that rises to infinity to such a curve scales the heights
and the real parts by one factor. -/
theorem exists_scale (ψ : ℍ ≃ᵢ ℍ) {x : ℝ → ℍ} {l : Filter ℝ} [l.NeBot]
    (hx : Tendsto x l atImInfty) (hx' : Tendsto (fun s => ψ (x s)) l atImInfty) :
    ∃ d : ℝ, d ≠ 0 ∧ (∀ z, (ψ z).im = |d| * z.im) ∧ ∀ t z, ψ (t +ᵥ z) = (d * t) +ᵥ ψ z := by
  set c := (ψ UpperHalfPlane.I).im
  have hc : 0 < c := (ψ UpperHalfPlane.I).im_pos
  have him : ∀ z, (ψ z).im = c * z.im := by
    intro z
    have h1 := tendsto_cosh_div z UpperHalfPlane.I hx
    have h2 := tendsto_cosh_div (ψ z) (ψ UpperHalfPlane.I) hx'
    simp only [IsometryEquiv.dist_eq] at h2
    have h := tendsto_nhds_unique h1 h2
    have := z.im_pos
    have := (ψ z).im_pos
    rw [I_im] at h
    field_simp at h
    linarith
  have hre : ∀ z w, ((ψ z).re - (ψ w).re) ^ 2 = c ^ 2 * (z.re - w.re) ^ 2 := by
    intro z w
    have h1 := cosh_dist_mul z w
    have h2 := cosh_dist_mul (ψ z) (ψ w)
    rw [IsometryEquiv.dist_eq, him, him] at h2
    linear_combination -h2 + c ^ 2 * h1
  set d := (ψ ((1 : ℝ) +ᵥ UpperHalfPlane.I)).re - (ψ UpperHalfPlane.I).re with hd
  have hd2 : d ^ 2 = c ^ 2 := by rw [hd, hre]; simp
  have hd0 : d ≠ 0 := fun h => by rw [h] at hd2; nlinarith
  have habs : |d| = c := by rw [← Real.sqrt_sq_eq_abs, hd2, Real.sqrt_sq hc.le]
  have haff : ∀ z, (ψ z).re = (ψ UpperHalfPlane.I).re + d * z.re := by
    intro z
    have h1 := hre z UpperHalfPlane.I
    have h2 := hre z ((1 : ℝ) +ᵥ UpperHalfPlane.I)
    simp [I_re] at h1 h2
    have : ((ψ z).re - (ψ UpperHalfPlane.I).re) * d = d * z.re * d := by
      linear_combination (h1 - h2) / 2 - (2 * z.re - 1) / 2 * hd2
    have := mul_right_cancel₀ hd0 this
    linarith
  refine ⟨d, hd0, fun z => by rw [habs, him], fun t z => UpperHalfPlane.ext (Complex.ext ?_ ?_)⟩
  · change (ψ (t +ᵥ z)).re = ((d * t) +ᵥ ψ z).re
    rw [vadd_re, haff, haff z, vadd_re]; ring
  · change (ψ (t +ᵥ z)).im = ((d * t) +ᵥ ψ z).im
    rw [vadd_im, him, vadd_im, him]

/-- No shorter translation is a symmetry in the chart. -/
def IsPrimitiveChart {S : Type*} (p : ℍ → S) (φ : ℍ ≃ᵢ ℍ) : Prop :=
  ∀ t ∈ Set.Ioo (0 : ℝ) 1, ∃ z : ℍ, p (φ (t +ᵥ z)) ≠ p (φ z)

/-- Two primitive charts of one cusp of one end of a curve measure the same heights. -/
theorem im_eq_of_charts {S : Type*} {p : ℍ → S} {φ₁ φ₂ : ℍ ≃ᵢ ℍ} (h₁ : IsPeriodicChart p φ₁)
    (h₁' : IsPrimitiveChart p φ₁) (h₂ : IsPeriodicChart p φ₂) (h₂' : IsPrimitiveChart p φ₂)
    {x : ℝ → ℍ} {l : Filter ℝ} [l.NeBot] (hx₁ : Tendsto (fun s => φ₁.symm (x s)) l atImInfty)
    (hx₂ : Tendsto (fun s => φ₂.symm (x s)) l atImInfty) (z : ℍ) :
    (φ₁.symm z).im = (φ₂.symm z).im := by
  set ψ := φ₁.trans φ₂.symm
  obtain ⟨d, hd, him, htr⟩ := exists_scale ψ hx₁ (by simpa [ψ] using hx₂)
  have key : ∀ w, p (φ₂ (d +ᵥ w)) = p (φ₂ w) := fun w => by
    have := h₁ (ψ.symm w)
    have e := htr 1 (ψ.symm w)
    rw [mul_one, ψ.apply_symm_apply] at e
    simpa [← e, ψ] using this
  have hle : 1 ≤ |d| := by
    by_contra hlt
    obtain ⟨w, hw⟩ := h₂' |d| ⟨abs_pos.2 hd, not_le.1 hlt⟩
    rcases abs_choice d with e | e <;> rw [e] at hw
    · exact hw (key w)
    · exact hw ((key _).symm.trans (by rw [vadd_vadd, add_neg_cancel, zero_vadd]))
  have hge : |d| ≤ 1 := by
    by_contra hlt
    have hinv : |1 / d| ∈ Set.Ioo (0 : ℝ) 1 := by
      rw [abs_div, abs_one]
      exact ⟨by positivity, (div_lt_one (abs_pos.2 hd)).2 (not_le.1 hlt)⟩
    have key' : ∀ u, p (φ₁ ((1 / d) +ᵥ u)) = p (φ₁ u) := fun u => by
      have e := htr (1 / d) u
      rw [mul_one_div, div_self hd] at e
      have := congrArg (fun v => p (φ₂ v)) e
      simpa [ψ, h₂ _] using this
    obtain ⟨u, hu⟩ := h₁' _ hinv
    rcases abs_choice (1 / d) with e | e <;> rw [e] at hu
    · exact hu (key' u)
    · exact hu ((key' _).symm.trans (by rw [vadd_vadd, add_neg_cancel, zero_vadd]))
  have := him (φ₁.symm z)
  simp only [ψ, IsometryEquiv.trans_apply, φ₁.apply_symm_apply, le_antisymm hge hle, one_mul] at this
  exact this.symm

/-- A unit speed geodesic from the cusp `0` to the cusp `∞` is the axis. -/
theorem eq_axisPoint {w : ℝ → ℍ} (hw : Isometry w)
    (h0 : Tendsto (fun t => zeroCoord⁻¹ • w t) atBot atImInfty)
    (h1 : Tendsto (fun t => inftyCoord⁻¹ • w t) atTop atImInfty) :
    ∃ L, ∀ t, w t = axisPoint (L + t) := by
  have hexp : ∀ {u : ℝ → ℍ}, Isometry u → Tendsto u atTop atImInfty →
      ∀ s, (u s).im = (u 0).im * Real.exp s := by
    intro u hu hu' s
    have h := tendsto_cosh_div (u 0) (u s) hu'
    have e : Tendsto (fun T => Real.cosh (dist (u 0) (u T)) / Real.cosh (dist (u s) (u T)))
        atTop (𝓝 (Real.exp s)) := by
      simp only [hu.dist_eq, Real.dist_eq, Real.cosh_abs]
      have hlim : Tendsto (fun T : ℝ => (1 + Real.exp (-2 * T)) /
          (Real.exp (-s) + Real.exp (s - 2 * T))) atTop (𝓝 ((1 + 0) / (Real.exp (-s) + 0))) := by
        refine ((tendsto_const_nhds.add ?_).div (tendsto_const_nhds.add ?_) (by positivity))
        · exact Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by norm_num))
        · refine Real.tendsto_exp_atBot.comp (tendsto_atBot_add_const_left _ s ?_)
          exact tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop two_pos)
      rw [show (1 + 0) / (Real.exp (-s) + 0) = Real.exp s by simp [Real.exp_neg]] at hlim
      refine hlim.congr fun T => ?_
      simp only [Real.cosh_eq, zero_sub, neg_neg, neg_sub]
      rw [show -2 * T = -T + -T by ring, show -s = (T - s) + -T by ring,
        show s - 2 * T = (s - T) + -T by ring, show (1 : ℝ) = Real.exp (T + -T) by simp]
      simp only [Real.exp_add]
      field_simp
      ring
    have hq := tendsto_nhds_unique h e
    rw [div_eq_iff (u 0).im_pos.ne'] at hq
    rw [hq, mul_comm]
  have hi : ∀ z : ℍ, (inftyCoord⁻¹ • z).im = z.im / 2 := fun z => by
    have := coe_inftyCoord_smul (inftyCoord⁻¹ • z)
    rw [smul_inv_smul] at this
    have h2 := congrArg Complex.im this
    simp at h2
    linarith
  have hz : ∀ z : ℍ, (zeroCoord⁻¹ • z).im = (FiniteAreaSanity.turn • z).im / 2 := fun z => by
    rw [← hi, ← zero_turn z]
  have h1' : Tendsto w atTop atImInfty :=
    tendsto_comap_iff.2 (((((tendsto_comap_iff (g := UpperHalfPlane.im)).1 h1).congr fun t => hi _).atTop_mul_const two_pos).congr
      fun t => by simp)
  have hu : Isometry fun t => FiniteAreaSanity.turn • w (-t) :=
    (isometry_smul ℍ FiniteAreaSanity.turn).comp (hw.comp (IsometryEquiv.neg ℝ).isometry)
  have h0' : Tendsto (fun t => FiniteAreaSanity.turn • w (-t)) atTop atImInfty :=
    tendsto_comap_iff.2 ((((((tendsto_comap_iff (g := UpperHalfPlane.im)).1 h0).congr fun t => hz _).comp
      tendsto_neg_atTop_atBot).atTop_mul_const two_pos).congr fun t => by simp)
  have hA := hexp hw h1'
  have hB := hexp hu h0'
  have hy := (w 0).im_pos
  have hre : ∀ t, (w t).re = (w 0).re := by
    intro t
    have h := cosh_dist_mul (w t) (w 0)
    rw [hw.dist_eq, Real.dist_eq, sub_zero, Real.cosh_abs, hA t, Real.cosh_eq, Real.exp_neg] at h
    field_simp at h
    nlinarith [Real.exp_pos t, sq_nonneg ((w t).re - (w 0).re)]
  have hx : (w 0).re = 0 := by
    have hnorm : ∀ z : ℍ, (FiniteAreaSanity.turn • z).im = z.im / (z.re ^ 2 + z.im ^ 2) := fun z => by
      rw [← coe_im, coe_turn_smul]
      simp [Complex.normSq_apply, neg_div, pow_two]
    have e := hB (-1)
    simp only [neg_neg, neg_zero] at e
    rw [hnorm, hnorm, hre, hA 1, Real.exp_neg] at e
    have he : (1 : ℝ) < Real.exp 1 := by simpa using Real.exp_lt_exp.2 one_pos
    have hp1 : (0 : ℝ) < (w 0).re ^ 2 + ((w 0).im * Real.exp 1) ^ 2 := by positivity
    have hp0 : (0 : ℝ) < (w 0).re ^ 2 + (w 0).im ^ 2 := by positivity
    field_simp at e
    have : (Real.exp 1 ^ 2 - 1) * ((w 0).re * (w 0).re) = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h
    · nlinarith
    · exact mul_self_eq_zero.1 h
  refine ⟨Real.log (w 0).im, fun t => UpperHalfPlane.ext (Complex.ext ?_ ?_)⟩
  · show (w t).re = 0
    rw [hre, hx]
  · show (w t).im = Real.exp _
    rw [Real.exp_add, Real.exp_log hy, hA t]

/-- **The signed length of the negative real axis is unique.** -/
theorem eq_of_hasSignedLength_axis {h h₀ : {r : ℝ // 0 < r}} {δ : ℝ}
    (hδ : DecoratedSpace.HasSignedLength (decorated h h₀) negativeAxis δ) :
    δ = Real.log (4 / ((h : ℝ) * h₀)) := by
  obtain ⟨q, hq, a, l, γ, g₀, g₁, q₀, q₁, hmk, hae, har, hla, hc₀, hc₁, hγ, hl₀, hl₁, hγ₀, hγ₁,
    ⟨z₀, hz₀, ez₀⟩, ⟨z₁, hz₁, ez₁⟩⟩ := hδ
  obtain ⟨K, g, hK, hper, hmap⟩ := sameCusps_of_mk_eq
    (p := ⟨planeProj, isFiniteAreaUniformization_planeProj⟩) (q := ⟨q, hq⟩) hmk.symm
  replace hK : ∀ z, q (K z) = planeProj z := hK
  -- the parameter of the axis
  set ψ : ℝ → ℝ := fun t => Real.log (-(a t : ℂ).re) / 2
  have hneg : ∀ t, (a t : ℂ).im = 0 ∧ (a t : ℂ).re < 0 := fun t => by
    have : a t ∈ negativeAxis := har ▸ ⟨t, rfl⟩
    exact this
  have hψa : ∀ t, axisArc (ψ t) = a t := fun t => Subtype.ext <| by
    rw [coe_axisArc, show 2 * ψ t = Real.log (-(a t : ℂ).re) by simp only [ψ]; ring,
      Real.exp_log (by linarith [(hneg t).2]), neg_neg]
    exact Complex.ext rfl (by simpa using (hneg t).1.symm)
  have hψc : Continuous ψ :=
    (((Complex.continuous_re.comp (continuous_subtype_val.comp a.continuous)).neg).log
      fun t => by simpa using (hneg t).2.ne).div_const _
  have hψi : Function.Injective ψ := fun s t e => hae.injective (by rw [← hψa, e, hψa])
  have hψs : Function.Surjective ψ := fun s => by
    obtain ⟨t, ht⟩ : axisArc s ∈ Set.range a := by
      rw [har, ← range_axisArc]; exact ⟨s, rfl⟩
    exact ⟨t, isEmbedding_axisArc.injective ((hψa t).trans ht)⟩
  obtain ⟨⟨Δ, -, -, -, hf⟩, -⟩ := id isFiniteAreaUniformization_planeProj
  obtain ⟨ε, hε, hε0⟩ := (hf (axisPoint (ψ 0)) (K.symm (l 0))).1 <| by
    rw [← hK (K.symm (l 0)), K.apply_symm_apply, hla, ← hψa]; rfl
  have hεp : ∀ z, planeProj (ε • z) = planeProj z := fun z =>
    ((hf z (ε • z)).2 ⟨ε, hε, rfl⟩).symm
  have hlift : (fun t => ε • axisPoint (ψ t)) = fun t => K.symm (l t) := by
    refine (FiniteAreaSanity.isCoveringMap isFiniteAreaUniformization_planeProj).eq_of_comp_eq
      ((continuous_const_smul ε).comp ((isometry_vertical_line 0).continuous.comp hψc))
      (K.symm.continuous.comp l.continuous) (funext fun t => ?_) 0 hε0
    show planeProj (ε • axisPoint (ψ t)) = planeProj (K.symm (l t))
    rw [hεp, ← hK (K.symm (l t)), K.apply_symm_apply, hla, ← hψa]; rfl
  -- the charts at the two ends
  let D : ℍ ≃ᵢ ℍ := (IsometryEquiv.constSMul ε).trans g
  have chart : ∀ (c : SL(2, ℝ)) (u : Puncture incl), IsCuspCoordinate incl planeProj u c →
      ∀ (g' : SL(2, ℝ)) (u' : Puncture incl), IsCuspCoordinate incl q u' g' →
      ∀ {F : Filter ℝ} [F.NeBot], Tendsto (fun t => c⁻¹ • axisPoint (ψ t)) F atImInfty →
      Tendsto (fun t => g'⁻¹ • l t) F atImInfty →
        u' = u ∧ ∀ z, (g'⁻¹ • z).im = (c⁻¹ • D.symm z).im := by
    intro c u hu g' u' hu' F _ hend hend'
    refine ⟨Subtype.ext ?_, fun z => ?_⟩
    · have e1 := hu.1.comp hend
      have e2 := hu'.1.comp hend'
      simp only [Function.comp_def, smul_inv_smul, hla] at e1 e2
      refine tendsto_nhds_unique e2 (e1.congr fun t => congrArg incl ?_)
      exact hψa t
    set φ : ℍ ≃ᵢ ℍ := (IsometryEquiv.constSMul c).trans (IsometryEquiv.constSMul ε)
    have hφ : IsPeriodicChart planeProj φ := fun z => by
      simp only [φ, IsometryEquiv.trans_apply, IsometryEquiv.constSMul_apply, hεp]
      exact hu.2.1 z
    have hφ' : IsPrimitiveChart q (φ.trans g) := fun t ht => by
      obtain ⟨w, hw⟩ := hu.2.2 t ht
      refine ⟨w, fun e => hw ?_⟩
      have := (hper _ _).1 e
      simpa [φ, hεp] using this
    have hlim : Tendsto (fun t => (φ.trans g).symm (l t)) F atImInfty := by
      have h1 : Tendsto (fun t => K.symm (l t)) F (top φ) := by
        rw [← hlift]
        refine ((tendsto_map (f := φ)).comp hend).congr fun t => ?_
        simp [φ]
      have h2 : Tendsto (fun t => K (K.symm (l t))) F (top (φ.trans g)) :=
        hmap φ hφ ▸ tendsto_map.comp h1
      simp only [K.apply_symm_apply] at h2
      have h3 : map (φ.trans g).symm (top (φ.trans g)) = atImInfty := by
        rw [top, Filter.map_map, (φ.trans g).symm_comp_self, Filter.map_id]
      exact h3 ▸ tendsto_map.comp h2
    have := im_eq_of_charts (p := q) (φ₁ := IsometryEquiv.constSMul g') (φ₂ := φ.trans g)
      hu'.2.1 hu'.2.2 (fun z => (hper _ _).2 (hφ z)) hφ'
      (x := l) (by simpa using hend') hlim z
    simpa [φ, D] using this
  have axis0 : Tendsto (fun s => zeroCoord⁻¹ • axisPoint s) atBot atImInfty :=
    tendsto_comap_iff.2 (((Real.tendsto_exp_atTop.comp
      tendsto_neg_atBot_atTop).atTop_div_const two_pos).congr fun s => (zero_im s).symm)
  have axis1 : Tendsto (fun s => inftyCoord⁻¹ • axisPoint s) atTop atImInfty :=
    tendsto_comap_iff.2
      ((Real.tendsto_exp_atTop.atTop_div_const two_pos).congr fun s => (infty_im s).symm)
  have transfer : ∀ {g' c : SL(2, ℝ)} {F : Filter ℝ} {u : ℝ → ℍ},
      (∀ z, (g'⁻¹ • z).im = (c⁻¹ • D.symm z).im) →
      Tendsto (fun t => g'⁻¹ • u t) F atImInfty →
        Tendsto (fun t => c⁻¹ • D.symm (u t)) F atImInfty := fun he hu =>
    tendsto_comap_iff.2 ((tendsto_comap.comp hu).congr fun t => he _)
  have hw : Isometry fun t => D.symm (γ t) := D.symm.isometry.comp hγ
  have hh := h.2
  have hh₀ := h₀.2
  have e0 : ((decorated h h₀).horocycleLength zeroPuncture : ℝ) = h₀ :=
    congrArg Subtype.val (if_pos rfl)
  have e1 : ((decorated h h₀).horocycleLength inftyPuncture : ℝ) = h :=
    congrArg Subtype.val (if_neg inftyPuncture_ne)
  have H0 : (g₀⁻¹ • γ 0).im = 1 / ((decorated h h₀).horocycleLength q₀ : ℝ) := by
    rw [← ez₀, inv_smul_smul]; exact hz₀
  have H1 : (g₁⁻¹ • γ δ).im = 1 / ((decorated h h₀).horocycleLength q₁ : ℝ) := by
    rw [← ez₁, inv_smul_smul]; exact hz₁
  rcases hψc.strictMono_of_inj hψi with hm | hm
  · have o0 : Tendsto ψ atBot atBot := (hm.orderIsoOfSurjective ψ hψs).tendsto_atBot
    have o1 : Tendsto ψ atTop atTop := (hm.orderIsoOfSurjective ψ hψs).tendsto_atTop
    obtain ⟨hu₀, he₀⟩ := chart _ _ isCuspCoordinate_zero _ _ hc₀
      (axis0.comp o0) hl₀
    obtain ⟨hu₁, he₁⟩ := chart _ _ isCuspCoordinate_infty _ _ hc₁
      (axis1.comp o1) hl₁
    obtain ⟨L, hL⟩ := eq_axisPoint hw (transfer he₀ hγ₀) (transfer he₁ hγ₁)
    rw [he₀, hL, zero_im, hu₀, e0, add_zero, Real.exp_neg] at H0
    rw [he₁, hL, infty_im, hu₁, e1, Real.exp_add] at H1
    rw [← Real.log_exp δ]
    congr 1
    field_simp at H0 H1 ⊢
    rw [H0]
    linarith [H1]
  · have hm' : StrictMono fun t => ψ (-t) := fun s t hst => hm (neg_lt_neg hst)
    have o0 : Tendsto ψ atBot atTop := by
      simpa [Function.comp_def] using ((hm'.orderIsoOfSurjective _
        (hψs.comp neg_surjective)).tendsto_atTop).comp tendsto_neg_atBot_atTop
    have o1 : Tendsto ψ atTop atBot := by
      simpa [Function.comp_def] using ((hm'.orderIsoOfSurjective _
        (hψs.comp neg_surjective)).tendsto_atBot).comp tendsto_neg_atTop_atBot
    obtain ⟨hu₀, he₀⟩ := chart _ _ isCuspCoordinate_infty _ _ hc₀
      (axis1.comp o0) hl₀
    obtain ⟨hu₁, he₁⟩ := chart _ _ isCuspCoordinate_zero _ _ hc₁
      (axis0.comp o1) hl₁
    obtain ⟨L, hL⟩ := eq_axisPoint (w := fun t => D.symm (γ (-t)))
      (hw.comp (IsometryEquiv.neg ℝ).isometry)
      ((transfer he₁ hγ₁).comp tendsto_neg_atBot_atTop)
      ((transfer he₀ hγ₀).comp tendsto_neg_atTop_atBot)
    have hL' : ∀ t, D.symm (γ t) = axisPoint (L - t) := fun t => by
      have := hL (-t); simp only [neg_neg] at this; rw [this, sub_eq_add_neg]
    rw [he₀, hL', infty_im, hu₀, e1, sub_zero] at H0
    rw [he₁, hL', zero_im, hu₁, e0, neg_sub, Real.exp_sub] at H1
    rw [← Real.log_exp δ]
    congr 1
    field_simp at H0 H1 ⊢
    nlinarith [H0, H1, Real.exp_pos L]

/-- **The value of `signedLength`**, for the horocycles of length `4` the negative `-log 4`. -/
theorem signedLength_axis (h h₀ : {r : ℝ // 0 < r}) :
    DecoratedSpace.signedLength (decorated h h₀) negativeAxis =
      Real.log (4 / ((h : ℝ) * h₀)) := by
  rw [DecoratedSpace.signedLength,
    show {δ | DecoratedSpace.HasSignedLength (decorated h h₀) negativeAxis δ} =
      {Real.log (4 / ((h : ℝ) * h₀))} from
      Set.ext fun δ => ⟨fun hδ => eq_of_hasSignedLength_axis hδ,
        fun hδ => hδ ▸ hasSignedLength_axis h h₀⟩, csSup_singleton]

/-- Some arc has a negative `signedLength`: the two horocycles at its ends overlap.  A lambda
length, in contrast, is always positive. -/
theorem exists_signedLength_neg :
    ∃ (x : DecoratedSpace Surface.TwicePuncturedPlane.toSphere)
      (A : Set Surface.TwicePuncturedPlane.opens), DecoratedSpace.signedLength x A < 0 :=
  ⟨_, _, (signedLength_axis ⟨4, by norm_num⟩ ⟨4, by norm_num⟩).trans_lt
    (Real.log_neg (by norm_num) (by norm_num))⟩

/-! ### Laws on punctured surfaces -/

section Laws

variable {S Sbar : Type*} [TopologicalSpace S] [TopologicalSpace Sbar] {ι : S → Sbar} {g n : ℕ}

/-- The length of every closed curve is real-analytic. -/
theorem isRealAnalytic_lengthFunction (c : C(Circle, S)) :
    DecoratedSpace.IsRealAnalytic
      fun x : DecoratedSpace ι => FiniteAreaSpace.lengthFunction c x.forget :=
  fun _ => ⟨1, 0, fun _ => c, Fin.elim0, fun v => v.1 0,
    (((ContinuousLinearMap.proj 0).comp
      (ContinuousLinearMap.fst ℝ (Fin 1 → ℝ) (Fin 0 → ℝ))).analyticAt _), .of_forall fun _ => rfl⟩

/-- **Penner's coordinates.**  On a punctured surface the real-analytic functions are the analytic
functions of the lambda lengths on an ideal triangulation. -/
theorem isRealAnalytic_iff_exists_lambdaLength (hS : Surface.IsPuncturedSurface ι g n) {F E : Type*}
    [Fintype E] (T : Surface.IdealTriangulation S F E) {f : DecoratedSpace ι → ℝ} :
    DecoratedSpace.IsRealAnalytic f ↔
      ∃ G : (E → ℝ) → ℝ, AnalyticOnNhd ℝ G {v | ∀ e, 0 < v e} ∧
        ∀ x, f x = G fun e => Real.exp (DecoratedSpace.signedLength x (T.edgeSet e) / 2) :=
  ComparisonTheorems.PennerAnalytic.isRealAnalytic_iff_exists_analyticOnNhd hS T f

/-- **Closed surfaces.**  The real-analytic functions are those that are real-analytic in the
matrices of the deck transformations, which is the standard real-analytic structure of the
Teichmüller space as a space of representations. -/
theorem isRealAnalytic_iff_isMatrixAnalytic_of_compactSpace [CompactSpace S] [T2Space S]
    {f : DecoratedSpace ι → ℝ} :
    DecoratedSpace.IsRealAnalytic f ↔ FurtherNotions.Fricke.IsMatrixAnalytic f :=
  FurtherNotions.Fricke.isRealAnalytic_iff_of_compactSpace

/-- The same on punctured surfaces, with the lengths of the horocycles as further coordinates. -/
theorem isRealAnalytic_iff_isMatrixAnalytic (hS : Surface.IsPuncturedSurface ι g n) {F E : Type*}
    (T : Surface.IdealTriangulation S F E) {f : DecoratedSpace ι → ℝ} :
    DecoratedSpace.IsRealAnalytic f ↔ FurtherNotions.Fricke.IsMatrixAnalytic f :=
  have : T2Space S := hS.isOfType.t2Space
  FurtherNotions.Fricke.isRealAnalytic_iff_isMatrixAnalytic fun c =>
    (ComparisonTheorems.PennerAnalytic.lengthFunction_pos_or_eq_zero hS T c).imp
      (fun h x => h ⟨x, fun _ => ⟨1, one_pos⟩⟩) fun h x => h ⟨x, fun _ => ⟨1, one_pos⟩⟩

/-- The lambda lengths of the arcs of a triangulation are real-analytic. -/
theorem isRealAnalytic_lambdaLength_edgeSet (hS : Surface.IsPuncturedSurface ι g n) {F E : Type*}
    (T : Surface.IdealTriangulation S F E) (e : E) :
    DecoratedSpace.IsRealAnalytic
      fun x : DecoratedSpace ι => Real.exp (DecoratedSpace.signedLength x (T.edgeSet e) / 2) :=
  (Teichmuller.exists_homeomorph_lambdaLength hS T).2.2.1 e

/-- A set has one signed length at most, which is then its `signedLength`. -/
theorem hasSignedLength_unique (hS : Surface.IsPuncturedSurface ι g n) {x : DecoratedSpace ι}
    {A : Set S} {δ : ℝ} (h : DecoratedSpace.HasSignedLength x A δ) :
    DecoratedSpace.signedLength x A = δ ∧
      ∀ δ', DecoratedSpace.HasSignedLength x A δ' → δ' = δ :=
  ⟨h.signedLength_eq hS, fun _ h' => h'.unique hS h⟩

/-- Every arc of a triangulation has a signed length at every point, and only one. -/
theorem existsUnique_hasSignedLength_edgeSet (hS : Surface.IsPuncturedSurface ι g n)
    {F E : Type*} (T : Surface.IdealTriangulation S F E) (x : DecoratedSpace ι) (e : E) :
    ∃! δ, DecoratedSpace.HasSignedLength x (T.edgeSet e) δ :=
  ⟨_, ((Teichmuller.exists_homeomorph_lambdaLength hS T).2.1 x e).1,
    ((Teichmuller.exists_homeomorph_lambdaLength hS T).2.1 x e).2⟩

/-- Ptolemy's relation: when an ideal triangulation is changed by replacing one diagonal of a
quadrilateral by the other, the product of the lambda lengths `exp (δ / 2)` of the two diagonals is
the sum of the two products for opposite sides. -/
theorem exp_signedLength_ptolemy (hS : Surface.IsPuncturedSurface ι g n) {F E : Type*}
    [DecidableEq F] (T T' : Surface.IdealTriangulation S F E) {f₁ f₂ : F} {k₁ k₂ : Fin 3}
    (hne : f₁ ≠ f₂) (hflip : T.IsDiagonalExchange T' f₁ k₁ f₂ k₂) (x : DecoratedSpace ι) :
    let lam : Set S → ℝ := fun A => Real.exp (DecoratedSpace.signedLength x A / 2)
    lam (T.edgeSet (T.side f₁ k₁)) * lam (T'.edgeSet (T.side f₁ k₁)) =
      lam (T.edgeSet (T.side f₁ (k₁ + 1))) * lam (T.edgeSet (T.side f₂ (k₂ + 1))) +
        lam (T.edgeSet (T.side f₁ (k₁ + 2))) * lam (T.edgeSet (T.side f₂ (k₂ + 2))) := by
  have h := (DecoratedSpace.ptolemy_of_isDiagonalExchange hS T T' hne hflip x).1
  have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt zero_le_two
  intro lam
  simp only [mul_mul_mul_comm (Real.sqrt 2), h2, ← mul_add] at h
  exact mul_left_cancel₀ two_ne_zero h

/-- The limit of a homeomorphism at a puncture is unique. -/
theorem punctureMap_unique (hS : Surface.IsPuncturedSurface ι g n) (h : S ≃ₜ S)
    {q q' : Puncture ι} (hq : Tendsto (fun s => ι (h s)) (comap ι (𝓝 q.1)) (𝓝 q'.1)) :
    DecoratedSpace.punctureMap ι h q = q' :=
  DecoratedSpace.punctureMap_eq hS hq

/-- Composites act by composites, and every homeomorphism by a bijection. -/
theorem map_trans_bijective (hS : Surface.IsPuncturedSurface ι g n) (h h' : S ≃ₜ S)
    (x : DecoratedSpace ι) :
    DecoratedSpace.map (h.trans h') x = DecoratedSpace.map h' (DecoratedSpace.map h x) ∧
      Function.Bijective (DecoratedSpace.map (ι := ι) h) :=
  ⟨DecoratedSpace.map_trans hS h h' x,
    Function.bijective_iff_has_inverse.2 ⟨DecoratedSpace.map h.symm,
      fun y => DecoratedSpace.map_symm_map hS h y,
      fun y => by simpa using DecoratedSpace.map_symm_map hS h.symm y⟩⟩

/-- Isotopic homeomorphisms act alike, so mapping classes act. -/
theorem map_congr_isotopicB (hS : Surface.IsPuncturedSurface ι g n) {m m' : S ≃ₜ S}
    (h : m.IsotopicB m') (x : DecoratedSpace ι) :
    DecoratedSpace.map m x = DecoratedSpace.map m' x :=
  congrFun (DecoratedSpace.map_eq_of_isotopicB hS h) x

/-- The action carries signed lengths along: an image arc has at the image point the signed length
that the arc had. -/
theorem signedLength_map_image (hS : Surface.IsPuncturedSurface ι g n) (m : S ≃ₜ S)
    (x : DecoratedSpace ι) (A : Set S) :
    DecoratedSpace.signedLength (DecoratedSpace.map m x) (m '' A) =
      DecoratedSpace.signedLength x A :=
  DecoratedSpace.signedLength_map_image hS m x A

end Laws

/-- Some real-analytic function varies with the metric alone: near some point it takes another
value at a point with the same horocycle lengths. -/
theorem exists_isRealAnalytic_metric :
    ∃ (S Sbar : Type) (_ : TopologicalSpace S) (_ : TopologicalSpace Sbar) (ι : S → Sbar)
      (f : DecoratedSpace ι → ℝ) (x : DecoratedSpace ι), DecoratedSpace.IsRealAnalytic f ∧
        ¬ ∀ᶠ y in 𝓝 x, y.horocycleLength = x.horocycleLength → f y = f x := by
  obtain ⟨c, X, hX, hne⟩ := exists_path_length_ne
  refine ⟨_, _, inferInstance, inferInstance, torusIncl,
    fun y => FiniteAreaSpace.lengthFunction c y.forget, ?_⟩
  by_contra hall
  push Not at hall
  let x : ℝ → DecoratedSpace torusIncl := fun t => ⟨X t, fun _ => ⟨1, one_pos⟩⟩
  have hx : Continuous x := continuous_induced_rng.2 (hX.prodMk continuous_const)
  have hloc : IsLocallyConstant fun t => FiniteAreaSpace.lengthFunction c (X t) :=
    (IsLocallyConstant.iff_eventually_eq _).2 fun t =>
      ((hx.tendsto t).eventually (hall (x t) (isRealAnalytic_lengthFunction c))).mono
        fun u hu => hu rfl
  exact hne (hloc.apply_eq_of_preconnectedSpace 0 1)

end Teichmuller.DecoratedSanity

end
