import Canon.Other.Proofs.Lemmas.Topology.Plane.StarPush
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# The rays of a star function and the side along a transverse curve

The zeros of the star function on the unit circle are two units for each point, one on each side
of its direction; turning positively through one of them the function rises if the unit is on the
negative side. On a curve through a point, a second function transverse to it has the sign of the
coordinate across the direction of the point, the sign of the determinant of the two differentials.

## Main results

* `Canon.StarPush.existsUnique_ray`, `Canon.StarPush.starFunction_eq_zero_iff`
* `Canon.StarPush.eventually_starFunction_sign`, `Canon.StarPush.eventually_mul_pos_of_det`
-/

noncomputable section

open Set Filter Topology Function
open scoped ContDiff

namespace Canon.StarPush

open SlitPush

variable {points : Finset ℂ} {m : ℝ} {p w : ℂ}

/-- The star function is constant on rays. -/
theorem starFunction_mul (m : ℝ) (points : Finset ℂ) {t : ℝ} (ht : 0 < t) (w : ℂ) :
    starFunction m points ((t : ℂ) * w) = starFunction m points w := by
  simp only [starFunction, mul_div_assoc, rayFunction_mul m ht]

/-- The star function vanishes exactly on the rays of the points. -/
theorem starFunction_eq_zero_iff :
    starFunction m points w = 0 ↔ ∃ p ∈ points, rayFunction m (w / p) = 0 := by
  simp [starFunction, Finset.prod_eq_zero_iff]

/-- On each side of a direction there is one unit on the ray of slope `m`. -/
theorem existsUnique_ray (hm : 0 < m) (hp : p ≠ 0) {s : ℝ} (hs : s = 1 ∨ s = -1) :
    ∃! u : Circle, rayFunction m ((u : ℂ) / p) = 0 ∧ 0 < s * ((u : ℂ) / p).im := by
  have hn : 0 < ‖p‖ := norm_pos_iff.2 hp
  have hq : 0 < √(1 + m ^ 2) := by positivity
  set ζ : ℂ := ⟨1 / (‖p‖ * √(1 + m ^ 2)), s * m / (‖p‖ * √(1 + m ^ 2))⟩ with hζ
  have hs2 : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hnorm : ‖p * ζ‖ = 1 := by
    have h : ‖ζ‖ ^ 2 = (1 / ‖p‖) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply, hζ]
      field_simp
      rw [Real.sq_sqrt (by positivity)]
      linear_combination m ^ 2 * hs2
    rw [norm_mul, (pow_left_inj₀ (norm_nonneg _) (by positivity) two_ne_zero).1 h]
    field_simp
  have hre : 0 < ζ.re := by simp only [hζ]; positivity
  have habs : |ζ.im| = m * ζ.re := by
    rw [hζ]
    simp only
    rw [abs_div, abs_mul, abs_of_pos hm, abs_of_pos (by positivity : 0 < ‖p‖ * √(1 + m ^ 2))]
    rcases hs with rfl | rfl <;> field_simp <;> simp
  refine ⟨⟨p * ζ, mem_sphere_zero_iff_norm.2 hnorm⟩, ⟨?_, ?_⟩, fun u ⟨hu, hus⟩ => ?_⟩
  · show rayFunction m (p * ζ / p) = 0
    rw [mul_div_cancel_left₀ _ hp]
    exact (rayFunction_sign hm hre).2.2 habs
  · show 0 < s * (p * ζ / p).im
    rw [mul_div_cancel_left₀ _ hp, hζ]
    simp only
    rw [mul_div_assoc', ← mul_assoc, ← sq, hs2, one_mul]
    positivity
  · have hre' : 0 < ((u : ℂ) / p).re :=
      not_le.1 fun h => (rayFunction_neg_of_re_nonpos m h).ne hu
    have habs' := (rayFunction_sign hm hre').2.1 hu
    have hnu : ‖(u : ℂ) / p‖ = 1 / ‖p‖ := by rw [norm_div, Circle.norm_coe]
    generalize hz : (u : ℂ) / p = z at hre' habs' hus hnu
    have him : z.im = s * (m * z.re) := by
      rcases hs with rfl | rfl
      · rw [← habs', abs_of_pos (by linarith), one_mul]
      · rw [← habs', abs_of_neg (by linarith)]; ring
    have hz2 : z.re ^ 2 * (1 + m ^ 2) = (1 / ‖p‖) ^ 2 := by
      rw [← hnu, Complex.sq_norm, Complex.normSq_apply, him]
      linear_combination -(m ^ 2 * z.re ^ 2) * hs2
    have hz1 : z.re = 1 / (‖p‖ * √(1 + m ^ 2)) := by
      refine (pow_left_inj₀ hre'.le (by positivity) two_ne_zero).1 ?_
      rw [div_pow, mul_pow, Real.sq_sqrt (by positivity), eq_div_iff (by positivity)]
      field_simp at hz2
      linear_combination hz2
    have e : z = ζ := Complex.ext hz1 (by rw [him, hz1, hζ]; ring)
    exact Subtype.ext ((div_eq_iff hp).1 (hz.trans e) |>.trans (mul_comm _ _))

/-- The rays of the points meet the unit circle in finitely many units. -/
theorem finite_setOf_starFunction_eq_zero (hm : 0 < m) (h0 : ∀ p ∈ points, p ≠ 0) :
    {u : Circle | starFunction m points u = 0}.Finite := by
  have h : ∀ p ∈ points, ∀ s : ℝ, s = 1 ∨ s = -1 →
      {u : Circle | rayFunction m ((u : ℂ) / p) = 0 ∧ 0 < s * ((u : ℂ) / p).im}.Finite :=
    fun p hp s hs => Set.Subsingleton.finite fun u hu v hv =>
      (existsUnique_ray hm (h0 p hp) hs).unique hu hv
  refine (points.finite_toSet.biUnion fun p hp =>
    (h p hp 1 (.inl rfl)).union (h p hp (-1) (.inr rfl))).subset fun u hu => ?_
  obtain ⟨p, hp, hp0⟩ := starFunction_eq_zero_iff.1 hu
  refine mem_biUnion hp ?_
  have hre : 0 < ((u : ℂ) / p).re := not_le.1 fun h' => (rayFunction_neg_of_re_nonpos m h').ne hp0
  have him := (rayFunction_sign hm hre).2.1 hp0
  rcases lt_trichotomy ((u : ℂ) / p).im 0 with h' | h' | h'
  · exact .inr ⟨hp0, by linarith⟩
  · rw [h', abs_zero] at him
    exact absurd him (mul_pos hm hre).ne
  · exact .inl ⟨hp0, by linarith⟩

/-- Turning positively through a zero the star function is positive just after if the zero is on
the negative side of its direction, and negative if on the positive side. -/
theorem eventually_starFunction_sign (hm : 0 < m) (h0 : ∀ p ∈ points, p ≠ 0) {a : ℝ}
    (hsep : ∀ p ∈ points, ∀ q ∈ points, q ≠ p →
      0 ≤ rayFunction m ((Circle.exp a : ℂ) / p) → rayFunction m ((Circle.exp a : ℂ) / q) < 0)
    (hp : p ∈ points) (hz : rayFunction m ((Circle.exp a : ℂ) / p) = 0) :
    ∀ᶠ θ in 𝓝[>] a, starFunction m points (Circle.exp θ) ≠ 0 ∧
      (0 < starFunction m points (Circle.exp θ) ↔ ((Circle.exp a : ℂ) / p).im < 0) := by
  classical
  have hnorm : ∀ θ : ℝ, ‖(Circle.exp θ : ℂ) / p‖ = 1 / ‖p‖ := fun θ => by
    rw [norm_div, Circle.norm_coe]
  have hn : 0 < ‖p‖ := norm_pos_iff.2 (h0 p hp)
  have hd : HasDerivAt (fun θ : ℝ => rayFunction m ((Circle.exp θ : ℂ) / p))
      (-((Circle.exp a : ℂ) / p).im * ‖p‖) a := by
    have h1 : HasDerivAt (fun θ : ℝ => (Circle.exp θ : ℂ) / p)
        (Complex.I * ((Circle.exp a : ℂ) / p)) a := by
      have := (((hasDerivAt_id a).ofReal_comp.mul_const Complex.I).cexp).div_const p
      refine this.congr_deriv ?_
      simp [Circle.coe_exp]
      ring
    have h2 : HasDerivAt (fun θ : ℝ => ((Circle.exp θ : ℂ) / p).re * ‖p‖ - (√(1 + m ^ 2))⁻¹)
        ((Complex.I * ((Circle.exp a : ℂ) / p)).re * ‖p‖) a :=
      ((Complex.reCLM.hasFDerivAt.comp_hasDerivAt a h1).mul_const ‖p‖).sub_const _
    rw [Complex.I_mul_re] at h2
    refine h2.congr_of_eventuallyEq (Eventually.of_forall fun θ => ?_)
    show rayFunction m _ = _
    rw [rayFunction, hnorm]
    field_simp
  have hre : 0 < ((Circle.exp a : ℂ) / p).re :=
    not_le.1 fun h => (rayFunction_neg_of_re_nonpos m h).ne hz
  have him : ((Circle.exp a : ℂ) / p).im ≠ 0 := fun h => by
    have := (rayFunction_sign hm hre).2.1 hz
    rw [h, abs_zero] at this
    exact (mul_pos hm hre).ne this
  set Q : ℝ → ℝ := fun θ => ∏ q ∈ points.erase p, -rayFunction m ((Circle.exp θ : ℂ) / q)
  have hQ : ∀ᶠ θ in 𝓝[>] a, 0 < Q θ := by
    have hpos : 0 < Q a := Finset.prod_pos fun q hq =>
      neg_pos.2 (hsep p hp q (Finset.mem_of_mem_erase hq) (Finset.ne_of_mem_erase hq) hz.ge)
    have hc : ContinuousAt Q a := tendsto_finsetProd _ fun q hq =>
      (((contDiffAt_rayFunction m (div_ne_zero (Circle.coe_ne_zero _)
        (h0 q (Finset.mem_of_mem_erase hq)))).continuousAt).comp
          (f := fun θ : ℝ => (Circle.exp θ : ℂ) / q) (x := a)
          ((continuous_subtype_val.comp Circle.exp.continuous).div_const q).continuousAt).neg
    exact (hc.eventually (lt_mem_nhds hpos)).filter_mono nhdsWithin_le_nhds
  have he : ∀ θ, starFunction m points (Circle.exp θ) =
      Q θ * rayFunction m ((Circle.exp θ : ℂ) / p) := fun θ => by
    rw [starFunction, ← Finset.prod_erase_mul _ _ hp]
    ring
  have hslope := hasDerivAt_iff_tendsto_slope.1 hd
  have hslope' := hslope.mono_left (nhdsWithin_mono a (fun θ (h : a < θ) => h.ne'))
  rcases him.lt_or_gt with h | h
  · filter_upwards [hQ, hslope'.eventually (lt_mem_nhds (by nlinarith : (0 : ℝ) <
      -((Circle.exp a : ℂ) / p).im * ‖p‖)), self_mem_nhdsWithin] with θ hθ hs (ha : a < θ)
    rw [slope_def_field, hz, sub_zero, div_pos_iff_of_pos_right (sub_pos.2 ha)] at hs
    rw [he]
    exact ⟨(mul_pos hθ hs).ne', iff_of_true (mul_pos hθ hs) h⟩
  · filter_upwards [hQ, hslope'.eventually (gt_mem_nhds (by nlinarith :
      -((Circle.exp a : ℂ) / p).im * ‖p‖ < (0 : ℝ))), self_mem_nhdsWithin] with θ hθ hs (ha : a < θ)
    rw [slope_def_field, hz, sub_zero, div_neg_iff, or_iff_right fun h' => by linarith [h'.2]] at hs
    rw [he]
    exact ⟨(mul_neg_of_pos_of_neg hθ hs.1).ne,
      iff_of_false (mul_neg_of_pos_of_neg hθ hs.1).not_gt h.not_gt⟩

/-- Along the curve `H = 0` through `p` a function vanishing at `p` has the sign of the coordinate
across the direction of `p`, times that of the determinant. -/
theorem eventually_mul_pos_of_det {H S : ℂ → ℝ} (hH : DifferentiableAt ℝ H p)
    (hS : DifferentiableAt ℝ S p) (hp : p ≠ 0) (hH0 : H p = 0) (hS0 : S p = 0)
    (hd : 0 < fderiv ℝ H p p) {e : ℝ}
    (he : 0 < e * (fderiv ℝ H p p * fderiv ℝ S p (Complex.I * p) -
      fderiv ℝ H p (Complex.I * p) * fderiv ℝ S p p)) :
    ∀ᶠ z in 𝓝 p, H z = 0 → z ≠ p → 0 < e * (z / p).im * S z := by
  set A := fderiv ℝ H p p
  set B := fderiv ℝ H p (Complex.I * p)
  set C := fderiv ℝ S p p
  set D := fderiv ℝ S p (Complex.I * p)
  set Δ := e * (A * D - B * C)
  set L := |A| + |B| + 1
  have hL : 0 < L := by positivity
  set K := (|e| * (|A| + |C|) + 1) * ‖p‖
  have hK : 0 < K := by
    have : 0 < ‖p‖ := norm_pos_iff.2 hp
    positivity
  -- the two remainders are small
  obtain ⟨ε, hε, hεA, hεΔ⟩ : ∃ ε > 0, ε * ‖p‖ ≤ A / 2 ∧ ε * K * (2 * L / A) ≤ Δ / 2 := by
    refine ⟨min (A / 2 / ‖p‖) (Δ / 2 / (K * (2 * L / A))), lt_min ?_ ?_, ?_, ?_⟩
    · have : 0 < ‖p‖ := norm_pos_iff.2 hp
      positivity
    · positivity
    · rw [← le_div_iff₀ (norm_pos_iff.2 hp)]; exact min_le_left _ _
    · rw [mul_assoc, ← le_div_iff₀ (by positivity)]; exact min_le_right _ _
  filter_upwards [hH.hasFDerivAt.isLittleO.def hε, hS.hasFDerivAt.isLittleO.def hε]
    with z hzH hzS hz0 hne
  set a := ((z - p) / p).re
  set b := ((z - p) / p).im
  have hb : (z / p).im = b := by
    simp only [b, sub_div, div_self hp, Complex.sub_im, Complex.one_im, sub_zero]
  have hsplit : z - p = a • p + b • (Complex.I * p) := by
    rw [Complex.real_smul, Complex.real_smul, ← mul_assoc, ← add_mul, Complex.re_add_im,
      div_mul_cancel₀ _ hp]
  have hnorm : ‖z - p‖ ≤ (|a| + |b|) * ‖p‖ := by
    rw [← div_le_iff₀ (norm_pos_iff.2 hp), ← norm_div]
    exact Complex.norm_le_abs_re_add_abs_im _
  rw [hz0, hH0, hsplit, map_add, map_smul, map_smul] at hzH
  rw [hS0, hsplit, map_add, map_smul, map_smul] at hzS
  simp only [sub_zero, zero_sub, smul_eq_mul, Real.norm_eq_abs, abs_neg, ← hsplit] at hzH hzS
  set R := a * A + b * B
  set R' := S z - (a * C + b * D)
  have hR : |R| ≤ ε * ‖p‖ * (|a| + |b|) := hzH.trans (by nlinarith)
  have hR' : |R'| ≤ ε * ‖p‖ * (|a| + |b|) := hzS.trans (by nlinarith)
  have hab : |a| + |b| ≤ 2 * L / A * |b| := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hd]
    have h1 : |a| * A ≤ |R| + |b| * |B| := by
      calc |a| * A = |R - b * B| := by rw [show R - b * B = a * A by simp [R], abs_mul,
            abs_of_pos hd]
        _ ≤ _ := (abs_sub _ _).trans (by rw [abs_mul])
    nlinarith [abs_nonneg a, abs_nonneg b, abs_of_pos hd]
  have hb0 : b ≠ 0 := fun h0 => hne <| sub_eq_zero.1 <| norm_eq_zero.1 <| le_antisymm
    (hnorm.trans (by
      rw [h0, abs_zero, mul_zero, add_zero] at hab
      rw [h0, abs_zero, add_zero]
      nlinarith [norm_nonneg p])) (norm_nonneg _)
  have hb2 : 0 < b ^ 2 := by positivity
  have key : A * (e * b * S z) = Δ * b ^ 2 + e * b * (C * R + A * R') := by
    simp only [Δ, R, R']
    ring
  have hsmall : |e * b * (C * R + A * R')| ≤ ε * K * (2 * L / A) * b ^ 2 := by
    rw [abs_mul, abs_mul]
    have h1 : |C * R + A * R'| ≤ (|A| + |C|) * (ε * ‖p‖ * (|a| + |b|)) := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul]
      nlinarith [mul_le_mul_of_nonneg_left hR (abs_nonneg C),
        mul_le_mul_of_nonneg_left hR' (abs_nonneg A)]
    calc |e| * |b| * |C * R + A * R'|
        ≤ |e| * |b| * ((|A| + |C|) * (ε * ‖p‖ * (2 * L / A * |b|))) := by
          refine mul_le_mul_of_nonneg_left (h1.trans ?_) (by positivity)
          gcongr
      _ = |e| * (|A| + |C|) * ‖p‖ * ε * (2 * L / A) * b ^ 2 := by rw [← sq_abs b]; ring
      _ ≤ _ := by
          simp only [K]
          have : 0 ≤ ‖p‖ * ε * (2 * L / A) * b ^ 2 := by positivity
          nlinarith
  rw [hb]
  refine (pos_iff_pos_of_mul_pos ?_).1 hd
  rw [key]
  nlinarith [(abs_le.1 hsmall).1, mul_le_mul_of_nonneg_right hεΔ hb2.le, mul_pos he hb2]

end Canon.StarPush

end
