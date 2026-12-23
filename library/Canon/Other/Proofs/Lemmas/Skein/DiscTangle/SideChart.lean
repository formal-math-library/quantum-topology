import Canon.Other.Proofs.Lemmas.Manifold.DiscTriangulation.Polygons
import Canon.Other.Proofs.Lemmas.Manifold.SmoothDisc.Curves
import Canon.Other.Proofs.Lemmas.Manifold.SmoothDisc.HalfPlane
import Canon.Other.Proofs.Lemmas.Skein.Bigon.Strip
import Canon.Other.Proofs.Lemmas.Skein.LocalModel.HalfPlaneCharts
import Canon.Other.Proofs.Lemmas.Skein.StatedComponents.Relations

/-!
# Half plane charts on a side of a marked disc

For a chord of the unit disc there is a positive chart of the half plane whose range is the open
disc together with the open arc that the chord cuts off. It is the strip over a half disc, moved
by a projective map of the disc that preserves chords and turned. Hence each open side of the
triangle with the open triangle is the range of such a chart.

## Main results

* `Canon.Skein.DiscTangle.exists_chart_triangleSide`
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon.Skein.DiscTangle

open SmoothDisc Bigon

variable {t q a b : ℝ}

/-- The coordinate across the chords, before the projective map. -/
def chordDepth (v : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (1 - 2 * Real.exp (-v 0)) * stripScale (v 1)

/-- The map of the plane behind the chart: the chord at distance `t` from the centre, with
half length `q`, turned by `(a, b)`. -/
def chordPlane (t q a b : ℝ) (v : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  Canon.planePoint
    (a * ((chordDepth v + t) / (1 + t * chordDepth v)) -
      b * (q * (v 1 * stripScale (v 1)) / (1 + t * chordDepth v)))
    (b * ((chordDepth v + t) / (1 + t * chordDepth v)) +
      a * (q * (v 1 * stripScale (v 1)) / (1 + t * chordDepth v)))

/-- The coordinate of a point along the axis of the turned chord. -/
def chordLevel (a b : ℝ) (w : EuclideanSpace ℝ (Fin 2)) : ℝ := a * w 0 + b * w 1

lemma chordDepth_lt_one (v : EuclideanSpace ℝ (Fin 2)) : chordDepth v < 1 := by
  have hs := stripScale_pos (v 1)
  have h1 : stripScale (v 1) ≤ 1 := by
    nlinarith [stripScale_sq (v 1), mul_nonneg (sq_nonneg (stripScale (v 1))) (sq_nonneg (v 1))]
  unfold chordDepth
  nlinarith [Real.exp_pos (-v 0), mul_pos (Real.exp_pos (-v 0)) hs]

lemma one_add_mul_chordDepth_pos (ht : t ∈ Ioc (-1 : ℝ) 0) (v : EuclideanSpace ℝ (Fin 2)) :
    0 < 1 + t * chordDepth v := by
  have h := chordDepth_lt_one v
  rcases le_or_gt (chordDepth v) 0 with h0 | h0
  · nlinarith [mul_nonneg (neg_nonneg.2 ht.2) (neg_nonneg.2 h0)]
  · nlinarith [mul_pos (sub_pos.2 h) (show 0 < 1 - t by linarith [ht.2]), ht.1]

lemma mem_Ioc_of_sq (ht : t ≤ 0) (hq : 0 < q) (hsq : t ^ 2 + q ^ 2 = 1) : t ∈ Ioc (-1 : ℝ) 0 :=
  ⟨by nlinarith [mul_pos hq hq], ht⟩

lemma contDiff_chordDepth : ContDiff ℝ ∞ chordDepth :=
  (contDiff_const.sub (contDiff_const.mul
    (Real.contDiff_exp.comp (contDiff_piLp_apply 2 (i := 0)).neg))).mul
      (contDiff_stripScale.comp (contDiff_piLp_apply 2 (i := 1)))

lemma contDiff_chordPlane (ht : t ∈ Ioc (-1 : ℝ) 0) : ContDiff ℝ ∞ (chordPlane t q a b) := by
  have h1 : ContDiff ℝ ∞ fun v : EuclideanSpace ℝ (Fin 2) => v 1 := contDiff_piLp_apply 2
  have hD : ContDiff ℝ ∞ fun v => 1 + t * chordDepth v :=
    contDiff_const.add (contDiff_const.mul contDiff_chordDepth)
  have hne := fun v => (one_add_mul_chordDepth_pos ht v).ne'
  have hA := (contDiff_chordDepth.add (contDiff_const (c := t))).div hD hne
  have hB := ((contDiff_const (c := q)).mul (h1.mul (contDiff_stripScale.comp h1))).div hD hne
  exact contDiff_iff_contDiffAt.2 fun v => contDiffAt_planePoint
    ((contDiff_const.mul hA).sub (contDiff_const.mul hB)).contDiffAt
    ((contDiff_const.mul hA).add (contDiff_const.mul hB)).contDiffAt

lemma cross_fderiv_chordPlane_pos (ht : t ∈ Ioc (-1 : ℝ) 0) (hq : 0 < q)
    (hab : a ^ 2 + b ^ 2 = 1) (v : EuclideanSpace ℝ (Fin 2)) :
    0 < cross (fderiv ℝ (chordPlane t q a b) v (EuclideanSpace.single 0 1))
      (fderiv ℝ (chordPlane t q a b) v (EuclideanSpace.single 1 1)) := by
  have hD := one_add_mul_chordDepth_pos ht v
  set s := stripScale (v 1) with hs
  set e := Real.exp (-v 0) with he
  set D := 1 + t * chordDepth v
  have key : ∀ w : EuclideanSpace ℝ (Fin 2), fderiv ℝ (chordPlane t q a b) v w =
      let dc := 2 * e * w 0 * s + (1 - 2 * e) * (-v 1 * s ^ 3 * w 1)
      let dB := (q * (w 1 * s ^ 3) * D - q * (v 1 * s) * (t * dc)) / D ^ 2
      let dA := (dc * D - (chordDepth v + t) * (t * dc)) / D ^ 2
      Canon.planePoint (a * dA - b * dB) (b * dA + a * dB) := by
    intro w
    have hl : HasDerivAt (fun r : ℝ => v + r • w) w 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add v
    have hi : ∀ i, HasDerivAt (fun r : ℝ => (v + r • w) i) (w i) 0 := fun i =>
      (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt 0 hl
    have hS : HasDerivAt (fun r : ℝ => stripScale ((v + r • w) 1)) (-v 1 * s ^ 3 * w 1) 0 :=
      (hasDerivAt_stripScale (v 1)).comp_of_eq (0 : ℝ) (hi 1) (by simp)
    have hc : HasDerivAt (fun r : ℝ => chordDepth (v + r • w))
        (2 * e * w 0 * s + (1 - 2 * e) * (-v 1 * s ^ 3 * w 1)) 0 :=
      ((((hi 0).neg.exp.const_mul 2).const_sub 1).mul hS)
        |>.congr_deriv (by simp [he, hs]; ring_nf; try exact .inl trivial)
    have hd := (hc.const_mul t).const_add 1
    have hA := (hc.add_const t).div hd (by simp; exact hD.ne')
    have hB := (((hi 1).mul hS).const_mul q).div hd (by simp; exact hD.ne')
    have h := ((contDiff_chordPlane (q := q) (a := a) (b := b) ht).differentiable (by simp)
      v).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hl (by simp)
    refine h.unique ((SmoothDisc.hasDerivAt_planePoint ((hA.const_mul a).sub (hB.const_mul b))
      ((hA.const_mul b).add (hB.const_mul a))).congr_deriv ?_)
    have e1 : w 1 * s + v 1 * (-v 1 * s ^ 3 * w 1) = w 1 * s ^ 3 := by
      linear_combination -(w 1 * s) * stripScale_sq (v 1)
    simp only [Pi.mul_apply, zero_smul, add_zero, D, ← hs, e1]
  simp only [key, cross]
  simp only [Canon.planePoint_zero, Canon.planePoint_one, PiLp.single_apply]
  simp only [Fin.isValue, reduceIte, show (0 : Fin 2) ≠ 1 by decide, show (1 : Fin 2) ≠ 0 by decide]
  have e4 : 0 < 2 * e * s * q * (1 - t ^ 2) * s ^ 3 / D ^ 3 := by
    have : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
    have := stripScale_pos (v 1)
    have := Real.exp_pos (-v 0)
    positivity
  refine e4.trans_eq ?_
  have hD' : D ≠ 0 := hD.ne'
  have hDc : D = 1 + t * chordDepth v := rfl
  clear_value D
  field_simp
  subst hDc
  linear_combination (-(2 * e * s * q * (1 - t ^ 2) * s ^ 3 * (1 + t * chordDepth v))) * hab

/-- Where the map lands along the axis and off it. -/
lemma chordPlane_apply (ht : t ∈ Ioc (-1 : ℝ) 0) (hab : a ^ 2 + b ^ 2 = 1)
    (v : EuclideanSpace ℝ (Fin 2)) :
    chordLevel a b (chordPlane t q a b v) * (1 + t * chordDepth v) = chordDepth v + t ∧
      chordLevel (-b) a (chordPlane t q a b v) * (1 + t * chordDepth v) =
        q * (v 1 * stripScale (v 1)) := by
  have hD := (one_add_mul_chordDepth_pos ht v).ne'
  simp only [chordLevel, chordPlane, Canon.planePoint_zero, Canon.planePoint_one]
  generalize chordDepth v = c at hD
  generalize v 1 * stripScale (v 1) = d
  have e1 : (c + t) / (1 + t * c) * (1 + t * c) = c + t := div_mul_cancel₀ _ hD
  have e2 : q * d / (1 + t * c) * (1 + t * c) = q * d := div_mul_cancel₀ _ hD
  constructor
  · linear_combination (a ^ 2 + b ^ 2) * e1 + (c + t) * hab
  · linear_combination (a ^ 2 + b ^ 2) * e2 + (q * d) * hab

lemma injective_chordPlane (ht : t ∈ Ioc (-1 : ℝ) 0) (hq : 0 < q)
    (hab : a ^ 2 + b ^ 2 = 1) : Injective (chordPlane t q a b) := fun v w h => by
  obtain ⟨hv, hv'⟩ := chordPlane_apply (q := q) ht hab v
  obtain ⟨hw, hw'⟩ := chordPlane_apply (q := q) ht hab w
  rw [← h] at hw hw'
  set A := chordLevel a b (chordPlane t q a b v)
  set B := chordLevel (-b) a (chordPlane t q a b v)
  have hne : 1 - t * A ≠ 0 := fun h0 => by
    have : (1 - t * A) * (1 + t * chordDepth v) = 1 - t ^ 2 := by linear_combination -t * hv
    rw [h0, zero_mul] at this
    nlinarith [ht.1, ht.2]
  have hc : chordDepth v = chordDepth w := mul_left_cancel₀ hne (by linear_combination hw - hv)
  have h1 : v 1 = w 1 := mul_stripScale_injective
    (mul_left_cancel₀ hq.ne' (hv'.symm.trans (hc ▸ hw')))
  simp only [chordDepth, h1] at hc
  have h0 := mul_right_cancel₀ (stripScale_pos (w 1)).ne' hc
  exact plane_ext
    (neg_injective (Real.exp_injective (by linarith : Real.exp (-v 0) = Real.exp (-w 0)))) h1

/-- How far the value is from the circle. -/
lemma norm_chordPlane_sq (ht : t ∈ Ioc (-1 : ℝ) 0) (hsq : t ^ 2 + q ^ 2 = 1)
    (hab : a ^ 2 + b ^ 2 = 1) (v : EuclideanSpace ℝ (Fin 2)) :
    (‖chordPlane t q a b v‖ ^ 2 - 1) * (1 + t * chordDepth v) ^ 2 =
      q ^ 2 * stripScale (v 1) ^ 2 * ((1 - 2 * Real.exp (-v 0)) ^ 2 - 1) := by
  obtain ⟨h1, h2⟩ := chordPlane_apply (q := q) ht hab v
  rw [norm_sq_plane]
  simp only [chordLevel] at h1 h2
  have h3 := stripScale_sq (v 1)
  set w := chordPlane t q a b v
  set D := 1 + t * chordDepth v with hDdef
  simp only [hDdef, chordDepth] at h1 h2 ⊢
  linear_combination
    ((a * w 0 + b * w 1) * (1 + t * ((1 - 2 * Real.exp (-v 0)) * stripScale (v 1))) +
      (1 - 2 * Real.exp (-v 0)) * stripScale (v 1) + t) * h1 +
    ((-b * w 0 + a * w 1) * (1 + t * ((1 - 2 * Real.exp (-v 0)) * stripScale (v 1))) +
      q * (v 1 * stripScale (v 1))) * h2 -
    (w 0 ^ 2 + w 1 ^ 2) * (1 + t * ((1 - 2 * Real.exp (-v 0)) * stripScale (v 1))) ^ 2 * hab +
    q ^ 2 * h3 - (((1 - 2 * Real.exp (-v 0)) * stripScale (v 1)) ^ 2 - 1) * hsq

lemma norm_chordPlane_le_iff (ht : t ∈ Ioc (-1 : ℝ) 0) (hq : 0 < q) (hsq : t ^ 2 + q ^ 2 = 1)
    (hab : a ^ 2 + b ^ 2 = 1) (v : EuclideanSpace ℝ (Fin 2)) :
    ‖chordPlane t q a b v‖ ≤ 1 ↔ 0 ≤ v 0 := by
  have hD := one_add_mul_chordDepth_pos ht v
  have hs := stripScale_pos (v 1)
  have e := norm_chordPlane_sq (q := q) ht hsq hab v
  rw [← sq_le_one_iff₀ (norm_nonneg _), ← sub_nonpos]
  constructor <;> intro h
  · have h' : (1 - 2 * Real.exp (-v 0)) ^ 2 - 1 ≤ 0 := by
      by_contra hn
      nlinarith [mul_pos (mul_pos (pow_pos hq 2) (pow_pos hs 2)) (not_le.1 hn),
        mul_nonpos_of_nonpos_of_nonneg h (sq_nonneg (1 + t * chordDepth v))]
    have : Real.exp (-v 0) ≤ 1 := by nlinarith [Real.exp_pos (-v 0)]
    simpa using Real.exp_le_one_iff.1 this
  · have : Real.exp (-v 0) ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.2 h)
    nlinarith [mul_nonneg (mul_nonneg (sq_nonneg q) (sq_nonneg (stripScale (v 1))))
      (mul_nonneg (Real.exp_pos (-v 0)).le (sub_nonneg.2 this)), pow_pos hD 2]

/-- Every point of the closed disc inside, or beyond the chord on the circle, is a value. -/
lemma exists_chordPlane_eq (ht : t ∈ Ioc (-1 : ℝ) 0) (hq : 0 < q) (hsq : t ^ 2 + q ^ 2 = 1)
    (hab : a ^ 2 + b ^ 2 = 1) {w : EuclideanSpace ℝ (Fin 2)} (hw : ‖w‖ ≤ 1)
    (h : ‖w‖ < 1 ∨ chordLevel a b w < t) : ∃ v, 0 ≤ v 0 ∧ chordPlane t q a b v = w := by
  set A := chordLevel a b w with hA
  set B := chordLevel (-b) a w with hB
  have hn : A ^ 2 + B ^ 2 = ‖w‖ ^ 2 := by
    rw [norm_sq_plane, hA, hB, chordLevel, chordLevel]
    linear_combination (w 0 ^ 2 + w 1 ^ 2) * hab
  have hAB : A ^ 2 + B ^ 2 ≤ 1 := hn ▸ (sq_le_one_iff₀ (norm_nonneg _)).2 hw
  have hA1 : -1 ≤ A := by nlinarith [sq_nonneg B]
  have hden : 0 < 1 - t * A := by
    rcases le_or_gt A 0 with h0 | h0
    · nlinarith [ht.1, ht.2, mul_le_mul_of_nonneg_left hA1 (neg_nonneg.2 ht.2)]
    · nlinarith [mul_nonneg (neg_nonneg.2 ht.2) h0.le]
  set c := (A - t) / (1 - t * A) with hc
  set d := q * B / (1 - t * A) with hd
  have hce : c * (1 - t * A) = A - t := div_mul_cancel₀ _ hden.ne'
  have hde : d * (1 - t * A) = q * B := div_mul_cancel₀ _ hden.ne'
  have hcd : (1 - c ^ 2 - d ^ 2) * (1 - t * A) ^ 2 = q ^ 2 * (1 - A ^ 2 - B ^ 2) := by
    linear_combination -(c * (1 - t * A) + (A - t)) * hce - (d * (1 - t * A) + q * B) * hde +
      (A ^ 2 - 1) * hsq
  have hlt : c < 0 ∨ c ^ 2 + d ^ 2 < 1 := by
    rcases h with h | h
    · refine .inr ?_
      have : ‖w‖ ^ 2 < 1 := by nlinarith [norm_nonneg w]
      nlinarith [pow_pos hq 2, pow_pos hden 2]
    · exact .inl (div_neg_of_neg_of_pos (by linarith) hden)
  have hle : c ^ 2 + d ^ 2 ≤ 1 := by nlinarith [pow_pos hq 2, pow_pos hden 2]
  have hd1 : d ^ 2 < 1 := by
    rcases hlt with h | h
    · nlinarith
    · nlinarith [sq_nonneg c]
  set r := √(1 - d ^ 2)
  have hr : 0 < r := Real.sqrt_pos.2 (by linarith)
  have hr2 : r ^ 2 = 1 - d ^ 2 := Real.sq_sqrt (by linarith)
  have hcr : c < r := by
    rcases hlt with h | h
    · linarith
    · nlinarith
  have hs : stripScale (d / r) = r := by
    refine (sq_eq_sq₀ (stripScale_pos _).le hr.le).1 ?_
    have h := stripScale_sq (d / r)
    field_simp at h
    linear_combination h - stripScale (d / r) ^ 2 * hr2
  set v := Canon.planePoint (-Real.log ((1 - c / r) / 2)) (d / r)
  have hpos : 0 < (1 - c / r) / 2 := by
    have : c / r < 1 := (div_lt_one hr).2 hcr
    linarith
  have hdep : chordDepth v = c := by
    simp only [chordDepth, v, Canon.planePoint_zero, Canon.planePoint_one, neg_neg,
      Real.exp_log hpos, hs]
    field_simp
    ring
  have heq : chordPlane t q a b v = w := by
    have hD : 0 < 1 + t * c := hdep ▸ one_add_mul_chordDepth_pos ht v
    have h1 : (c + t) / (1 + t * c) = A := (div_eq_iff hD.ne').2 (by linear_combination hce)
    have h2 : q * (d / r * r) / (1 + t * c) = B := by
      rw [div_mul_cancel₀ _ hr.ne', div_eq_iff hD.ne']
      refine mul_right_cancel₀ hden.ne' ?_
      linear_combination q * hde - t * B * hce + B * hsq
    simp only [chordPlane, hdep, v, Canon.planePoint_one, hs]
    rw [h1, h2, hA, hB, chordLevel, chordLevel]
    exact plane_ext (by simp; linear_combination w 0 * hab)
      (by simp; linear_combination w 1 * hab)
  exact ⟨v, (norm_chordPlane_le_iff ht hq hsq hab v).1 (heq ▸ hw), heq⟩

/-- If the marked points lie on the circle on the near side of a chord, a positive half plane
chart covers the open disc and the arc beyond the chord. -/
theorem exists_chart_chord {Q : Finset SmoothDisc} (ht : t ≤ 0) (hq : 0 < q)
    (hsq : t ^ 2 + q ^ 2 = 1) (hab : a ^ 2 + b ^ 2 = 1)
    (hQ : ∀ z ∈ Q, ‖z.val‖ = 1 ∧ t ≤ chordLevel a b z.val) :
    ∃ ψ, IsPositiveHalfPlaneChart (discSurface Q).puncturedOrientation ψ ∧
      ∀ z : (discSurface Q).punctured, ‖SmoothDisc.val z.1‖ < 1 ∨
        chordLevel a b (SmoothDisc.val z.1) < t → z ∈ range ψ := by
  have ht' := mem_Ioc_of_sq ht hq hsq
  set P := chordPlane t q a b
  have hP : ContDiff ℝ ∞ P := contDiff_chordPlane ht'
  have hle : ∀ x : EuclideanHalfSpace 2, ‖P x.1‖ ≤ 1 := fun x =>
    (norm_chordPlane_le_iff ht' hq hsq hab _).2 x.2
  have hmem : ∀ x : EuclideanHalfSpace 2, clamp (P x.1) ∉ Q := fun x hx => by
    obtain ⟨h1, h2⟩ := hQ _ hx
    rw [val_clamp (hle x)] at h1 h2
    obtain ⟨hA, -⟩ := chordPlane_apply (q := q) ht' hab x.1
    obtain ⟨hD, hs⟩ := And.intro (one_add_mul_chordDepth_pos ht' x.1) (stripScale_pos (x.1 1))
    have h0 : 0 ≤ chordDepth x.1 := by
      by_contra hn
      nlinarith [mul_le_mul_of_nonneg_right h2 hD.le,
        mul_pos (neg_pos.2 (not_le.1 hn)) (pow_pos hq 2)]
    have e := norm_chordPlane_sq (q := q) ht' hsq hab x.1
    rw [show ‖chordPlane t q a b x.1‖ = 1 from h1, one_pow, sub_self, zero_mul] at e
    have hu := (mul_eq_zero.1 e.symm).resolve_left
      (mul_ne_zero (pow_ne_zero 2 hq.ne') (pow_ne_zero 2 hs.ne'))
    rcases sq_eq_one_iff.1 (sub_eq_zero.1 hu) with h | h
    · linarith [Real.exp_pos (-x.1 0)]
    · simp only [chordDepth, h] at h0
      linarith
  set ψ : EuclideanHalfSpace 2 → (discSurface Q).punctured := fun x => ⟨clamp (P x.1), hmem x⟩
  have hv : ∀ x, SmoothDisc.val (ψ x).1 = P x.1 := fun x => val_clamp (hle x)
  have hsm : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ ψ :=
    (ContMDiff.subtypeVal_comp_iff _ _).1 (contMDiff_halfPlane hP hv)
  have ho := isOpenEmbedding_of_cross_pos hP (injective_chordPlane ht' hq hab)
    (cross_fderiv_chordPlane_pos ht' hq hab)
  have hc : Continuous fun z : (discSurface Q).punctured => SmoothDisc.val z.1 :=
    continuous_val.comp continuous_subtype_val
  refine ⟨ψ, ⟨⟨.of_comp hsm.continuous hc ?_, ?_⟩, hsm, fun x => ?_⟩, fun z hz => ?_⟩
  · rw [show ((fun z : (discSurface Q).punctured => SmoothDisc.val z.1) ∘ ψ) = P ∘ Subtype.val
      from funext hv]
    exact ho.isEmbedding.comp Topology.IsEmbedding.subtypeVal
  · rw [show range ψ = (fun z => SmoothDisc.val z.1) ⁻¹' range P from Set.ext fun z => ⟨?_, ?_⟩]
    · exact ho.isOpen_range.preimage hc
    · rintro ⟨x, rfl⟩
      exact ⟨x.1, (hv x).symm⟩
    · rintro ⟨v, e⟩
      have h0 : 0 ≤ v 0 :=
        (norm_chordPlane_le_iff ht' hq hsq hab v).1
          ((congrArg norm e).trans_le (SmoothDisc.norm_val_le z.1))
      exact ⟨⟨v, h0⟩, Subtype.ext (val_injective ((hv ⟨v, h0⟩).trans e))⟩
  · refine (isPositiveFrame_restrict_iff (o := (discSurface Q).orientation)
      (hsm.mdifferentiableAt (by simp)) _).1 ?_
    have hd : differential (𝓡∂ 2) (𝓡∂ 2) (Subtype.val ∘ ψ) x =
        (chartJac (ψ x).1).comp (fderiv ℝ P x.1) :=
      ContinuousLinearMap.ext fun u =>
        differential_halfPlane (f := fun y => ((ψ y).1 : SmoothDisc)) hP hv x u
    rw [hd]
    refine (isPositiveFrame_pair (g := fun j => chartJac (ψ x).1
      (fderiv ℝ P x.1 (EuclideanSpace.single j (1 : ℝ)))) rfl rfl).2 ?_
    rw [cross_chartJac]
    exact cross_fderiv_chordPlane_pos ht' hq hab x.1
  · obtain ⟨v, h0, e⟩ := exists_chordPlane_eq ht' hq hsq hab (SmoothDisc.norm_val_le z.1) hz
    exact ⟨⟨v, h0⟩, Subtype.ext (val_injective ((hv ⟨v, h0⟩).trans e))⟩

/-- A positive half plane chart of the punctured triangle covers the inside and a given side. -/
theorem exists_chart_triangleSide (k : Fin 3) :
    ∃ ψ, IsPositiveHalfPlaneChart (discSurface trianglePoints).puncturedOrientation ψ ∧
      ∀ z : (discSurface trianglePoints).punctured,
        ‖SmoothDisc.val z.1‖ < 1 ∨ z.1 ∈ triangleSide k → z ∈ range ψ := by
  set c := √2 / 2
  have hc : c ^ 2 = 1 / 2 := by rw [div_pow, Real.sq_sqrt two_pos.le]; norm_num
  have hc0 : 0 < c := by positivity
  have h2 : c < 1 := by nlinarith
  suffices ∀ t q a b : ℝ, t ≤ 0 → 0 < q → t ^ 2 + q ^ 2 = 1 → a ^ 2 + b ^ 2 = 1 →
      (∀ z ∈ trianglePoints, t ≤ chordLevel a b z.val) →
      (∀ z ∈ triangleSide k, chordLevel a b z.val < t) →
      ∃ ψ, IsPositiveHalfPlaneChart (discSurface trianglePoints).puncturedOrientation ψ ∧
        ∀ z : (discSurface trianglePoints).punctured,
          ‖SmoothDisc.val z.1‖ < 1 ∨ z.1 ∈ triangleSide k → z ∈ range ψ by
    fin_cases k
    · refine this 0 1 0 1 le_rfl one_pos (by norm_num) (by norm_num) (fun z hz => ?_) fun z hz => ?_
      · rcases mem_trianglePoints.1 hz with h | h | h <;> simp [chordLevel, h]
      · simp [chordLevel] at *
        exact hz.2
    · refine this (-c) c (-c) (-c) (by linarith) hc0 (by linarith [hc]) (by linarith [hc])
        (fun z hz => ?_) fun z hz => ?_
      · rcases mem_trianglePoints.1 hz with h | h | h <;> (simp [chordLevel, h]; try linarith)
      · obtain ⟨h, hx, hy⟩ : z.val 0 ^ 2 + z.val 1 ^ 2 = 1 ∧ 0 < z.val 0 ∧ 0 < z.val 1 := hz
        simp only [chordLevel]
        nlinarith [mul_pos hx hy, mul_pos hc0 (mul_pos hx hy)]
    · refine this (-c) c c (-c) (by linarith) hc0 (by linarith [hc]) (by linarith [hc])
        (fun z hz => ?_) fun z hz => ?_
      · rcases mem_trianglePoints.1 hz with h | h | h <;> (simp [chordLevel, h]; try linarith)
      · obtain ⟨h, hx, hy⟩ : z.val 0 ^ 2 + z.val 1 ^ 2 = 1 ∧ z.val 0 < 0 ∧ 0 < z.val 1 := hz
        simp only [chordLevel]
        nlinarith [mul_pos (neg_pos.2 hx) hy, mul_pos hc0 (mul_pos (neg_pos.2 hx) hy)]
  intro t q a b ht hq hsq hab hQ hside
  obtain ⟨ψ, hψ, hr⟩ := exists_chart_chord ht hq hsq hab (Q := trianglePoints) fun z hz =>
    ⟨(norm_eq_one_iff z).2 (by
      rcases mem_trianglePoints.1 hz with h | h | h <;> simp [h]), hQ z hz⟩
  exact ⟨ψ, hψ, fun z hz => hr z (hz.imp_right fun h => hside _ h)⟩

end Canon.Skein.DiscTangle

end
