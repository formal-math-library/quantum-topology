import Canon.Other.Proofs.Lemmas.Skein.BandModel.PlaneChart
import Canon.Other.Proofs.Lemmas.Skein.Bullock.CircleValue
import Canon.Other.Proofs.Lemmas.Skein.CurveIsotopy
import Canon.Other.Proofs.Lemmas.Skein.FlatLift
import Canon.Other.Proofs.Lemmas.Skein.Peripheral.SharedArc
import Canon.Other.Proofs.Lemmas.Manifold.Disc.Orientation

/-!
# A knot over a loop of a rectangle

A simple closed curve in a positive rectangle patch that runs along a short piece of the first
axis and otherwise stays above that piece is homotopic, off the piece, to a circle through it. So
its flat lift is, up to framing, the scalar `-(A² + A⁻²)`.
-/

noncomputable section

open Set Filter Function Module Real
open scoped Manifold ContDiff Topology

namespace Canon.Skein.BandModel

open PlanarCircle (planeOrientation circleCurve)
open SimpleClosedCurve (IsParameterChange)

/-- The coordinates of a pair, as a point of the plane. -/
def pairToPlane : (ℝ × ℝ) ≃L[ℝ] Plane :=
  (ContinuousLinearEquiv.finTwoArrow ℝ ℝ).symm.trans (EuclideanSpace.equiv (Fin 2) ℝ).symm

/-- The coordinates of a pair. -/
lemma pairToPlane_apply (p : ℝ × ℝ) : pairToPlane p = !₂[p.1, p.2] := by
  ext i; fin_cases i <;> simp [pairToPlane]

/-- The pairs and the points of the plane are oriented alike. -/
lemma isOrientationPreserving_pairToPlane :
    IsOrientationPreserving planeOrientation (standardOrientation 2) pairToPlane := by
  intro x
  have hd : differential 𝓘(ℝ, ℝ × ℝ) (𝓡 2) pairToPlane x =
      (pairToPlane : (ℝ × ℝ) →L[ℝ] Plane) := by
    show mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) pairToPlane x = _
    rw [mfderiv_eq_fderiv, pairToPlane.fderiv]
  have h1 : IsPositiveFrame realOrientation fun _ => (1 : ℝ) := by
    unfold realOrientation
    rw [Basis.isPositiveFrame_orientation, Basis.det_reindex]
    simp [Basis.det_apply, Basis.toMatrix_apply]
  have hp := (isPositiveFrame_prodOrientation_iff realOrientation realOrientation
    (fun _ => (1 : ℝ)) fun _ => (1 : ℝ)).2 (.inl ⟨h1, h1⟩)
  rw [hd]
  refine preservesOrientation_of_isPositiveFrame pairToPlane.bijective hp (by simp) ?_
  show IsPositiveFrame (euclideanOrientation 2) _
  unfold euclideanOrientation
  refine Eq.mpr (congrArg (IsPositiveFrame _) ?_) (isPositiveFrame_orientation_self
    ((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.reindex
      (finCongr finrank_euclideanSpace_fin.symm)))
  funext i
  have hz : ∀ j : Fin (finrank ℝ ℝ), j.val = 0 := fun j => by
    have := j.isLt
    simp only [finrank_self] at this
    omega
  obtain ⟨s, hs⟩ := (prodFrameEquiv ℝ ℝ).surjective (Fin.cast (by simp) i)
  simp only [frameMap, prodFrame, Function.comp_apply, ← hs, Equiv.symm_apply_apply]
  rcases s with j | j
  · have hi : (finCongr finrank_euclideanSpace_fin.symm).symm i = (0 : Fin 2) := Fin.ext (by
      have := congrArg Fin.val hs
      simp [prodFrameEquiv, hz j] at this
      simp [← this])
    rw [Basis.reindex_apply, hi]
    ext l
    fin_cases l <;> simp [pairToPlane_apply]
  · have hi : (finCongr finrank_euclideanSpace_fin.symm).symm i = (1 : Fin 2) := Fin.ext (by
      have := congrArg Fin.val hs
      simp [prodFrameEquiv, hz j] at this
      simp [← this])
    rw [Basis.reindex_apply, hi]
    ext l
    fin_cases l <;> simp [pairToPlane_apply]

section Parameter

/-- The inverse tangent is at most as large as its argument. -/
lemma abs_arctan_le (x : ℝ) : |arctan x| ≤ |x| := by
  have key : ∀ y, 0 ≤ y → arctan y ≤ y := fun y hy => by
    have h := le_tan (x := arctan y) (arctan_nonneg.2 hy) (arctan_lt_pi_div_two y)
    rwa [tan_arctan] at h
  rcases le_or_gt 0 x with h | h
  · rw [abs_of_nonneg h, abs_of_nonneg (arctan_nonneg.2 h)]
    exact key x h
  · have := key (-x) (by linarith)
    rw [arctan_neg] at this
    rw [abs_of_neg h, abs_of_neg
        (by rw [← neg_pos, ← arctan_neg]; exact arctan_pos.2 (neg_pos.2 h))]
    exact this

/-- A change of parameter of degree one that is a given increasing function `S` near `0`, provided
that `S` stays between `0` and the identity. -/
lemma exists_parameterChange_eq {S : ℝ → ℝ} (hS : ContDiff ℝ ∞ S)
    (hpos : ∀ t, |t| < 1 / 4 → 0 < deriv S t) (hle : ∀ t, t * (S t - t) ≤ 0) :
    ∃ u, IsParameterChange u ∧ (∀ t, |t| ≤ 1 / 12 → u t = S t) ∧ ∀ t, u (t + 1) = u t + 1 := by
  let g : ℝ → ℝ := fun w => smoothTransition (2 - 144 * w ^ 2) * (S w - w)
  have hgsm : ContDiff ℝ ∞ g :=
    (smoothTransition.contDiff.comp (by fun_prop)).mul (hS.sub contDiff_id)
  have hg0 : ∀ w, 1 / 8 ≤ |w| → g w = 0 := fun w hw => by
    have h2 : (1 / 8 : ℝ) ^ 2 ≤ |w| ^ 2 := pow_le_pow_left₀ (by norm_num) hw 2
    rw [sq_abs] at h2
    simp only [g, smoothTransition.zero_of_nonpos (show 2 - 144 * w ^ 2 ≤ 0 by nlinarith), zero_mul]
  let u : ℝ → ℝ := fun t => t + g (t - round t)
  have hloc : ∀ t, u =ᶠ[𝓝 t] fun s => s + g (s - round t) := fun t => by
    filter_upwards [Metric.ball_mem_nhds t (show (0 : ℝ) < 1 / 4 by norm_num)] with s hs
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hs
    obtain ⟨ht₁, ht₂⟩ := abs_le.1 (abs_sub_round t)
    obtain ⟨hs₁, hs₂⟩ := abs_le.1 (abs_sub_round s)
    simp only [u]
    rcases lt_trichotomy (round s) (round t) with h | h | h
    · have h' : (round s : ℝ) + 1 ≤ round t := by exact_mod_cast h
      rw [hg0 _ (le_abs.2 (.inl (by linarith))), hg0 _ (le_abs.2 (.inr (by linarith)))]
    · rw [h]
    · have h' : (round t : ℝ) + 1 ≤ round s := by exact_mod_cast h
      rw [hg0 _ (le_abs.2 (.inr (by linarith))), hg0 _ (le_abs.2 (.inl (by linarith)))]
  have hd : ∀ t, 0 < deriv u t := fun t => by
    rw [(hloc t).deriv_eq]
    set w := t - (round t : ℝ) with hw
    have hσ : HasDerivAt (fun s => smoothTransition (2 - 144 * s ^ 2))
        (deriv smoothTransition (2 - 144 * w ^ 2) * (-(288 * w))) w := by
      have h1 := ((smoothTransition.contDiff (n := ⊤)).differentiable (by simp)
        (2 - 144 * w ^ 2)).hasDerivAt
      refine h1.comp w ((((hasDerivAt_id w).pow 2).const_mul 144).const_sub 2 |>.congr_deriv ?_)
      simp; ring
    have hgd := hσ.mul ((hS.differentiable (by simp) w).hasDerivAt.sub (hasDerivAt_id w))
    have hgt : HasDerivAt (fun s => g (s - round t)) (deriv g w) t :=
      ((hgsm.differentiable (by simp) _).hasDerivAt).comp_sub_const t _
    have hder : HasDerivAt (fun s => s + g (s - round t)) (1 + deriv g w) t :=
      (hasDerivAt_id t).add hgt
    rw [hder.deriv]
    have hgw : deriv g w = _ := hgd.deriv
    rw [hgw]
    have hmono : 0 ≤ deriv smoothTransition (2 - 144 * w ^ 2) :=
      Monotone.deriv_nonneg smoothTransition.monotone
    have hcross := mul_nonneg hmono (neg_nonneg.2 (hle w))
    rcases eq_or_lt_of_le (smoothTransition.nonneg (2 - 144 * w ^ 2)) with h0 | h0
    · simp only [← h0, Pi.sub_apply, id]
      nlinarith
    · have hw4 : |w| < 1 / 4 := by
        have h2 : 0 < 2 - 144 * w ^ 2 := by
          by_contra h2
          rw [smoothTransition.zero_of_nonpos (not_lt.1 h2)] at h0
          exact lt_irrefl _ h0
        rw [abs_lt]; constructor <;> nlinarith
      have := mul_pos h0 (hpos w hw4)
      have := smoothTransition.le_one (2 - 144 * w ^ 2)
      simp only [Pi.sub_apply, id]
      nlinarith
  have hu : ContDiff ℝ ∞ u := contDiff_iff_contDiffAt.2 fun t =>
    (contDiffAt_id.add (hgsm.contDiffAt.comp t (contDiffAt_id.sub contDiffAt_const)))
      |>.congr_of_eventuallyEq (hloc t)
  have hshift : ∀ t, u (t + 1) = u t + 1 := fun t => by
    simp only [u, round_add_one, Int.cast_add, Int.cast_one, add_sub_add_right_eq_sub]
    ring
  refine ⟨u, ⟨hu, fun t => (hd t).ne', 1, .inl rfl, fun t => by simpa using hshift t⟩,
    fun t ht => ?_, hshift⟩
  obtain ⟨h₁, h₂⟩ := abs_le.1 ht
  have hr : round t = 0 := round_eq_zero_iff.2 ⟨by linarith, by linarith⟩
  simp only [u, g, hr, Int.cast_zero, sub_zero]
  rw [smoothTransition.one_of_one_le (by nlinarith [sq_abs t])]
  ring

/-- A cut-off line over which the right half of the unit circle lies near the first axis. -/
def arcLine (y : ℝ) : ℝ := √(1 - smoothTransition (2 - 3 * y ^ 2) * y ^ 2)

/-- The cut-off line is smooth. -/
lemma contDiff_arcLine : ContDiff ℝ ∞ arcLine := by
  refine (contDiff_const.sub ((smoothTransition.contDiff.comp (by fun_prop)).mul
    (contDiff_id.pow 2))).sqrt fun y => ?_
  have h0 := smoothTransition.nonneg (2 - 3 * y ^ 2)
  have h1 := smoothTransition.le_one (2 - 3 * y ^ 2)
  rcases le_or_gt (2 - 3 * y ^ 2) 0 with h | h
  · simp [smoothTransition.zero_of_nonpos h]
  · simp only [Function.comp_apply, id]
    nlinarith

/-- On the right arc the cut-off line meets the unit circle. -/
lemma arcLine_sin {x : ℝ} (hx : |x| ≤ π / 6) : arcLine (sin x) = cos x := by
  obtain ⟨h₁, h₂⟩ := abs_le.1 hx
  have hs : sin x ^ 2 ≤ 1 / 4 := by
    have ha := sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos]) (by linarith [pi_pos]) h₂
    have hb := sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos]) (by linarith [pi_pos]) h₁
    rw [sin_pi_div_six] at ha
    rw [sin_neg, sin_pi_div_six] at hb
    nlinarith
  rw [arcLine, smoothTransition.one_of_one_le (by linarith), one_mul, ← cos_sq',
    Real.sqrt_sq (cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos], by linarith [pi_pos]⟩)]

end Parameter

section Plane

/-- The rectangle of the plane with the given sides. -/
def rectangle (a₁ b₁ a₂ b₂ : ℝ) : Set Plane := {p | p 0 ∈ Ioo a₁ b₁ ∧ p 1 ∈ Ioo a₂ b₂}

/-- A rectangle is open. -/
lemma isOpen_rectangle (a₁ b₁ a₂ b₂ : ℝ) : IsOpen (rectangle a₁ b₁ a₂ b₂) :=
  (isOpen_Ioo.preimage (by fun_prop : Continuous fun p : Plane => p 0)).inter
    (isOpen_Ioo.preimage (by fun_prop : Continuous fun p : Plane => p 1))

/-- The compression of the line into `[-a₀ / 4, a₀ / 4]`, of slope `1 / (2π)` at `0`. -/
def compress (a₀ y : ℝ) : ℝ := a₀ * arctan (y / a₀) / (2 * π)

/-- The plane compressed into a small rectangle, sending the right arc of the unit circle onto
the first axis and the rest of the circle above it. -/
def squeeze (a₀ ε : ℝ) (q : Plane) : Plane :=
  !₂[compress a₀ (q 1), ε * arctan (arcLine (q 1) - q 0) / 2]

variable {a₀ ε : ℝ}

/-- The compression is small. -/
lemma abs_compress_le (ha₀ : 0 < a₀) (y : ℝ) : |compress a₀ y| ≤ a₀ / 4 := by
  have h₁ := arctan_lt_pi_div_two (y / a₀)
  have h₂ := neg_pi_div_two_lt_arctan (y / a₀)
  rw [compress, abs_div, abs_mul, abs_of_pos ha₀, abs_of_pos (show 0 < 2 * π by positivity),
    div_le_iff₀ (by positivity)]
  have : |arctan (y / a₀)| ≤ π / 2 := abs_le.2 ⟨by linarith, by linarith⟩
  calc a₀ * |arctan (y / a₀)| ≤ a₀ * (π / 2) := mul_le_mul_of_nonneg_left this ha₀.le
    _ = a₀ / 4 * (2 * π) := by ring

/-- The compression increases. -/
lemma hasDerivAt_compress (a₀ y : ℝ) :
    HasDerivAt (compress a₀) (a₀ * (1 / (1 + (y / a₀) ^ 2) * (1 / a₀)) / (2 * π)) y :=
  (((hasDerivAt_id y).div_const a₀).arctan.const_mul a₀).div_const _

/-- The compression is injective. -/
lemma compress_injective (ha₀ : 0 < a₀) : Injective (compress a₀) := fun x y h => by
  have := arctan_injective (mul_left_cancel₀ ha₀.ne'
    ((div_left_inj' (by positivity : 2 * π ≠ 0)).1 h))
  exact (div_left_inj' ha₀.ne').1 this

/-- The squeezed plane lies in a small rectangle. -/
lemma squeeze_mem (ha₀ : 0 < a₀) (hε : 0 < ε) (q : Plane) :
    squeeze a₀ ε q ∈ rectangle (-a₀) a₀ (-ε) ε := by
  obtain ⟨hv₁, hv₂⟩ := abs_le.1 (abs_compress_le ha₀ (q 1))
  have h₁ := arctan_lt_pi_div_two (arcLine (q 1) - q 0)
  have h₂ := neg_pi_div_two_lt_arctan (arcLine (q 1) - q 0)
  simp only [rectangle, squeeze, mem_ofPred_eq, Matrix.cons_val_zero, Matrix.cons_val_one, mem_Ioo]
  exact ⟨⟨by linarith, by linarith⟩, by nlinarith [pi_le_four], by nlinarith [pi_le_four]⟩

/-- The squeeze is injective. -/
lemma squeeze_injective (ha₀ : 0 < a₀) (hε : 0 < ε) : Injective (squeeze a₀ ε) := fun p q h => by
  have h0 : compress a₀ (p 1) = compress a₀ (q 1) := by
    simpa [squeeze] using congrArg (fun r : Plane => r 0) h
  have h1 : ε * arctan (arcLine (p 1) - p 0) / 2 = ε * arctan (arcLine (q 1) - q 0) / 2 := by
    simpa [squeeze] using congrArg (fun r : Plane => r 1) h
  have e1 := compress_injective ha₀ h0
  have e2 := arctan_injective (mul_left_cancel₀ hε.ne' ((div_left_inj' (two_ne_zero' ℝ)).1 h1))
  rw [e1] at e2
  ext i
  fin_cases i
  · show p 0 = q 0
    linarith
  · exact e1

/-- The squeeze is smooth. -/
lemma contDiff_squeeze (a₀ ε : ℝ) : ContDiff ℝ ∞ (squeeze a₀ ε) := by
  refine contDiff_piLp' 2 fun i => ?_
  fin_cases i
  · exact ((contDiff_const.mul (contDiff_arctan.comp ((contDiff_id.div_const a₀).comp
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff))).div_const _)
  · exact ((contDiff_const.mul (contDiff_arctan.comp ((contDiff_arcLine.comp
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff).sub
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff))).div_const _)

/-- The squeeze preserves the orientation. -/
lemma det_squeeze_pos (ha₀ : 0 < a₀) (hε : 0 < ε) (q : Plane) :
    0 < LinearMap.det (fderiv ℝ (squeeze a₀ ε) q).toLinearMap := by
  rw [det_eq_area]
  have hline : ∀ (v : Plane) (i : Fin 2) (d : ℝ),
      HasDerivAt (fun s : ℝ => squeeze a₀ ε (q + s • v) i) d 0 →
        fderiv ℝ (squeeze a₀ ε) q v i = d := by
    intro v i d hd
    have hq : HasDerivAt (fun s : ℝ => q + s • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add q
    have hF : HasFDerivAt (squeeze a₀ ε) (fderiv ℝ (squeeze a₀ ε) q) (q + (0 : ℝ) • v) := by
      simpa using ((contDiff_squeeze a₀ ε).differentiable (by simp) q).hasFDerivAt
    have h := (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt 0
      (hF.comp_hasDerivAt 0 hq)
    exact h.unique hd
  set z := arcLine (q 1) - q 0
  have e00 : fderiv ℝ (squeeze a₀ ε) q (EuclideanSpace.single 0 1) 0 = 0 :=
    hline _ _ _ (by simpa [squeeze] using hasDerivAt_const (0 : ℝ) (compress a₀ (q 1)))
  have e01 : fderiv ℝ (squeeze a₀ ε) q (EuclideanSpace.single 0 1) 1 =
      ε * (1 / (1 + z ^ 2) * -1) / 2 := by
    refine hline _ _ _ ?_
    have h1 : HasDerivAt (fun s : ℝ => arcLine (q 1) - (q 0 + s)) (-1) 0 :=
      ((hasDerivAt_id (0 : ℝ)).const_add (q 0)).const_sub _
    have h2 := (h1.arctan.const_mul ε).div_const 2
    simp only [add_zero] at h2
    simpa [squeeze] using h2
  have e10 : fderiv ℝ (squeeze a₀ ε) q (EuclideanSpace.single 1 1) 0 =
      a₀ * (1 / (1 + (q 1 / a₀) ^ 2) * (1 / a₀)) / (2 * π) := by
    refine hline _ _ _ ?_
    have h := ((hasDerivAt_compress a₀ (q 1 + 0)).comp 0
      ((hasDerivAt_id (0 : ℝ)).const_add (q 1)))
    simpa [squeeze, Function.comp_def] using h
  simp only [area, ContinuousLinearMap.coe_coe, e00, e01, e10]
  have hz : 0 < 1 / (1 + z ^ 2) := by positivity
  have hv : 0 < a₀ * (1 / (1 + (q 1 / a₀) ^ 2) * (1 / a₀)) / (2 * π) := by positivity
  nlinarith [mul_pos (mul_pos hε hz) hv]

/-- Two paths in a rectangle with the same ends on the first axis, both above the axis over a set
`S` of its points, are homotopic relative to the ends off these points. -/
lemma exists_homotopy_above {P Q : ℝ → Plane} (hP : Continuous P) (hQ : Continuous Q)
    {a b a₁ b₁ a₂ b₂ : ℝ} (hPU : ∀ t, P t ∈ rectangle a₁ b₁ a₂ b₂)
    (hQU : ∀ t, Q t ∈ rectangle a₁ b₁ a₂ b₂) (h₀ : (0 : ℝ) ∈ Ioo a₂ b₂) {S : Set ℝ}
    (hends : ∀ t, t = a ∨ t = b → P t = Q t ∧ P t 1 = 0 ∧ P t 0 ∉ S)
    (hPabove : ∀ t ∈ Icc a b, P t 0 ∈ S → 0 < P t 1)
    (hQabove : ∀ t ∈ Icc a b, Q t 0 ∈ S → 0 < Q t 1) :
    ∃ G : ℝ × ℝ → Plane, Continuous G ∧ (∀ p, G p ∈ rectangle a₁ b₁ a₂ b₂) ∧
      (∀ t, G (0, t) = P t) ∧ (∀ t, G (1, t) = Q t) ∧
      (∀ s t, t = a ∨ t = b → G (s, t) = P t) ∧
      ∀ p ∈ Icc 0 1 ×ˢ Icc a b, G p 0 ∈ S → G p 1 ≠ 0 := by
  let bump : ℝ → ℝ := fun t => min 1 (max 0 ((t - a) * (b - t)))
  have hbump : ∀ t, bump t ∈ Icc (0 : ℝ) 1 := fun t =>
    ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩
  let up : ℝ → ℝ → ℝ := fun t y => (1 - bump t) * max y 0 + bump t * (b₂ / 2)
  have hupnn : ∀ t y, 0 ≤ up t y := fun t y => by
    have := mul_nonneg (sub_nonneg.2 (hbump t).2) (le_max_right y 0)
    have := mul_nonneg (hbump t).1 (half_pos h₀.2).le
    simp only [up]; linarith
  have hup : ∀ t y, 0 < y ∨ 0 < bump t → 0 < up t y := fun t y h => by
    have h2 := mul_nonneg (sub_nonneg.2 (hbump t).2) (le_max_right y 0)
    rcases eq_or_lt_of_le (hbump t).1 with hb | hb
    · simp only [up, ← hb] at h ⊢
      rw [max_eq_left (h.resolve_right (lt_irrefl _)).le]
      linarith [h.resolve_right (lt_irrefl _)]
    · have := mul_pos hb (half_pos h₀.2)
      simp only [up]; linarith
  have hupU : ∀ t y, y ∈ Ioo a₂ b₂ → up t y ∈ Ioo a₂ b₂ := fun t y hy =>
    convex_Ioo a₂ b₂ (x := max y 0) ⟨lt_max_of_lt_left hy.1, max_lt hy.2 h₀.2⟩
      (y := b₂ / 2) ⟨by linarith [h₀.1, h₀.2], by linarith [h₀.2]⟩ (sub_nonneg.2 (hbump t).2)
      (hbump t).1 (by ring)
  let step : ℝ → ℝ := fun z => min 1 (max 0 z)
  have hstep : ∀ z, step z ∈ Icc (0 : ℝ) 1 := fun z =>
    ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩
  have hstep0 : ∀ z ≤ 0, step z = 0 := fun z hz => by simp [step, hz]
  have hstep1 : ∀ z, 1 ≤ z → step z = 1 := fun z hz => by
    simp [step, (zero_le_one.trans hz : (0 : ℝ) ≤ z), hz]
  let G : ℝ × ℝ → Plane := fun p =>
    !₂[P p.2 0 + step (3 * p.1 - 1) * (Q p.2 0 - P p.2 0),
      P p.2 1 + step (3 * p.1) * (up p.2 (P p.2 1) - P p.2 1) +
        step (3 * p.1 - 1) * (up p.2 (Q p.2 1) - up p.2 (P p.2 1)) +
        step (3 * p.1 - 2) * (Q p.2 1 - up p.2 (Q p.2 1))]
  -- the three stages
  have hstage : ∀ s t, G (s, t) = !₂[P t 0, P t 1 + step (3 * s) * (up t (P t 1) - P t 1)] ∨
      (∃ r ∈ Icc (0 : ℝ) 1, G (s, t) = !₂[P t 0 + r * (Q t 0 - P t 0),
        up t (P t 1) + r * (up t (Q t 1) - up t (P t 1))]) ∨
      ∃ r ∈ Icc (0 : ℝ) 1, G (s, t) = !₂[Q t 0, up t (Q t 1) + r * (Q t 1 - up t (Q t 1))] := by
    intro s t
    rcases le_or_gt (3 * s) 1 with h | h
    · left
      simp only [G, hstep0 _ (sub_nonpos.2 h), hstep0 (3 * s - 2) (by linarith)]
      simp
    rcases le_or_gt (3 * s) 2 with h' | h'
    · refine .inr (.inl ⟨_, hstep (3 * s - 1), ?_⟩)
      simp only [G, hstep1 (3 * s) h.le, hstep0 (3 * s - 2) (by linarith)]
      simp
    · refine .inr (.inr ⟨_, hstep (3 * s - 2), ?_⟩)
      simp only [G, hstep1 (3 * s) h.le, hstep1 (3 * s - 1) (by linarith)]
      simp
  have hend : ∀ t, t = a ∨ t = b → bump t = 0 ∧ up t (P t 1) = 0 ∧ up t (Q t 1) = 0 := by
    intro t ht
    have hb : bump t = 0 := by rcases ht with rfl | rfl <;> simp [bump]
    have := (hends t ht).2.1
    simp [up, hb, this, ← (hends t ht).1]
  refine ⟨G, by simp only [G, up, step, bump]; fun_prop, ?_, fun t => ?_, fun t => ?_,
    fun s t ht => ?_, ?_⟩
  · rintro ⟨s, t⟩
    have hlerp : ∀ {lo hi x y r : ℝ}, x ∈ Ioo lo hi → y ∈ Ioo lo hi → r ∈ Icc (0 : ℝ) 1 →
        x + r * (y - x) ∈ Ioo lo hi := fun {lo hi x y r} hx hy hr => by
      simpa [smul_eq_mul] using (convex_Ioo lo hi).add_smul_sub_mem hx hy hr
    rcases hstage s t with h | ⟨r, hr, h⟩ | ⟨r, hr, h⟩ <;> rw [h]
    · exact ⟨by simpa using (hPU t).1,
        by simpa using hlerp (hPU t).2 (hupU t _ (hPU t).2) (hstep _)⟩
    · exact ⟨by simpa using hlerp (hPU t).1 (hQU t).1 hr,
        by simpa using hlerp (hupU t _ (hPU t).2) (hupU t _ (hQU t).2) hr⟩
    · exact ⟨by simpa using (hQU t).1,
        by simpa using hlerp (hupU t _ (hQU t).2) (hQU t).2 hr⟩
  · ext i; fin_cases i <;> simp [G, step]
  · ext i
    fin_cases i <;> simp [G, hstep1 _ (show (1 : ℝ) ≤ 3 by norm_num),
      hstep1 _ (show (1 : ℝ) ≤ 3 - 1 by norm_num), hstep1 _ (show (1 : ℝ) ≤ 3 - 2 by norm_num)]
  · obtain ⟨e, e1, -⟩ := hends t ht
    have e0 : Q t 1 = 0 := e ▸ e1
    ext i
    fin_cases i
    · simp [G, ← e]
    · simp [G, up, (hend t ht).1, e1, e0]
  rintro ⟨s, t⟩ ⟨-, ht⟩ hx hy
  have hopen : t = a ∨ t = b ∨ 0 < bump t := by
    rcases eq_endpoints_or_mem_Ioo_of_mem_Icc ht with h | h | h
    exacts [.inl h, .inr (.inl h), .inr (.inr (lt_min one_pos
      (lt_max_of_lt_right (mul_pos (sub_pos.2 h.1) (sub_pos.2 h.2)))))]
  rcases hopen with h | h | hb
  · obtain ⟨e, -, hn⟩ := hends t (.inl h)
    rcases hstage s t with h' | ⟨r, -, h'⟩ | ⟨r, -, h'⟩ <;> rw [h'] at hx <;> simp [← e] at hx <;>
      exact hn hx
  · obtain ⟨e, -, hn⟩ := hends t (.inr h)
    rcases hstage s t with h' | ⟨r, -, h'⟩ | ⟨r, -, h'⟩ <;> rw [h'] at hx <;> simp [← e] at hx <;>
      exact hn hx
  rcases hstage s t with h | ⟨r, hr, h⟩ | ⟨r, hr, h⟩ <;> rw [h] at hx hy <;> simp at hx hy
  · have h₁ := hPabove t ht hx
    have h₂ := hup t (P t 1) (.inr hb)
    rcases eq_or_lt_of_le (hstep (3 * s)).2 with h' | h'
    · rw [h'] at hy; linarith
    · nlinarith [mul_pos (sub_pos.2 h') h₁, mul_nonneg (hstep (3 * s)).1 h₂.le]
  · have h₁ := hup t (P t 1) (.inr hb)
    have h₂ := hup t (Q t 1) (.inr hb)
    rcases eq_or_lt_of_le hr.1 with h' | h'
    · rw [← h'] at hy; linarith
    · nlinarith [mul_pos h' h₂, mul_nonneg (sub_nonneg.2 hr.2) h₁.le]
  · have h₁ := hQabove t ht hx
    rcases eq_or_lt_of_le hr.1 with h' | h'
    · rw [← h'] at hy
      linarith [hup t (Q t 1) (.inl h₁)]
    · nlinarith [mul_pos h' h₁, mul_nonneg (sub_nonneg.2 hr.2) (hupnn t (Q t 1))]

end Plane

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F] [T2Space F]
  {o : ManifoldOrientation I F} {R : Type*} [CommRing R] {A : Rˣ}

/-- A smooth injective orientation preserving image of the unit circle. -/
def circleImage {f : ℝ × ℝ → F} (hf : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ f) (hinj : Injective f)
    (ho : IsOrientationPreserving planeOrientation o f) : SimpleClosedCurve I F where
  toFun := f ∘ circleCurve
  contMDiff_toFun := hf.comp PlanarCircle.contDiff_circleCurve.contMDiff
  periodic t := congrArg f (by simp [circleCurve, mul_add])
  injective_mod s t h :=
    ((PlanarCircle.circleKnot PlanarCircle.half).isFramedLinkBand.injective
      (0 : Fin 1) (0 : Fin 1) s t (Prod.ext (hinj h) rfl)).2
  immersion t h0 := by
    have hd := (PlanarCircle.hasDerivAt_circleCurve t).hasFDerivAt.hasMFDerivAt
    rw [mfderiv_comp t (hf.mdifferentiableAt (by simp)) hd.mdifferentiableAt] at h0
    have h0' : mfderiv 𝓘(ℝ) 𝓘(ℝ, ℝ × ℝ) circleCurve t (1 : ℝ) = 0 :=
      ho.injective_mfderiv _ (h0.trans (map_zero _).symm)
    rw [hd.mfderiv] at h0'
    replace h0' : (1 : ℝ) • ((-sin (2 * π * t) * (2 * π), cos (2 * π * t) * (2 * π)) : ℝ × ℝ)
        = 0 := h0'
    simp [Prod.ext_iff, pi_ne_zero] at h0'
    have := sin_sq_add_cos_sq (2 * π * t)
    simp [h0'] at this

/-- A simple closed curve in a positive rectangle patch which runs along `[-a₀, a₀]` on the first
axis, and lies above the axis at its other points over that interval, is up to framing the
scalar `-(A² + A⁻²)`. -/
theorem mk_flatLift_isFramingMultiple_of_rectangle (hE : finrank ℝ E = 2) {f : Plane → F}
    {a₁ b₁ a₂ b₂ : ℝ} (hf : IsPositivePatch o (rectangle a₁ b₁ a₂ b₂) f)
    (γ : SimpleClosedCurve I F) {c : ℝ → Plane} (hc : Continuous c)
    (hcU : ∀ t, c t ∈ rectangle a₁ b₁ a₂ b₂) (hγ : ∀ t, γ t = f (c t))
    {a₀ : ℝ} (ha₀ : 0 < a₀) (hcore : ∀ t, |t| ≤ a₀ → c t = !₂[t, 0])
    (hside : ∀ t, |c t 0| ≤ a₀ → c t 1 ≤ 0 → ∃ n : ℤ, |t - n| ≤ a₀) :
    IsFramingMultiple (thickeningOrientation o) R A (SkeinAlgebra.mk o R A γ.flatLift)
      (-((A : R) ^ 2 + (↑A⁻¹ : R) ^ 2) • (1 : SkeinAlgebra o R A)) := by
  have hUo := isOpen_rectangle a₁ b₁ a₂ b₂
  have hcper : Periodic c 1 := fun t => hf.injOn (hcU _) (hcU _) (by
    rw [← hγ, ← hγ]; exact γ.periodic t)
  have hin₁ := (hcU a₀).1
  have hin₀ := (hcU (-a₀)).1
  have hin₂ := (hcU 0).2
  rw [hcore _ (abs_of_pos ha₀).le] at hin₁
  rw [hcore _ (by rw [abs_neg, abs_of_pos ha₀])] at hin₀
  rw [hcore _ (by rw [abs_zero]; exact ha₀.le)] at hin₂
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mem_Ioo] at hin₁ hin₀ hin₂
  set ε := min b₂ (-a₂)
  have hε : 0 < ε := lt_min hin₂.2 (by linarith [hin₂.1])
  have hε₁ : ε ≤ b₂ := min_le_left _ _
  have hε₂ : a₂ ≤ -ε := by linarith [min_le_right b₂ (-a₂)]
  -- the circle through the piece
  have hΨU : ∀ q, squeeze a₀ ε q ∈ rectangle a₁ b₁ a₂ b₂ := fun q => by
    obtain ⟨⟨h₁, h₂⟩, h₃, h₄⟩ := squeeze_mem ha₀ hε q
    exact ⟨⟨by linarith [hin₀.1], by linarith [hin₁.2]⟩, by linarith, by linarith⟩
  have hg := hf.comp hUo isOpen_univ (contDiff_squeeze a₀ ε).contDiffOn (fun q _ => hΨU q)
    (squeeze_injective ha₀ hε).injOn fun q _ => det_squeeze_pos ha₀ hε q
  let f' : ℝ × ℝ → F := f ∘ squeeze a₀ ε ∘ pairToPlane
  have hf' : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ f' :=
    (contMDiffOn_univ.1 hg.smooth).comp pairToPlane.contDiff.contMDiff
  have hf'inj : Injective f' := (injOn_univ.1 hg.injOn).comp pairToPlane.injective
  have hf'o : IsOrientationPreserving planeOrientation o f' := fun x =>
    (hg.positive (pairToPlane x) trivial).comp (isOrientationPreserving_pairToPlane x)
      ((contMDiffOn_univ.1 hg.smooth).mdifferentiableAt (by simp))
      (pairToPlane.contDiff.contMDiff.mdifferentiableAt (n := ∞) (by simp))
  set δ := circleImage hf' hf'inj hf'o
  have hvalue := PlanarCircle.mk_isFramingMultiple_of_circle (o := o) (R := R) (A := A) hE
    (L := δ.flatLift) rfl hf' hf'inj hf'o fun _ _ => rfl
  refine IsFramingMultiple.trans ?_ hvalue
  -- the parameter of the piece
  let S : ℝ → ℝ := fun t => compress a₀ (sin (2 * π * t))
  have hSsm : ContDiff ℝ ∞ S := (contDiff_const.mul (contDiff_arctan.comp
    ((contDiff_sin.comp (contDiff_const.mul contDiff_id)).div_const a₀))).div_const _
  have hSpos : ∀ t, |t| < 1 / 4 → 0 < deriv S t := fun t ht => by
    have h1 : HasDerivAt (fun x => sin (2 * π * x)) (cos (2 * π * t) * (2 * π)) t := by
      simpa using ((hasDerivAt_id t).const_mul (2 * π)).sin
    rw [show deriv S t = _ from ((hasDerivAt_compress a₀ _).comp t h1).deriv]
    obtain ⟨h₁, h₂⟩ := abs_lt.1 ht
    have := cos_pos_of_mem_Ioo (x := 2 * π * t)
      ⟨by nlinarith [pi_pos], by nlinarith [pi_pos]⟩
    positivity
  have hSabs : ∀ t, |S t| ≤ |t| := fun t => by
    have h := abs_arctan_le (sin (2 * π * t) / a₀)
    have hs : |sin (2 * π * t)| ≤ 2 * π * |t| := by
      simpa [abs_mul, abs_of_pos pi_pos] using abs_sin_le_abs (x := 2 * π * t)
    simp only [S, compress]
    rw [abs_div, abs_mul, abs_of_pos ha₀, abs_of_pos (show 0 < 2 * π by positivity),
      div_le_iff₀ (by positivity)]
    rw [abs_div, abs_of_pos ha₀, le_div_iff₀ ha₀] at h
    linarith
  obtain ⟨u, hu, huS, hu1⟩ := exists_parameterChange_eq hSsm hSpos fun t => by
    have := abs_le.1 (hSabs t)
    rcases le_or_gt 0 t with h | h
    · rw [abs_of_nonneg h] at this; nlinarith
    · rw [abs_of_neg h] at this; nlinarith
  set γ' := γ.reparam u hu
  have hγ' : SkeinAlgebra.mk o R A γ.flatLift = SkeinAlgebra.mk o R A γ'.flatLift :=
    SkeinAlgebra.mk_eq_of_isIsotopic o R A
      (SimpleClosedCurve.flatLift_isIsotopic_of_range_eq
          (SimpleClosedCurve.range_reparam γ hu).symm)
  rw [hγ']
  set a := min a₀ (1 / 12)
  have ha : 0 < a := lt_min ha₀ (by norm_num)
  have haa₀ : a ≤ a₀ := min_le_left _ _
  have ha12 : a ≤ 1 / 12 := min_le_right _ _
  let P : ℝ → Plane := fun t => c (u t)
  let Q : ℝ → Plane := fun t => squeeze a₀ ε (pairToPlane (circleCurve t))
  have hPcore : ∀ t, |t| ≤ a → P t = !₂[S t, 0] := fun t ht => by
    simp only [P]
    rw [huS t (ht.trans ha12), hcore _ ((hSabs t).trans (ht.trans haa₀))]
  have hQcore : ∀ t, |t| ≤ a → Q t = !₂[S t, 0] := fun t ht => by
    have : |2 * π * t| ≤ π / 6 := by
      rw [abs_mul, abs_of_pos (show 0 < 2 * π by positivity)]
      nlinarith [pi_pos, ht.trans ha12]
    simp [Q, squeeze, S, pairToPlane_apply, circleCurve, arcLine_sin this]
  have hshift : ∀ τ (n : ℤ), u (τ + n) = u τ + n := fun τ n => by
    induction n using Int.induction_on with
    | zero => simp
    | succ q ih => push_cast at ih ⊢; rw [← add_assoc, hu1, ih]; ring
    | pred q ih =>
      push_cast at ih ⊢
      have := hu1 (τ + (-(q : ℝ) - 1))
      rw [show τ + (-(q : ℝ) - 1) + 1 = τ + -(q : ℝ) by ring, ih] at this
      linarith
  -- the points over the core
  set T₀ : Set ℝ := S '' Icc (-(a / 2)) (a / 2)
  have hnot : ∀ t, |t| ≤ a → t ∉ Icc (-(a / 2)) (a / 2) → S t ∉ T₀ := by
    rintro t ht hnt ⟨τ, hτ, he⟩
    have hτ' : |τ| ≤ a := (abs_le.2 ⟨hτ.1, hτ.2⟩).trans (by linarith)
    rw [← huS τ (hτ'.trans ha12), ← huS t (ht.trans ha12)] at he
    exact hnt (hu.injective he ▸ hτ)
  have hperQ : ∀ t, Q (1 + t) = Q t := fun t => by
    simp [Q, circleCurve, mul_add, add_comm (2 * π)]
  have hperP : ∀ t, P (1 + t) = P t := fun t => by
    simp only [P]; rw [add_comm, hu1, hcper]
  have habove := @exists_homotopy_above P Q (hc.comp hu.contDiff.continuous)
    ((contDiff_squeeze a₀ ε).continuous.comp
      (pairToPlane.continuous.comp PlanarCircle.contDiff_circleCurve.continuous))
    a (1 - a) a₁ b₁ a₂ b₂ (fun t => hcU _) (fun t => hΨU _) hin₂ T₀
  refine (habove (fun t ht => ?_) (fun t ht hS => ?_) fun t ht hS => ?_).elim
    fun G ⟨hGc, hGU, hG0, hG1, hGe, hGS⟩ => ?_
  rotate_right
  · refine isFramingMultiple_mk_flatLift_of_sharedArc hE o R A γ' δ (α := a / 2) (a := a)
      (by positivity) (by linarith) (by linarith) (fun t ht => ?_) (fun p => f (G p))
      (hf.smooth.continuousOn.comp hGc.continuousOn fun p _ => hGU p) (fun p hp => ?_)
      (fun t _ => ?_) (fun t _ => ?_) (fun s _ => ?_) (fun s _ => ?_)
    · show f (Q t) = γ (u t)
      rw [hγ]
      congr 1
      exact (hQcore t (abs_le.2 ⟨ht.1, ht.2⟩)).trans (hPcore t (abs_le.2 ⟨ht.1, ht.2⟩)).symm
    · rintro ⟨τ, hτ, he⟩
      change γ (u τ) = _ at he
      rw [hγ] at he
      have he' := (hf.injOn (hcU _) (hGU p) he).symm.trans
        (hPcore τ ((abs_le.2 ⟨hτ.1, hτ.2⟩).trans (by linarith)))
      exact hGS p hp (by rw [he']; exact ⟨τ, hτ, by simp⟩) (by rw [he']; simp)
    · show f (G (0, t)) = γ (u t)
      rw [hγ, hG0]
    · show f (G (1, t)) = f (Q t)
      rw [hG1]
    · show f (G (s, a)) = γ (u a)
      rw [hγ, hGe s a (.inl rfl)]
    · show f (G (s, 1 - a)) = γ (u (1 - a))
      rw [hγ, hGe s (1 - a) (.inr rfl)]
  · -- the ends
    obtain ⟨t', ht', hP', hQ', hn⟩ : ∃ t', |t'| ≤ a ∧ P t = P t' ∧ Q t = Q t' ∧
        t' ∉ Icc (-(a / 2)) (a / 2) := by
      rcases ht with rfl | rfl
      · exact ⟨a, (abs_of_pos ha).le, rfl, rfl, fun h => by linarith [h.2]⟩
      · refine ⟨-a, by rw [abs_neg, abs_of_pos ha], ?_, ?_, fun h => by linarith [h.1]⟩
        · rw [show (1 : ℝ) - a = 1 + -a by ring, hperP]
        · rw [show (1 : ℝ) - a = 1 + -a by ring, hperQ]
    rw [hP', hQ', hPcore _ ht', hQcore _ ht']
    exact ⟨rfl, by simp, by simpa using hnot t' ht' hn⟩
  · -- the curve is above the piece
    by_contra hle
    obtain ⟨τ, hτ, hτS⟩ := hS
    have hτa : |τ| ≤ a := (abs_le.2 ⟨hτ.1, hτ.2⟩).trans (by linarith)
    obtain ⟨n, hn⟩ := hside (u t)
      (show |P t 0| ≤ a₀ by rw [← hτS]; exact (hSabs τ).trans (hτa.trans haa₀)) (not_lt.1 hle)
    have hP' : P t = !₂[u t - n, 0] := by
      rw [← hcore _ hn]
      simpa [P] using (hcper.sub_int_mul_eq (x := u t) n).symm
    rw [hP', ← huS τ (hτa.trans ha12)] at hτS
    simp at hτS
    have := hu.injective (show u t = u (τ + n) by rw [hshift]; linarith)
    have h1 : (0 : ℝ) < n := by linarith [ht.1, hτ.2]
    have h2 : (n : ℝ) < 1 := by linarith [ht.2, hτ.1]
    norm_cast at h1 h2
    omega
  · -- the circle is above the piece
    obtain ⟨τ, hτ, hτS⟩ := hS
    have hτa : |τ| ≤ a := (abs_le.2 ⟨hτ.1, hτ.2⟩).trans (by linarith)
    have hτ2 : |τ| ≤ a / 2 := abs_le.2 ⟨hτ.1, hτ.2⟩
    have hsin : sin (2 * π * τ) = sin (2 * π * t) :=
      compress_injective ha₀ (hτS.trans (by simp [Q, squeeze, pairToPlane_apply, circleCurve]))
    have hcos : cos (2 * π * t) < cos (2 * π * τ) := by
      have e1 : cos (2 * π * t) ≤ cos (2 * π * a) := by
        rcases le_or_gt t (1 / 2) with hle | hgt
        · exact cos_le_cos_of_nonneg_of_le_pi (by positivity) (by nlinarith [pi_pos])
            (by nlinarith [pi_pos, ht.1])
        · rw [← cos_two_pi_sub (2 * π * t)]
          exact cos_le_cos_of_nonneg_of_le_pi (by positivity) (by nlinarith [pi_pos])
            (by nlinarith [pi_pos, ht.2])
      have e2 : cos (2 * π * a) < cos (2 * π * τ) := by
        rw [← cos_abs (2 * π * τ), abs_mul, abs_of_pos (show 0 < 2 * π by positivity)]
        exact cos_lt_cos_of_nonneg_of_le_pi (by positivity) (by nlinarith [pi_pos])
          (by nlinarith [pi_pos])
      exact e1.trans_lt e2
    have harc' : arcLine (sin (2 * π * t)) = cos (2 * π * τ) := by
      rw [← hsin]
      refine arcLine_sin ?_
      rw [abs_mul, abs_of_pos (show 0 < 2 * π by positivity)]
      nlinarith [pi_pos]
    have h1 : Q t 1 = ε * arctan (cos (2 * π * τ) - cos (2 * π * t)) / 2 := by
      simp [Q, squeeze, pairToPlane_apply, circleCurve, harc']
    have := arctan_pos.2 (sub_pos.2 hcos)
    rw [h1]; positivity

end Canon.Skein.BandModel

end
