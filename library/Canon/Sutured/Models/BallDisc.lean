/-
The equatorial disc of the ball with one suture, crossed upwards by the field of the ball.
-/
import Canon.Lemmas.Sutured.DiagramOfField.Frames
import Canon.Sutured.Basic.Sanity
import Canon.Sutured.Models.BallField
import Canon.Sutured.Spinc

/-!
# The disc of the ball with one suture

The field of the ball enters through the lower cap, leaves through the upper one and is vertical on
the annulus.  Its height is `-1` on the lower cap, `1` on the upper one and zero on the suture, and
increases along it away from the edges of the annulus.  The field crosses the open equatorial disc,
which the suture bounds, upwards; so it is the positive normal of the disc in exactly those
parametrisations that keep the orientation.

## Main results

* `Sutured.Test.isBoundaryVector_ballFlow`: the field at the boundary.
* `Sutured.Test.ballHeight_boundary`: the height at the boundary.
* `Sutured.Test.ballHeight_increases`: the height increases along the field.
* `Sutured.Test.isPositiveFrame_equatorDisc_comp_iff`: the orientation of the disc.
-/

namespace Sutured

open scoped Manifold ContDiff
open Module

/-- A linear map of the plane is injective if a vector followed by the images of `1` and `i` is a
positive frame. -/
theorem injective_of_isPositiveFrame {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
    {o : Manifold.Orientation (𝓡∂ 3) M} {p : M} {w : TangentSpace (𝓡∂ 3) p}
    {L : ℂ →L[ℝ] TangentSpace (𝓡∂ 3) p} (h : IsPositiveFrame o p ![w, L 1, L Complex.I]) :
    Function.Injective L := by
  obtain ⟨b, hb, -⟩ := h
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  have hlin : v.re • L 1 + v.im • L Complex.I = 0 := by
    rw [← L.map_smul, ← L.map_smul, ← L.map_add, ← hv]
    simp [Complex.re_add_im]
  have h1 : b (Fin.cast finrank_euclideanSpace_fin.symm 1) = L 1 := hb _
  have h2 : b (Fin.cast finrank_euclideanSpace_fin.symm 2) = L Complex.I := hb _
  rw [← h1, ← h2] at hlin
  have := congrArg b.repr hlin
  simp only [map_add, map_smul, Basis.repr_self, map_zero] at this
  have r := congrArg (fun f => f (Fin.cast finrank_euclideanSpace_fin.symm 1)) this
  have i := congrArg (fun f => f (Fin.cast finrank_euclideanSpace_fin.symm 2)) this
  simp [Fin.ext_iff] at r i
  exact Complex.ext r i

end Sutured

namespace Sutured.Test

open scoped Manifold ContDiff RealInnerProductSpace
open Module Set Manifold Topology

noncomputable section

theorem sq_band_two (p : Circle × ℝ) : (band p).val 2 ^ 2 = p.2 ^ 2 / (1 + p.2 ^ 2) := by
  show bandPoint p 2 ^ 2 = _
  rw [bandPoint_apply_two, div_pow, Real.sq_sqrt (by positivity)]

theorem mvfderiv_band_vertical (z : Circle) (t : ℝ) :
    mvfderiv (𝓡∂ 3) (ClosedBall.val : ClosedBall 3 → EuclideanSpace ℝ (Fin 3)) (band (z, t))
        (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) (fun s : ℝ => band (z, s)) t (1 : ℝ)) =
      (Real.sqrt (1 + t ^ 2))⁻¹ ^ 3 • !₂[-(t * (z : ℂ).re), -(t * (z : ℂ).im), 1] := by
  have hc : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡∂ 3) (fun s : ℝ => band (z, s)) t :=
    ((contMDiff_band.comp (contMDiff_const.prodMk contMDiff_id)) t).mdifferentiableAt (by simp)
  have h1 := mvfderiv_comp_mfderiv (x := t)
    ((ClosedBall.contMDiff_val (n := 3) (band (z, t))).mdifferentiableAt (by simp)) hc
  have h2 := congrArg (fun L => L (1 : ℝ)) h1
  refine h2.symm.trans ?_
  have hr2 : (Real.sqrt (1 + t ^ 2))⁻¹ ^ 2 * (1 + t ^ 2) = 1 := by
    rw [inv_pow, Real.sq_sqrt (by positivity)]; field_simp
  have hd : HasDerivAt (fun s : ℝ => (band (z, s)).val)
      ((Real.sqrt (1 + t ^ 2))⁻¹ ^ 3 • !₂[-(t * (z : ℂ).re), -(t * (z : ℂ).im), 1]) t := by
    refine hasDerivAt_euclidean fun i => ?_
    have h := hasDerivAt_sqrt_inv t
    fin_cases i
    · refine ((h.mul_const (z : ℂ).re).congr_deriv ?_).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun s => by simp [band, bandPoint])
      simp
      ring
    · refine ((h.mul_const (z : ℂ).im).congr_deriv ?_).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun s => by simp [band, bandPoint])
      simp
      ring
    · refine ((h.mul (hasDerivAt_id t)).congr_deriv ?_).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun s => by simp [band, bandPoint])
      simp
      linear_combination (-(Real.sqrt (1 + t ^ 2))⁻¹) * hr2
  show mvfderiv 𝓘(ℝ, ℝ) (ClosedBall.val ∘ fun s : ℝ => band (z, s)) t (1 : ℝ) = _
  simp only [mvfderiv]
  rw [mfderiv_eq_fderiv]
  exact congrArg (fun L : ℝ →L[ℝ] _ => L 1) hd.hasFDerivAt.fderiv |>.trans (by simp)

/-- The field of the ball has the boundary behaviour of the sutured manifold. -/
theorem isBoundaryVector_ballFlow (q : ClosedBall 3) :
    ballSutured.IsBoundaryVector q (ballFlow q) := by
  have hc : (0 : ℝ) < (Real.sqrt 2)⁻¹ := by positivity
  have hc2 : ((Real.sqrt 2)⁻¹ : ℝ) ^ 2 = 1 / 2 := by linarith [two_mul_inv_sqrt_two_sq]
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨⟨hn, hz⟩, hA⟩
    rw [annuli_ballSutured] at hA
    have hz' : (Real.sqrt 2)⁻¹ < q.val 2 := by
      rcases (show (Real.sqrt 2)⁻¹ ≤ q.val 2 by simpa using hz).lt_or_eq with h | h
      · exact h
      · exact absurd ⟨hn, by rw [← h, abs_of_pos hc]⟩ hA
    rw [ClosedBall.isOutwardPointing_iff_inner_pos hn, mvfderiv_val_ballFlow, inner_ambientFlow,
      hn, one_pow, mul_one]
    have := radialWeight_lt_one (u := q.val) (by nlinarith)
    nlinarith
  · rintro ⟨⟨hn, hz⟩, hA⟩
    rw [annuli_ballSutured] at hA
    have hz' : q.val 2 < -(Real.sqrt 2)⁻¹ := by
      rcases (show (Real.sqrt 2)⁻¹ ≤ -q.val 2 by simpa using hz).lt_or_eq with h | h
      · linarith
      · exact absurd ⟨hn, by rw [show q.val 2 = -(Real.sqrt 2)⁻¹ by linarith, abs_neg,
          abs_of_pos hc]⟩ hA
    rw [ClosedBall.isOutwardPointing_iff_inner_pos hn, map_neg, inner_neg_left,
      mvfderiv_val_ballFlow, inner_ambientFlow, hn, one_pow, mul_one]
    have := radialWeight_lt_one (u := q.val) (by nlinarith)
    nlinarith
  · rintro i z t ht rfl
    refine ⟨Real.sqrt (1 + t ^ 2), by positivity, ?_⟩
    show ballFlow (band (z, t)) = Real.sqrt (1 + t ^ 2) •
      mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) (fun s : ℝ => band (z, s)) t (1 : ℝ)
    apply (ClosedBall.bijective_mvfderiv_val (band (z, t))).1
    rw [map_smul, mvfderiv_band_vertical, mvfderiv_val_ballFlow, ambientFlow, radialWeight_eq_one
      (by rw [sq_band_two, div_le_iff₀ (by positivity)]; nlinarith [ht.1, ht.2])]
    have h2 : Real.sqrt (1 + t ^ 2) ^ 2 = 1 + t ^ 2 := Real.sq_sqrt (by positivity)
    have hne : Real.sqrt (1 + t ^ 2) ≠ 0 := by positivity
    show !₂[0, 0, 1] - (1 * bandPoint (z, t) 2) • bandPoint (z, t) = _
    ext j
    fin_cases j <;> simp [bandPoint] <;> field_simp
    rw [h2]
    ring

theorem mem_interior_iff (q : ClosedBall 3) : q ∈ (𝓡∂ 3).interior (ClosedBall 3) ↔ ‖q.val‖ < 1 := by
  rw [ClosedBall.interior_eq]; rfl

/-- The height is `-1` on the lower cap, `1` on the upper one and zero on the suture. -/
theorem ballHeight_boundary :
    (∀ q ∈ ballSutured.rMinus, ballHeight q = -1) ∧ (∀ q ∈ ballSutured.rPlus, ballHeight q = 1) ∧
      ∀ i z, ballHeight (ballSutured.suture i z) = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · rintro q ⟨hn, hz⟩
    have hA : lowerDefect q.val = 0 := by
      have : expNegInvGlue ((Real.sqrt 2)⁻¹ + q.val 2) = 0 :=
        expNegInvGlue.zero_of_nonpos (by
          linarith [show (Real.sqrt 2)⁻¹ ≤ -q.val 2 by simpa using hz])
      simp [lowerDefect, hn, this]
    have := defects_pos q
    rw [hA, zero_add] at this
    rw [ballHeight, hA, zero_sub, zero_add, neg_div, div_self this.ne']
  · rintro q ⟨hn, hz⟩
    have hB : upperDefect q.val = 0 := by
      have : expNegInvGlue ((Real.sqrt 2)⁻¹ - q.val 2) = 0 :=
        expNegInvGlue.zero_of_nonpos (by
          linarith [show (Real.sqrt 2)⁻¹ ≤ q.val 2 by simpa using hz])
      simp [upperDefect, hn, this]
    have := defects_pos q
    rw [hB, add_zero] at this
    rw [ballHeight, hB, sub_zero, add_zero, div_self this.ne']
  · intro i z
    rw [ballHeight_eq_zero_iff]
    simp [SuturedManifold.suture, ballSutured, band, bandPoint]

/-- The height increases along the field away from the edges of the annulus. -/
theorem ballHeight_increases {q : ClosedBall 3}
    (h : ¬ ∃ i z, q = ballSutured.collar i (z, -1) ∨ q = ballSutured.collar i (z, 1)) :
    0 < (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) ballHeight q (ballFlow q)) := by
  have hc : (0 : ℝ) < (Real.sqrt 2)⁻¹ := by positivity
  refine mfderiv_ballHeight_ballFlow_pos q fun hn h2 => ?_
  have hA : q ∈ ballSutured.annuli := by
    rw [annuli_ballSutured]
    refine ⟨hn, abs_le_of_sq_le_sq ?_ hc.le⟩
    linarith [two_mul_inv_sqrt_two_sq]
  obtain ⟨i, ⟨z, t⟩, -, rfl⟩ := mem_iUnion.1 hA
  change (band (z, t)).val 2 ^ 2 = 1 / 2 at h2
  rw [sq_band_two, div_eq_iff (by positivity)] at h2
  rcases sq_eq_one_iff.1 (show t ^ 2 = 1 by linarith) with rfl | rfl
  exacts [h ⟨i, z, Or.inr rfl⟩, h ⟨i, z, Or.inl rfl⟩]

theorem positive_equatorDisc (z : ℂ) :
    IsPositiveFrame (ClosedBall.orientation 3) (equatorDisc z)
      ![ballFlow (equatorDisc z), mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) equatorDisc z (1 : ℂ),
        mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) equatorDisc z Complex.I] := by
  have hd : ∀ v : ℂ, mvfderiv (𝓡∂ 3) (ClosedBall.val : ClosedBall 3 → EuclideanSpace ℝ (Fin 3))
      (equatorDisc z) (mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) equatorDisc z v) = fderiv ℝ equatorPoint z v := by
    intro v
    have h1 := mvfderiv_comp_mfderiv (x := z)
      ((ClosedBall.contMDiff_val (n := 3) (equatorDisc z)).mdifferentiableAt (by simp))
      ((contMDiff_equatorDisc z).mdifferentiableAt (by simp))
    have h2 := congrArg (fun L => L v) h1
    refine h2.symm.trans ?_
    show mvfderiv 𝓘(ℝ, ℂ) equatorPoint z v = _
    simp only [mvfderiv]
    rw [mfderiv_eq_fderiv]
    rfl
  refine exists_basis_orientation_eq _ ?_
  convert det_equatorFrame_pos z using 2
  funext i
  fin_cases i
  exacts [mvfderiv_val_ballFlow _, hd 1, hd Complex.I]

theorem injective_mfderiv_equatorDisc (z : ℂ) :
    Function.Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) equatorDisc z) :=
  injective_of_isPositiveFrame (positive_equatorDisc z)

/-- The differential of the disc with another parametrisation. -/
theorem mfderiv_equatorDisc_comp {φ : ℂ → ℂ} {A : ℂ →L[ℝ] ℂ} {z : ℂ} (h : HasFDerivAt φ A z) :
    mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) (equatorDisc ∘ φ) z =
      (mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) equatorDisc (φ z)).comp A :=
  (((contMDiff_equatorDisc (φ z)).mdifferentiableAt (by simp)).hasMFDerivAt.comp z
    h.hasMFDerivAt).mfderiv

/-- The field is the positive normal of the disc in the parametrisations that keep the
orientation. -/
theorem isPositiveFrame_equatorDisc_comp_iff {φ : ℂ → ℂ} {A : ℂ →L[ℝ] ℂ} {z : ℂ}
    (h : HasFDerivAt φ A z) :
    IsPositiveFrame (ClosedBall.orientation 3) ((equatorDisc ∘ φ) z)
        ![ballFlow ((equatorDisc ∘ φ) z), mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) (equatorDisc ∘ φ) z (1 : ℂ),
          mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) (equatorDisc ∘ φ) z Complex.I] ↔
      0 < (A 1).re * (A Complex.I).im - (A 1).im * (A Complex.I).re := by
  let L : ℂ →L[ℝ] TangentSpace (𝓡∂ 3) (equatorDisc (φ z)) :=
    mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) equatorDisc (φ z)
  have hL : ∀ v : ℂ, L v = v.re • L 1 + v.im • L Complex.I := fun v => by
    rw [← L.map_smul, ← L.map_smul, ← L.map_add]
    simp [Complex.re_add_im]
  rw [mfderiv_equatorDisc_comp h]
  show IsPositiveFrame _ _ ![_, L (A 1), L (A Complex.I)] ↔ _
  rw [hL (A 1), hL (A Complex.I)]
  exact isPositiveFrame_combine_iff (positive_equatorDisc (φ z))

theorem closure_equatorDisc_meets_boundary :
    (closure (range equatorDisc) ∩ (𝓡∂ 3).boundary (ClosedBall 3)).Nonempty := by
  refine ⟨band (1, 0), mem_closure_of_tendsto (b := Filter.atTop)
    (f := fun s : ℝ => equatorDisc (s : ℂ)) ?_
    (Filter.Eventually.of_forall fun s => mem_range_self _), ?_⟩
  · refine (ClosedBall.isEmbedding_val.tendsto_nhds_iff).2 ?_
    have h : Filter.Tendsto (fun s : ℝ => (Real.sqrt (1 + s ^ 2))⁻¹ * s) Filter.atTop (𝓝 1) := by
      have h1 : Filter.Tendsto (fun s : ℝ => (Real.sqrt ((s⁻¹) ^ 2 + 1))⁻¹) Filter.atTop (𝓝 1) := by
        have := (((tendsto_inv_atTop_zero.pow 2).add_const (1 : ℝ)).sqrt).inv₀ (by simp)
        simpa using this
      refine h1.congr' ?_
      filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with s hs
      rw [show (s⁻¹) ^ 2 + 1 = (1 + s ^ 2) / s ^ 2 by field_simp,
        Real.sqrt_div' _ (by positivity), Real.sqrt_sq hs.le, inv_div, div_eq_inv_mul]
    have h2 : (band (1, 0)).val = (1 : ℝ) • !₂[1, 0, 0] := by
      show bandPoint _ = _
      ext i; fin_cases i <;> simp [bandPoint]
    rw [h2]
    refine (h.smul_const _).congr fun s => ?_
    show _ = equatorPoint _
    ext i; fin_cases i <;> simp [equatorPoint]
  · rw [ClosedBall.boundary_eq]; exact norm_bandPoint _

end

end Sutured.Test
