/-
First properties of the height function of the Siegel domain.
-/
import Canon.Published.Hyperbolic.SiegelHeight
import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# Properties of the height function of the Siegel domain

The Cayley transform maps the unit ball onto the set where the height is positive. The boundary of
this set is the zero set of the height. Heisenberg translations preserve the height and dilations
multiply it by a constant.
-/

namespace Published.Hyperbolic

open Complex InnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- The Cayley transform from the unit ball to the Siegel domain. -/
noncomputable def cayley (p : V × ℂ) : V × ℂ :=
  ((√2 / (1 - p.2) : ℂ) • p.1, I * (1 + p.2) / (1 - p.2))

/-- The height of a point after the Cayley transform. -/
theorem siegelHeight_cayley {p : V × ℂ} (h : p.2 ≠ 1) :
    siegelHeight (cayley p) = (1 - ‖p.1‖ ^ 2 - ‖p.2‖ ^ 2) / ‖1 - p.2‖ ^ 2 := by
  have h₀ : normSq (1 - p.2) ≠ 0 := normSq_eq_zero.not.2 (sub_ne_zero.2 h.symm)
  have h₁ : ‖(√2 / (1 - p.2) : ℂ) • p.1‖ ^ 2 = 2 * ‖p.1‖ ^ 2 / normSq (1 - p.2) := by
    rw [norm_smul, mul_pow, norm_div, div_pow, Complex.sq_norm (1 - p.2), norm_real,
      Real.norm_eq_abs, sq_abs, Real.sq_sqrt zero_le_two]
    ring
  have h₂ : (I * (1 + p.2) / (1 - p.2)).im = (1 - ‖p.2‖ ^ 2) / normSq (1 - p.2) := by
    rw [div_im, Complex.sq_norm, normSq_apply p.2]
    simp
    ring
  rw [siegelHeight, cayley, h₁, h₂, Complex.sq_norm (1 - p.2)]
  ring

/-- The Cayley transform is a bijection from the unit ball onto the set where the height is
positive. -/
theorem bijOn_cayley : Set.BijOn (cayley (V := V)) {p | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 < 1}
    {p | 0 < siegelHeight p} := by
  have ne_one {p : V × ℂ} (h : ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 < 1) : p.2 ≠ 1 := by
    rintro e
    rw [e, norm_one] at h
    nlinarith [sq_nonneg ‖p.1‖]
  refine ⟨fun p hp => ?_, fun p hp q hq h => ?_, fun p hp => ?_⟩
  · have h₀ : 0 < ‖1 - p.2‖ := norm_pos_iff.2 (sub_ne_zero.2 (ne_one hp).symm)
    have h₁ : ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 < 1 := hp
    exact (div_pos (by linarith) (pow_pos h₀ 2)).trans_eq (siegelHeight_cayley (ne_one hp)).symm
  · have hp₀ : 1 - p.2 ≠ 0 := sub_ne_zero.2 (ne_one hp).symm
    have hq₀ : 1 - q.2 ≠ 0 := sub_ne_zero.2 (ne_one hq).symm
    have h₂ : I * (1 + p.2) / (1 - p.2) = I * (1 + q.2) / (1 - q.2) := congrArg Prod.snd h
    rw [div_eq_div_iff hp₀ hq₀, mul_assoc, mul_assoc] at h₂
    have e : p.2 = q.2 := by linear_combination mul_left_cancel₀ I_ne_zero h₂ / 2
    have h₁ : (√2 / (1 - p.2) : ℂ) • p.1 = (√2 / (1 - q.2) : ℂ) • q.1 := congrArg Prod.fst h
    rw [e] at h₁
    exact Prod.ext (smul_right_injective V (div_ne_zero (by simp) hq₀) h₁) e
  · have h₀ : 0 < siegelHeight p := hp
    have h₁ : p.2 + I ≠ 0 := fun h => by
      have := congrArg im h
      simp only [add_im, I_im, zero_im] at this
      have : 0 < p.2.im - ‖p.1‖ ^ 2 / 2 := h₀
      nlinarith [sq_nonneg ‖p.1‖]
    have h₂ : 1 - (p.2 - I) / (p.2 + I) = 2 * I / (p.2 + I) := by
      field_simp
      ring
    have h₃ : 1 - (p.2 - I) / (p.2 + I) ≠ 0 := h₂ ▸ div_ne_zero (by simp) h₁
    let q : V × ℂ := (((1 - (p.2 - I) / (p.2 + I)) / √2 : ℂ) • p.1, (p.2 - I) / (p.2 + I))
    have e : cayley q = p := by
      refine Prod.ext ?_ ?_
      · change (√2 / (1 - (p.2 - I) / (p.2 + I)) : ℂ) •
          (((1 - (p.2 - I) / (p.2 + I)) / √2 : ℂ) • p.1) = p.1
        rw [smul_smul, div_mul_div_cancel₀ h₃, div_self (by simp), one_smul]
      · change I * (1 + (p.2 - I) / (p.2 + I)) / (1 - (p.2 - I) / (p.2 + I)) = p.2
        rw [h₂]
        field_simp
        ring
    refine ⟨q, ?_, e⟩
    rw [← e, siegelHeight_cayley (sub_ne_zero.1 h₃).symm] at h₀
    have := (div_pos_iff_of_pos_right (pow_pos (norm_pos_iff.2 h₃) 2)).1 h₀
    change ‖q.1‖ ^ 2 + ‖q.2‖ ^ 2 < 1
    linarith

omit [InnerProductSpace ℂ V] in
/-- The height is zero exactly on the boundary of the Siegel domain. -/
theorem frontier_siegelHeight_pos :
    frontier {p : V × ℂ | 0 < siegelHeight p} = {p | siegelHeight p = 0} := by
  have hc : Continuous (siegelHeight (V := V)) := by
    unfold siegelHeight
    fun_prop
  refine subset_antisymm (fun p hp => (frontier_lt_subset_eq continuous_const hc hp).symm)
    fun p hp => ?_
  rw [(isOpen_lt continuous_const hc).frontier_eq]
  refine ⟨?_, fun h => h.ne' hp⟩
  have ht : Filter.Tendsto (fun t : ℝ => (p.1, p.2 + t * I)) (nhdsWithin 0 (Set.Ioi 0))
      (nhds p) := by
    have : Continuous fun t : ℝ => (p.1, p.2 + t * I) := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  refine mem_closure_of_tendsto ht (eventually_nhdsWithin_of_forall fun t ht => ?_)
  have hp' : p.2.im - ‖p.1‖ ^ 2 / 2 = 0 := hp
  have ht' : 0 < t := ht
  change 0 < (p.2 + t * I).im - ‖p.1‖ ^ 2 / 2
  simp only [add_im, mul_im, ofReal_re, I_im, ofReal_im, I_re]
  linarith

/-- The height is invariant under the Heisenberg translations. -/
theorem siegelHeight_heisenberg (a : V) (t : ℝ) (z : V) (w : ℂ) :
    siegelHeight (z + a, w + t + I * (⟪a, z⟫_ℂ + ‖a‖ ^ 2 / 2)) = siegelHeight (z, w) := by
  have h : ‖z + a‖ ^ 2 = ‖z‖ ^ 2 + 2 * (⟪a, z⟫_ℂ).re + ‖a‖ ^ 2 := by
    rw [norm_add_sq (𝕜 := ℂ), inner_re_symm]
    rfl
  have h' : (w + t + I * (⟪a, z⟫_ℂ + ‖a‖ ^ 2 / 2)).im = w.im + (⟪a, z⟫_ℂ).re + ‖a‖ ^ 2 / 2 := by
    simp [← ofReal_pow]
    ring
  rw [siegelHeight, siegelHeight, h, h']
  ring

/-- A dilation by `r` multiplies the height by `r ^ 2`. -/
theorem siegelHeight_dilation (r : ℝ) (z : V) (w : ℂ) :
    siegelHeight ((r : ℂ) • z, (r : ℂ) ^ 2 * w) = r ^ 2 * siegelHeight (z, w) := by
  simp only [siegelHeight, norm_smul, norm_real, Real.norm_eq_abs, mul_pow, sq_abs, ← ofReal_pow,
    im_ofReal_mul]
  ring

/-- A point of the complex hyperbolic plane of height `1`. -/
theorem siegelHeight_two_three : siegelHeight ((2 : ℂ), 3 * I) = 1 := by
  norm_num [siegelHeight]

/-- A point of the boundary of the complex hyperbolic plane. -/
theorem siegelHeight_two_two : siegelHeight ((2 : ℂ), 2 * I) = 0 := by
  norm_num [siegelHeight]

end Published.Hyperbolic
