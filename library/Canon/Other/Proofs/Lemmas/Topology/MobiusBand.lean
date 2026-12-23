import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Topology.IsLocalHomeomorph

/-!
# The open Möbius band

The Möbius band as the image of the plane in `ℂ × ℂ` under
`(t, s) ↦ (exp 2πit, s exp πit)`, with its covering by the plane.
-/

noncomputable section

open Complex
open scoped Real Topology

namespace Canon.MobiusBand

/-- The plane wrapped around the Möbius band in `ℂ × ℂ`. -/
def wrapAmbient (v : EuclideanSpace ℝ (Fin 2)) : ℂ × ℂ :=
  (exp ((2 * π * v 0 : ℝ) * I), (v 1 : ℂ) * exp ((π * v 0 : ℝ) * I))

/-- The open Möbius band. -/
abbrev Space : Type := Set.range wrapAmbient

/-- The plane wrapped onto the Möbius band. -/
def wrap : EuclideanSpace ℝ (Fin 2) → Space :=
  Set.rangeFactorization wrapAmbient

theorem continuous_wrap : Continuous wrap := by
  refine Continuous.subtype_mk ?_ _
  exact Continuous.prodMk (by fun_prop) (by fun_prop)

theorem wrap_deck (v : EuclideanSpace ℝ (Fin 2)) : wrap !₂[v 0 + 1, -v 1] = wrap v := by
  refine Subtype.ext (Prod.ext ?_ ?_)
  · change exp _ = exp _
    refine exp_eq_exp_iff_exists_int.2 ⟨1, ?_⟩
    simp
    ring
  · change _ * exp _ = _ * exp _
    simp
    rw [show ((π : ℂ) * (v 0 + 1)) * I = (π : ℂ) * v 0 * I + π * I by ring, exp_add, exp_pi_mul_I]
    ring

/-- The angle of a point of the band, measured from `t₀` in full turns. -/
def angleFrom (t₀ : ℝ) (p : Space) : ℝ :=
  t₀ + arg (p.val.1 * exp ((-(2 * π * t₀) : ℝ) * I)) / (2 * π)

/-- The chart of the band around the fibre over `exp 2πit₀`, as a map from the plane. -/
def chart (t₀ : ℝ) : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 2)) Space where
  toFun := wrap
  invFun p := !₂[angleFrom t₀ p, (p.val.2 * exp ((-(π * angleFrom t₀ p) : ℝ) * I)).re]
  source := {v | v 0 - t₀ ∈ Set.Ioo (-(1 / 2) : ℝ) (1 / 2)}
  target := {p | p.val.1 * exp ((-(2 * π * t₀) : ℝ) * I) ∈ slitPlane}
  map_source' v hv := by
    change exp _ * exp _ ∈ slitPlane
    rw [← exp_add, ← add_mul, ← ofReal_add, mem_slitPlane_iff_arg, arg_exp_mul_I]
    have hπ := Real.pi_pos
    have : toIocMod Real.two_pi_pos (-π) (2 * π * v 0 + -(2 * π * t₀)) =
        2 * π * v 0 + -(2 * π * t₀) :=
      (toIocMod_eq_self _).2 ⟨by nlinarith [hv.1], by nlinarith [hv.2]⟩
    rw [this]
    exact ⟨by nlinarith [hv.2], exp_ne_zero _⟩
  map_target' p hp := by
    have hπ := Real.pi_pos
    have h1 := arg_mem_Ioc (p.val.1 * exp ((-(2 * π * t₀) : ℝ) * I))
    have h2 : arg (p.val.1 * exp ((-(2 * π * t₀) : ℝ) * I)) < π :=
      lt_of_le_of_ne h1.2 (mem_slitPlane_iff_arg.1 hp).1
    simp only [Set.mem_ofPred_eq, angleFrom, Matrix.cons_val_zero, add_sub_cancel_left]
    exact ⟨by rw [lt_div_iff₀ (by positivity)]; linarith [h1.1],
      by rw [div_lt_iff₀ (by positivity)]; linarith⟩
  left_inv' v hv := by
    have hπ := Real.pi_pos
    have ha : angleFrom t₀ (wrap v) = v 0 := by
      change t₀ + arg (exp _ * exp _) / _ = _
      rw [← exp_add, ← add_mul, ← ofReal_add, arg_exp_mul_I,
        (toIocMod_eq_self _).2 ⟨by nlinarith [hv.1], by nlinarith [hv.2]⟩]
      field_simp
      ring
    refine PiLp.ext fun i ↦ ?_
    fin_cases i
    · simpa using ha
    · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one, ha]
      change ((v 1 : ℂ) * exp _ * exp _).re = v 1
      rw [mul_assoc, ← exp_add, ← add_mul, ← ofReal_add]
      simp
  right_inv' p hp := by
    obtain ⟨_, v, rfl⟩ := p
    have hπ := Real.pi_pos
    obtain ⟨k, hk⟩ : ∃ k : ℤ, angleFrom t₀ (wrap v) = v 0 + k := by
      refine ⟨-toIocDiv Real.two_pi_pos (-π) (2 * π * v 0 + -(2 * π * t₀)), ?_⟩
      change t₀ + arg (exp _ * exp _) / _ = _
      rw [← exp_add, ← add_mul, ← ofReal_add, arg_exp_mul_I, ← self_sub_toIocDiv_zsmul,
        zsmul_eq_mul]
      field_simp
      push_cast
      ring
    have hre : ((v 1 : ℂ) * exp ((π * v 0 : ℝ) * I) * exp ((-(π * (v 0 + k)) : ℝ) * I)) =
        ((v 1 * (-1) ^ k : ℝ) : ℂ) := by
      rw [mul_assoc, ← exp_add, show ((π * v 0 : ℝ) : ℂ) * I + ((-(π * (v 0 + k)) : ℝ) : ℂ) * I =
        ((-k : ℤ) : ℂ) * (π * I) by push_cast; ring, exp_int_mul, exp_pi_mul_I, zpow_neg,
        ← inv_zpow]
      norm_num
    change wrap !₂[angleFrom t₀ (wrap v), ((v 1 : ℂ) * exp ((π * v 0 : ℝ) * I) *
      exp ((-(π * angleFrom t₀ (wrap v)) : ℝ) * I)).re] = wrap v
    rw [hk, hre, ofReal_re]
    refine Subtype.ext (Prod.ext ?_ ?_)
    · change exp _ = exp _
      refine exp_eq_exp_iff_exists_int.2 ⟨k, ?_⟩
      simp
      ring
    · change ((_ : ℝ) : ℂ) * exp _ = _ * exp _
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      rw [show ((π * (v 0 + k) : ℝ) : ℂ) * I = (π * v 0 : ℝ) * I + (k : ℂ) * (π * I) by
        push_cast; ring, exp_add, exp_int_mul, exp_pi_mul_I]
      have h1 : ((-1 : ℂ) ^ k) * ((-1 : ℂ) ^ k) = 1 := by rw [← mul_zpow]; norm_num
      push_cast
      linear_combination ((v 1 : ℂ) * exp ((π : ℂ) * (v 0 : ℂ) * I)) * h1
  open_source := isOpen_Ioo.preimage (by fun_prop)
  open_target := isOpen_slitPlane.preimage (by fun_prop)
  continuousOn_toFun := continuous_wrap.continuousOn
  continuousOn_invFun := by
    have ha : ContinuousOn (angleFrom t₀)
        {p : Space | p.val.1 * exp ((-(2 * π * t₀) : ℝ) * I) ∈ slitPlane} := fun p hp ↦
      (continuousAt_const.add ((ContinuousAt.comp (g := arg)
        (f := fun p : Space ↦ p.val.1 * exp ((-(2 * π * t₀) : ℝ) * I)) (continuousAt_arg hp)
        (by fun_prop)).div_const _)).continuousWithinAt
    refine (PiLp.continuous_toLp 2 _).comp_continuousOn (continuousOn_pi.2 fun i ↦ ?_)
    fin_cases i
    · simpa using ha
    · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      exact continuous_re.comp_continuousOn <| ContinuousOn.mul (by fun_prop)
        (continuous_exp.comp_continuousOn <| ContinuousOn.mul
          (continuous_ofReal.comp_continuousOn ((continuousOn_const.mul ha).neg)) continuousOn_const)

theorem isLocalHomeomorph_wrap : IsLocalHomeomorph wrap :=
  fun v ↦ ⟨chart (v 0), by simp [chart], rfl⟩

theorem surjective_wrap : Function.Surjective wrap :=
  Set.rangeFactorization_surjective

end Canon.MobiusBand
