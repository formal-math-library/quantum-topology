/-
Tests for the ambient isotopy of a flow.
-/
import Canon.Lemmas.Links2.AmbientIsotopy.Examples
import Canon.Lemmas.Links2.AmbientIsotopy.Stages
import Canon.Published2.AmbientIsotopy.Flow
import Canon.Published2.AmbientIsotopy.Operations
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Tests for `Published2.AmbientIsotopy.ofFlow`

* The exponential flow `x ↦ exp t * x` of the line gives an ambient isotopy, computed at some times.
* An ambient isotopy comes from a flow exactly when its stages are a one-parameter group; the
  isotopy `x ↦ x + t ^ 2` of the line does not.
* The points move along the trajectories of the vector field that generates the flow.
* The rotations of `ℝ³` about an axis are the ambient isotopy of a flow.
-/

namespace Published2.AmbientIsotopyFlowSanity

open AmbientIsotopyExamples
open scoped Manifold ContDiff

/-- The exponential flow of the line: the point `x` is at `exp t * x` at the time `t`. -/
noncomputable def expFlow : Flow ℝ ℝ where
  toFun t x := Real.exp t * x
  cont' := (Real.continuous_exp.comp continuous_fst).mul continuous_snd
  map_add' s t x := by rw [Real.exp_add, mul_assoc]
  map_zero' x := by rw [Real.exp_zero, one_mul]

/-- The exponential flow is smooth. -/
theorem contMDiff_expFlow :
    ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × ℝ => expFlow p.1 p.2 :=
  contMDiff_of_contDiff ((Real.contDiff_exp.comp contDiff_fst).mul contDiff_snd)

/-- Value: the ambient isotopy of the exponential flow moves `3` to `6` at the time `log 2`, and the
inverse moves `6` to `3`. -/
theorem ofFlow_expFlow_log_two :
    (AmbientIsotopy.ofFlow expFlow contMDiff_expFlow).stage (Real.log 2) 3 = 6 ∧
      (AmbientIsotopy.ofFlow expFlow contMDiff_expFlow).symm.stage (Real.log 2) 6 = 3 := by
  constructor
  · change Real.exp (Real.log 2) * 3 = 6
    rw [Real.exp_log two_pos]
    norm_num
  · change Real.exp (-Real.log 2) * 6 = 3
    rw [Real.exp_neg, Real.exp_log two_pos]
    norm_num

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- Property: the stages of the ambient isotopy of a flow are the maps of the flow. -/
theorem ofFlow_stage (φ : Flow ℝ M)
    (hφ : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ fun p : ℝ × M => φ p.1 p.2) (t : ℝ) (x : M) :
    (AmbientIsotopy.ofFlow φ hφ).stage t x = φ t x := rfl

/-- Property: an ambient isotopy comes from a smooth flow exactly when its stages are a
one-parameter group. -/
theorem exists_ofFlow_eq_iff (F : AmbientIsotopy I M) :
    (∃ (φ : Flow ℝ M) (hφ : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ fun p : ℝ × M => φ p.1 p.2),
      AmbientIsotopy.ofFlow φ hφ = F) ↔
      ∀ s t x, F.stage (s + t) x = F.stage s (F.stage t x) := by
  constructor
  · rintro ⟨φ, hφ, rfl⟩ s t x
    exact φ.map_add s t x
  · intro h
    exact ⟨⟨fun t x => F.stage t x, F.contMDiff_stage.continuous, h,
      fun x => by rw [F.stage_zero]; rfl⟩, F.contMDiff_stage,
        AmbientIsotopy.ext_stage fun _ _ => rfl⟩

/-- Non-example: the accelerated translations `x ↦ x + t ^ 2` of the line do not come from a
flow. -/
theorem ofFlow_ne_acceleration (φ : Flow ℝ ℝ)
    (hφ : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × ℝ => φ p.1 p.2) :
    AmbientIsotopy.ofFlow φ hφ ≠ acceleration := by
  intro h
  have h1 : (0 : ℝ) + (1 + 1) ^ 2 = 0 + 1 ^ 2 + 1 ^ 2 :=
    (exists_ofFlow_eq_iff acceleration).1 ⟨φ, hφ, h⟩ 1 1 0
  norm_num at h1

/-- Property: every point moves along a trajectory. If `v` is the velocity of the flow at the time
`0`, then the velocity of the moving point is at all times the value of `v` at its position. -/
theorem hasDerivAt_stage {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (φ : Flow ℝ F)
    (hφ : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, F)) 𝓘(ℝ, F) ∞ fun p : ℝ × F => φ p.1 p.2) (v : F → F)
    (hv : ∀ x, HasDerivAt (fun t => φ t x) (v x) 0) (t : ℝ) (x : F) :
    HasDerivAt (fun s => (AmbientIsotopy.ofFlow φ hφ).stage s x)
      (v ((AmbientIsotopy.ofFlow φ hφ).stage t x)) t := by
  have h : HasDerivAt (fun s => φ (s - t) (φ t x)) (v (φ t x)) t :=
    HasDerivAt.comp_sub_const t t (by rw [sub_self]; exact hv (φ t x))
  exact h.congr_of_eventuallyEq (.of_forall fun s =>
    (congrArg (φ · x) (sub_add_cancel s t)).symm.trans (φ.map_add (s - t) t x))

/-- The turn of `ℝ³` by the angle `t` about the third axis. -/
noncomputable def turn (t : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[Real.cos t * x 0 - Real.sin t * x 1, Real.sin t * x 0 + Real.cos t * x 1, x 2]

/-- The turned point depends smoothly on the angle and the point. -/
theorem contDiff_turn : ContDiff ℝ ∞ fun p : ℝ × EuclideanSpace ℝ (Fin 3) => turn p.1 p.2 := by
  refine contDiff_euclidean.2 fun i => ?_
  fin_cases i <;> simp [turn] <;> fun_prop

/-- The turns of `ℝ³` about the third axis form a flow. -/
noncomputable def turnFlow : Flow ℝ (EuclideanSpace ℝ (Fin 3)) where
  toFun := turn
  cont' := contDiff_turn.continuous
  map_add' s t x := by
    ext i
    fin_cases i <;> simp [turn, Real.cos_add, Real.sin_add] <;> ring
  map_zero' x := by
    ext i
    fin_cases i <;> simp [turn]

/-- Example: the turns of `ℝ³` about an axis are an ambient isotopy.  A quarter turn carries the
first basis vector to the second one, and a full turn carries every point back. -/
theorem exists_ofFlow_turn :
    ∃ hφ, ((AmbientIsotopy.ofFlow (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) turnFlow hφ).stage
        (Real.pi / 2) !₂[1, 0, 0] = !₂[0, 1, 0]) ∧
      ∀ x, (AmbientIsotopy.ofFlow turnFlow hφ).stage (2 * Real.pi) x = x := by
  refine ⟨?_, ?_, fun x => ?_⟩
  · rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact contDiff_turn.contMDiff
  · refine (ofFlow_stage ..).trans ?_
    ext i
    fin_cases i <;> simp [turnFlow, turn]
  · refine (ofFlow_stage ..).trans ?_
    ext i
    fin_cases i <;> simp [turnFlow, turn]

end Published2.AmbientIsotopyFlowSanity
