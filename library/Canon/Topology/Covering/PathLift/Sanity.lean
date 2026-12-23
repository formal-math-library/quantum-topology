/-
Tests for lifts of paths: lifts through the identity, constant paths, existence and uniqueness
of lifts through a covering map, the covering of the circle by the line with the loops that wind
`n` times, and a map that is no covering map, through which lifts are not unique.
-/
import Canon.Topology.Covering.PathLift
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Covering.AddCircle

namespace IsPathLiftSanity

open Real

/-! ### First properties -/

theorem isPathLift_iff_comp_eq {E X : Type*} [TopologicalSpace E] [TopologicalSpace X]
    (p : E → X) (ω : C(unitInterval, X)) (ω' : C(unitInterval, E)) :
    IsPathLift p ω ω' ↔ p ∘ ω' = ω :=
  ⟨fun h => funext h, fun h s => congrFun h s⟩

/-- Through the identity map, the only lift of a path is the path itself. -/
theorem isPathLift_id_iff (ω ω' : C(unitInterval, ℝ)) : IsPathLift id ω ω' ↔ ω' = ω :=
  ⟨fun h => ContinuousMap.ext h, fun h s => by rw [h]; rfl⟩

/-- A constant path at `p e` lifts to the constant path at `e`. -/
theorem isPathLift_const {E X : Type*} [TopologicalSpace E] [TopologicalSpace X] (p : E → X)
    (e : E) :
    IsPathLift p (ContinuousMap.const unitInterval (p e)) (ContinuousMap.const unitInterval e) :=
  fun _ => rfl

/-- A lift of `ω` through `p` is also a lift of `q ∘ ω` through `q ∘ p`. -/
theorem IsPathLift.comp {E X Y : Type*} [TopologicalSpace E] [TopologicalSpace X]
    [TopologicalSpace Y] {p : E → X} {ω : C(unitInterval, X)} {ω' : C(unitInterval, E)}
    (h : IsPathLift p ω ω') (q : C(X, Y)) : IsPathLift (q ∘ p) (q.comp ω) ω' :=
  fun s => congrArg q (h s)

/-! ### Covering maps: lifts exist and are determined by their starting point -/

/-- Through a covering map, a path has exactly one lift starting at a given point over its
starting point. -/
theorem existsUnique_isPathLift {E X : Type*} [TopologicalSpace E] [TopologicalSpace X]
    {p : E → X} (cov : IsCoveringMap p) (ω : C(unitInterval, X)) (e : E) (h : ω 0 = p e) :
    ∃! ω' : C(unitInterval, E), IsPathLift p ω ω' ∧ ω' 0 = e :=
  ⟨cov.liftPath ω e h,
    ⟨fun s => congrFun (cov.liftPath_lifts ω e h) s, cov.liftPath_zero ω e h⟩,
    fun _ hω' => (cov.eq_liftPath_iff' h).2 ⟨funext hω'.1, hω'.2⟩⟩

/-- Mathlib's lift of a path through a covering map is a lift. -/
theorem isPathLift_liftPath {E X : Type*} [TopologicalSpace E] [TopologicalSpace X]
    {p : E → X} (cov : IsCoveringMap p) (ω : C(unitInterval, X)) (e : E) (h : ω 0 = p e) :
    IsPathLift p ω (cov.liftPath ω e h) :=
  fun s => congrFun (cov.liftPath_lifts ω e h) s

/-- Two lifts of one path through a covering map that start at the same point are equal. -/
theorem IsPathLift.eq_of_zero_eq {E X : Type*} [TopologicalSpace E] [TopologicalSpace X]
    {p : E → X} (cov : IsCoveringMap p) {ω : C(unitInterval, X)} {ω₁ ω₂ : C(unitInterval, E)}
    (h₁ : IsPathLift p ω ω₁) (h₂ : IsPathLift p ω ω₂) (h : ω₁ 0 = ω₂ 0) : ω₁ = ω₂ :=
  (existsUnique_isPathLift cov ω (ω₂ 0) (h₂ 0).symm).unique ⟨h₁, h⟩ ⟨h₂, rfl⟩

/-- Through a covering map, every lift of a constant path is constant. -/
theorem eq_const_of_isPathLift_const {E X : Type*} [TopologicalSpace E] [TopologicalSpace X]
    {p : E → X} (cov : IsCoveringMap p) (x : X) (ω' : C(unitInterval, E))
    (h : IsPathLift p (ContinuousMap.const unitInterval x) ω') :
    ω' = ContinuousMap.const unitInterval (ω' 0) := by
  have hx : p (ω' 0) = x := h 0
  refine IsPathLift.eq_of_zero_eq cov h ?_ rfl
  rw [← hx]
  exact isPathLift_const p (ω' 0)

/-! ### The line over the circle -/

/-- The covering of the circle by the line, `t ↦ (cos 2πt, sin 2πt)`. -/
noncomputable def circleCover (t : ℝ) : Circle :=
  Circle.exp (2 * π * t)

theorem coe_circleCover (t : ℝ) :
    (circleCover t : ℂ) = Real.cos (2 * π * t) + Real.sin (2 * π * t) * Complex.I := by
  rw [circleCover, Circle.coe_exp, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]

theorem isCoveringMap_circleCover : IsCoveringMap circleCover :=
  Circle.isCoveringMap_exp.comp_homeomorph
    (Homeomorph.mulLeft₀ (2 * π) (mul_pos two_pos pi_pos).ne')

theorem surjective_circleCover : Function.Surjective circleCover := fun z => by
  obtain ⟨t, ht⟩ := Circle.exp_surjective z
  refine ⟨t / (2 * π), ?_⟩
  rw [circleCover, mul_div_cancel₀ t (mul_pos two_pos pi_pos).ne', ht]

theorem circleCover_eq_one_iff (t : ℝ) : circleCover t = 1 ↔ ∃ n : ℤ, t = n := by
  rw [circleCover, Circle.exp_eq_one]
  have hpi : (2 * π) ≠ 0 := (mul_pos two_pos pi_pos).ne'
  constructor
  · rintro ⟨n, hn⟩
    exact ⟨n, mul_left_cancel₀ hpi (by rw [hn]; ring)⟩
  · rintro ⟨n, rfl⟩
    exact ⟨n, by ring⟩

/-- The loop `ωₙ(s) = (cos 2πns, sin 2πns)` in the circle. -/
noncomputable def loop (n : ℤ) : C(unitInterval, Circle) where
  toFun s := Circle.exp (2 * π * (n * s))
  continuous_toFun := by fun_prop

/-- The path `s ↦ ns` in the line. -/
def ray (n : ℤ) : C(unitInterval, ℝ) where
  toFun s := n * s
  continuous_toFun := by fun_prop

theorem loop_zero (n : ℤ) : loop n 0 = 1 := by
  show Circle.exp (2 * π * (n * ((0 : unitInterval) : ℝ))) = 1
  rw [Set.Icc.coe_zero, mul_zero, mul_zero, Circle.exp_zero]

theorem loop_one (n : ℤ) : loop n 1 = 1 := by
  show Circle.exp (2 * π * (n * ((1 : unitInterval) : ℝ))) = 1
  rw [Set.Icc.coe_one, mul_one, Circle.exp_two_pi_mul_int]

/-- The path `s ↦ ns` is a lift of the loop `ωₙ` through the covering of the circle by the
line. -/
theorem isPathLift_ray (n : ℤ) : IsPathLift circleCover (loop n) (ray n) :=
  fun _ => rfl

/-- The path `s ↦ ns` is a lift of `ωₘ` only for `m = n`. -/
theorem isPathLift_loop_ray_iff (m n : ℤ) : IsPathLift circleCover (loop m) (ray n) ↔ n = m := by
  refine ⟨fun h => ?_, fun h => h ▸ isPathLift_ray n⟩
  have h0 : ray n 0 = ray m 0 := by
    show (n : ℝ) * ((0 : unitInterval) : ℝ) = m * ((0 : unitInterval) : ℝ)
    rw [Set.Icc.coe_zero, mul_zero, mul_zero]
  have h1 := IsPathLift.eq_of_zero_eq isCoveringMap_circleCover h (isPathLift_ray m) h0
  have h2 : (n : ℝ) * ((1 : unitInterval) : ℝ) = m * ((1 : unitInterval) : ℝ) :=
    congrArg (fun f : C(unitInterval, ℝ) => f 1) h1
  rw [Set.Icc.coe_one, mul_one, mul_one] at h2
  exact_mod_cast h2

theorem not_isPathLift_loop_one_ray_zero : ¬ IsPathLift circleCover (loop 1) (ray 0) :=
  fun h => absurd ((isPathLift_loop_ray_iff 1 0).1 h) (by decide)

/-- A loop in the circle at the point `(1, 0)` has exactly one lift to the line starting
at `0`. -/
theorem existsUnique_isPathLift_loop (f : C(unitInterval, Circle)) (h0 : f 0 = 1) :
    ∃! f' : C(unitInterval, ℝ), IsPathLift circleCover f f' ∧ f' 0 = 0 :=
  existsUnique_isPathLift isCoveringMap_circleCover f 0
    (by rw [h0, circleCover, mul_zero, Circle.exp_zero])

/-- A lift of a loop at `(1, 0)` ends at an integer. -/
theorem exists_int_of_isPathLift_loop (f : C(unitInterval, Circle)) (h1 : f 1 = 1)
    (f' : C(unitInterval, ℝ)) (h : IsPathLift circleCover f f') : ∃ n : ℤ, f' 1 = n :=
  (circleCover_eq_one_iff (f' 1)).1 ((h 1).trans h1)

/-- The lift of `ωₙ` starting at `0` ends at `n`. -/
theorem isPathLift_loop_apply_one (n : ℤ) (f' : C(unitInterval, ℝ))
    (h : IsPathLift circleCover (loop n) f') (h0 : f' 0 = 0) : f' 1 = n := by
  have h00 : f' 0 = ray n 0 := by
    rw [h0]
    show (0 : ℝ) = n * ((0 : unitInterval) : ℝ)
    rw [Set.Icc.coe_zero, mul_zero]
  rw [IsPathLift.eq_of_zero_eq isCoveringMap_circleCover h (isPathLift_ray n) h00]
  show (n : ℝ) * ((1 : unitInterval) : ℝ) = n
  rw [Set.Icc.coe_one, mul_one]

/-! ### A map that is no covering map -/

/-- Through the squaring map of the line, which is no covering map, the path
`s ↦ (s - 1/2)²` has two different lifts starting at `-1/2`. -/
theorem exists_two_lifts_sq :
    ∃ (ω ω₁ ω₂ : C(unitInterval, ℝ)), IsPathLift (fun x : ℝ => x ^ 2) ω ω₁ ∧
      IsPathLift (fun x : ℝ => x ^ 2) ω ω₂ ∧ ω₁ 0 = ω₂ 0 ∧ ω₁ ≠ ω₂ := by
  refine ⟨⟨fun s => ((s : ℝ) - 1 / 2) ^ 2, by fun_prop⟩, ⟨fun s => (s : ℝ) - 1 / 2, by fun_prop⟩,
    ⟨fun s => -|(s : ℝ) - 1 / 2|, by fun_prop⟩, fun _ => rfl, fun s => ?_, ?_, fun h => ?_⟩
  · show (-|(s : ℝ) - 1 / 2|) ^ 2 = ((s : ℝ) - 1 / 2) ^ 2
    rw [neg_sq, sq_abs]
  · show ((0 : unitInterval) : ℝ) - 1 / 2 = -|((0 : unitInterval) : ℝ) - 1 / 2|
    rw [Set.Icc.coe_zero, zero_sub, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  · have h1 : ((1 : unitInterval) : ℝ) - 1 / 2 = -|((1 : unitInterval) : ℝ) - 1 / 2| :=
      congrArg (fun f : C(unitInterval, ℝ) => f 1) h
    rw [Set.Icc.coe_one, abs_of_pos (by norm_num : (0 : ℝ) < 1 - 1 / 2)] at h1
    norm_num at h1

end IsPathLiftSanity
