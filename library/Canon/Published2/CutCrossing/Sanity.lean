/-
Tests for the signed number of crossings of a path with a hypersurface.
-/
import Canon.Lemmas.Links2.Winding.Basic
import Canon.Published2.CollapseMap.Sanity
import Canon.Published2.CutCrossing
import Canon.Published2.Winding.Basic.Sanity

/-!
# Tests for crossings with a hypersurface

* The number of crossings is the change of the lifted dual map minus the change of its principal
  argument, in full turns.
* It is additive, changes the sign for the reversed path and depends only on the homotopy class.
* A path off the hypersurface does not cross it, and a path through the collar crosses it once.
* Example: a circle on the torus.
-/

namespace Published2.CutCrossing.Sanity

open Set Real Winding WindingTests CollapseMap

variable {F M : Type*} [TopologicalSpace F] [TopologicalSpace M] {f : C(F, M)} (B : f.Bicollar)
  (hB : Continuous (dual B)) {x y z : M}

/-- The change of the lifted dual map along the path, less the change of its principal argument, is
`2π` times the number of crossings. -/
theorem two_pi_mul_crossing (γ : Path x y) :
    crossing B hB γ * (2 * π) = angleChange (γ.map hB : C(unitInterval, Circle)) -
      (Complex.arg (dual B y) - Complex.arg (dual B x)) := by
  obtain ⟨θ, hθ⟩ := exists_angle (γ.map hB : C(unitInterval, Circle))
  have h₀ : Circle.exp (θ 0) = dual B x := (hθ 0).trans (γ.map hB).source
  have h₁ : Circle.exp (θ 1) = dual B y := (hθ 1).trans (γ.map hB).target
  have hΔ := angleChange_eq_sub θ.continuous hθ
  have h₂ : Circle.exp (Complex.arg (dual B x) + (θ 1 - θ 0)) =
      Circle.exp (Complex.arg (dual B y)) := by
    rw [Circle.exp_add, Circle.exp_sub, h₀, h₁, Circle.exp_arg, Circle.exp_arg]
    simp
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h₂
  have h₃ : crossing B hB γ = m := by
    rw [crossing, hΔ, hm, toIocDiv_eq_iff]
    have := Complex.arg_mem_Ioc (dual B y)
    simp only [zsmul_eq_mul, add_sub_cancel_right]
    exact ⟨this.1, by linarith [this.2]⟩
  rw [h₃, hΔ]
  linarith

/-- Two numbers of crossings agree if `2π` times them agree. -/
theorem eq_of_mul {m n : ℤ} (h : (m : ℝ) * (2 * π) = n * (2 * π)) : m = n := by
  exact_mod_cast mul_right_cancel₀ two_pi_pos.ne' h

/-- The constant path has no crossing. -/
theorem crossing_refl : crossing B hB (Path.refl x) = 0 := by
  refine eq_of_mul ?_
  rw [two_pi_mul_crossing, sub_self, sub_zero, Int.cast_zero, zero_mul]
  have h : ((Path.refl x).map hB : C(unitInterval, Circle)) = .const _ (dual B x) :=
    ContinuousMap.ext fun _ => rfl
  rw [h, angleChange_const]

/-- The crossings of a composite path are those of its two parts. -/
theorem crossing_trans (γ : Path x y) (δ : Path y z) :
    crossing B hB (γ.trans δ) = crossing B hB γ + crossing B hB δ := by
  refine eq_of_mul ?_
  rw [Int.cast_add, add_mul, two_pi_mul_crossing, two_pi_mul_crossing, two_pi_mul_crossing,
    Path.map_trans, angleChange_trans]
  ring

/-- The crossings depend only on the homotopy class of the path. -/
theorem crossing_eq_of_homotopic {γ δ : Path x y} (h : γ.Homotopic δ) :
    crossing B hB γ = crossing B hB δ := by
  refine eq_of_mul ?_
  have h' : (γ.map hB).Homotopic (δ.map hB) := h.map ⟨dual B, hB⟩
  have h₀ : (γ.map hB : C(unitInterval, Circle)) 0 = (δ.map hB : C(unitInterval, Circle)) 0 :=
    (γ.map hB).source.trans (δ.map hB).source.symm
  have h₁ := Circle.isCoveringMap_exp.liftPath_apply_one_eq_of_homotopicRel h'
    (Complex.arg ((γ.map hB : C(unitInterval, Circle)) 0)) (Circle.exp_arg _).symm
    (h₀.symm.trans (Circle.exp_arg _).symm)
  rw [two_pi_mul_crossing, two_pi_mul_crossing, angleChange, angleChange]
  congr 2
  · simp only [← h₀]
    exact h₁
  · rw [h₀]

/-- The reversed path has the opposite number of crossings. -/
theorem crossing_symm (γ : Path x y) : crossing B hB γ.symm = -crossing B hB γ := by
  have h := crossing_trans B hB γ γ.symm
  rw [crossing_eq_of_homotopic B hB ⟨(Path.Homotopy.reflTransSymm γ).symm⟩, crossing_refl] at h
  linarith

/-- A path that misses the hypersurface has no crossing. -/
theorem crossing_eq_zero (γ : Path x y) (h : ∀ t, γ t ∉ range f) : crossing B hB γ = 0 := by
  refine eq_of_mul ?_
  have hs (t) : (dual B (γ t) : ℂ) ∈ Complex.slitPlane := by
    refine Complex.mem_slitPlane_iff_arg.2 ⟨fun h' => h t ?_, Circle.coe_ne_zero _⟩
    rw [← CollapseMap.Sanity.dual_preimage_neg_one B, mem_preimage, mem_singleton_iff,
      ← Circle.exp_arg (dual B (γ t)), h']
    exact Circle.ext (by simp)
  have hθ : Continuous fun t => Complex.arg (dual B (γ t)) :=
    continuous_iff_continuousAt.2 fun t => (Complex.continuousAt_arg (hs t)).comp
      (f := fun t => (dual B (γ t) : ℂ))
      (continuous_subtype_val.comp (hB.comp γ.continuous)).continuousAt
  rw [two_pi_mul_crossing, angleChange_eq_sub hθ fun t => Circle.exp_arg _]
  simp

/-- A path through the collar from its negative to its positive side has one crossing. -/
theorem crossing_collar (γ : Path x y) {p : unitInterval → F} {τ : unitInterval → ℝ}
    (hτ : Continuous τ) (hτ' : ∀ t, τ t ∈ Icc (-1 : ℝ) 1) (h : ∀ t, γ t = B.toFun (p t, τ t))
    (h₀ : τ 0 < 0) (h₁ : 0 < τ 1) : crossing B hB γ = 1 := by
  have hθ (t) : Circle.exp (π * (τ t + 1)) = dual B (γ t) := by
    rw [h, CollapseMap.Sanity.dual_band B _ (hτ' t)]
  have hx : Complex.arg (dual B x) = π * (τ 0 + 1) := by
    rw [← γ.source, ← hθ, Circle.arg_exp] <;> nlinarith [pi_pos, (hτ' 0).1]
  have hy : Complex.arg (dual B y) = π * (τ 1 - 1) := by
    have : Circle.exp (π * (τ 1 + 1)) = Circle.exp (π * (τ 1 - 1)) :=
      Circle.exp_eq_exp.2 ⟨1, by push_cast; ring⟩
    rw [← γ.target, ← hθ, this, Circle.arg_exp] <;> nlinarith [pi_pos, (hτ' 1).2]
  refine eq_of_mul ?_
  rw [two_pi_mul_crossing, hx, hy, angleChange_eq_sub (by fun_prop) hθ]
  push_cast
  ring

/-- A closed curve crosses the hypersurface as often as the dual map turns along it. -/
theorem crossing_closedCurve (g : C(Circle, M)) (γ : Path x x)
    (hγ : ∀ t : unitInterval, γ t = g (Circle.exp (2 * π * t))) :
    crossing B hB γ = Circle.mapDegree ((⟨dual B, hB⟩ : C(M, Circle)).comp g) := by
  obtain ⟨G, hG⟩ := Circle.exists_lift ((⟨dual B, hB⟩ : C(M, Circle)).comp g)
  obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 (show Circle.exp (G (0 + 2 * π)) = Circle.exp (G 0) by
    rw [hG, hG, zero_add, Circle.exp_two_pi, Circle.exp_zero])
  rw [Circle.mapDegree_eq_of_lift G.continuous hG (t := 0) hk]
  refine eq_of_mul ?_
  rw [two_pi_mul_crossing, sub_self, sub_zero,
    angleChange_eq_sub (θ := fun t => G (2 * π * t)) (by fun_prop) fun t => ?_]
  · simp only [Icc.coe_one, Icc.coe_zero, mul_one, mul_zero]
    rw [zero_add] at hk
    linarith
  · rw [hG]
    exact congrArg (dual B) (hγ t).symm

/-- Example. The circle `S¹ × {1}` of the torus crosses the curve `{-1} × S¹` once, and the circle
`{1} × S¹` does not cross it. -/
theorem crossing_torus (γ δ : Path ((1 : Circle), (1 : Circle)) (1, 1))
    (hγ : ∀ t : unitInterval, γ t = (Circle.exp (2 * π * t), 1))
    (hδ : ∀ t : unitInterval, δ t = (1, Circle.exp (2 * π * t))) :
    crossing CollapseMap.Sanity.torusCollar
        (CollapseMap.Sanity.continuous_dual_of_compact _) γ = 1 ∧
      crossing CollapseMap.Sanity.torusCollar
        (CollapseMap.Sanity.continuous_dual_of_compact _) δ = 0 :=
  ⟨(crossing_closedCurve _ _ ⟨fun w => (w, 1), by fun_prop⟩ γ hγ).trans
      CollapseMap.Sanity.torus_mapDegree_crossing,
    (crossing_closedCurve _ _ ⟨fun w => (1, w), by fun_prop⟩ δ hδ).trans
      CollapseMap.Sanity.torus_mapDegree_parallel⟩

end Published2.CutCrossing.Sanity
