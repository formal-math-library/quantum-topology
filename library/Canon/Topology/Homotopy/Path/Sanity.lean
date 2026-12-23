import Canon.Topology.Homotopy.Path
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Tests for paths as maps from the unit interval

* `Path.ofMap f` has the values of the map `f`, and the map is recovered from it, so that the
  paths in `X` are the continuous maps from the unit interval to `X`: every path of Mathlib from
  `x` to `y` is `Path.ofMap` of its underlying map.
* The identity of the interval is the path `t ↦ t` from `0` to `1`; a constant map is the
  constant path; composition with a continuous map is the image of the path.
* The standard loop `s ↦ (cos 2πs, sin 2πs)` in the circle starts and ends at the point `(1, 0)`
  and passes through `(0, 1)`, `(-1, 0)` and `(0, -1)`.
* In the discrete space with two points every path is constant: a map that jumps is no path.
-/

namespace Path.OfMapSanity

open unitInterval

variable {X : Type*} [TopologicalSpace X]

/-! ### The path is the map -/

/-- The path of a map takes the values of the map. -/
theorem ofMap_apply (f : C(I, X)) (t : I) : Path.ofMap f t = f t :=
  rfl

/-- Two maps with the same path are equal. -/
theorem ofMap_injective (f g : C(I, X)) (h : ⇑(Path.ofMap f) = ⇑(Path.ofMap g)) : f = g :=
  ContinuousMap.ext (congrFun h)

/-- Every path from `x` to `y` is the path of its underlying map, once the names `x` and `y` of
its end points are replaced by its values at `0` and `1`. -/
theorem ofMap_toContinuousMap_eq_cast {x y : X} (γ : Path x y) :
    Path.ofMap γ.toContinuousMap = γ.cast γ.source γ.target :=
  rfl

/-- Every path from `x` to `y` comes from a map with `f 0 = x` and `f 1 = y`. -/
theorem exists_ofMap_eq {x y : X} (γ : Path x y) :
    ∃ (f : C(I, X)) (h₀ : f 0 = x) (h₁ : f 1 = y), γ = (Path.ofMap f).cast h₀.symm h₁.symm :=
  ⟨γ.toContinuousMap, γ.source, γ.target, rfl⟩

/-! ### Examples -/

/-- The identity map of the interval is the path `t ↦ t` from `0` to `1`. -/
theorem ofMap_id (t : I) : (Path.ofMap (ContinuousMap.id I) : Path (0 : I) 1) t = t :=
  rfl

/-- A constant map is the constant path. -/
theorem ofMap_const (x : X) : Path.ofMap (ContinuousMap.const I x) = Path.refl x :=
  rfl

/-- The path of a composite `g ∘ f` is the image under `g` of the path of `f`. -/
theorem ofMap_comp {Y : Type*} [TopologicalSpace Y] (g : C(X, Y)) (f : C(I, X)) :
    Path.ofMap (g.comp f) = (Path.ofMap f).map g.continuous :=
  rfl

/-- The standard loop `ω(s) = (cos 2πs, sin 2πs)` in the circle, as a map from the interval to
the unit circle of the complex plane. -/
noncomputable def standardLoop : C(I, Circle) :=
  ⟨fun s => Circle.exp (2 * Real.pi * s), by fun_prop⟩

/-- The standard loop starts and ends at the point `1 = (1, 0)` of the circle. -/
theorem ofMap_standardLoop_endpoints :
    Path.ofMap standardLoop 0 = 1 ∧ Path.ofMap standardLoop 1 = 1 := by
  constructor
  · show Circle.exp (2 * Real.pi * ((0 : I) : ℝ)) = 1
    simp
  · show Circle.exp (2 * Real.pi * ((1 : I) : ℝ)) = 1
    simp

/-- The standard loop is a path from `ω(0)` to `ω(1)`, and at the times `1 / 4`, `1 / 2` and
`3 / 4` it is at the points `i = (0, 1)`, `-1 = (-1, 0)` and `-i = (0, -1)`. -/
theorem ofMap_standardLoop_values {γ : Path (standardLoop 0) (standardLoop 1)}
    (hγ : γ = Path.ofMap standardLoop) :
    (γ ⟨1 / 4, by norm_num, by norm_num⟩ : ℂ) = Complex.I ∧
      (γ ⟨1 / 2, by norm_num, by norm_num⟩ : ℂ) = -1 ∧
      (γ ⟨3 / 4, by norm_num, by norm_num⟩ : ℂ) = -Complex.I := by
  subst hγ
  refine ⟨?_, ?_, ?_⟩
  · show (Circle.exp (2 * Real.pi * (1 / 4)) : ℂ) = Complex.I
    rw [Circle.coe_exp, show ((2 * Real.pi * (1 / 4) : ℝ) : ℂ) * Complex.I =
      (Real.pi / 2 : ℂ) * Complex.I by push_cast; ring, Complex.exp_pi_div_two_mul_I]
  · show (Circle.exp (2 * Real.pi * (1 / 2)) : ℂ) = -1
    rw [Circle.coe_exp, show ((2 * Real.pi * (1 / 2) : ℝ) : ℂ) * Complex.I =
      (Real.pi : ℂ) * Complex.I by push_cast; ring, Complex.exp_pi_mul_I]
  · show (Circle.exp (2 * Real.pi * (3 / 4)) : ℂ) = -Complex.I
    rw [Circle.coe_exp, show ((2 * Real.pi * (3 / 4) : ℝ) : ℂ) * Complex.I =
      (Real.pi : ℂ) * Complex.I + (Real.pi / 2 : ℂ) * Complex.I by push_cast; ring, Complex.exp_add,
      Complex.exp_pi_mul_I, Complex.exp_pi_div_two_mul_I]
    ring

/-! ### A map that jumps is no path -/

/-- In the discrete space with two points every path is constant: there is no path from one
point to the other. -/
theorem ofMap_bool_eq (f : C(I, Bool)) (t : I) : Path.ofMap f t = Path.ofMap f 0 :=
  PreconnectedSpace.constant inferInstance f.continuous

end Path.OfMapSanity
