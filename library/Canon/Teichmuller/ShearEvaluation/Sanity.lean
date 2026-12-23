/-
Tests for the evaluation at shear coordinates.
-/
import Canon.Teichmuller.ShearEvaluation
import Canon.Lemmas.Skein.ChekhovFock
import Mathlib.Data.Fintype.BigOperators

/-!
# Tests for the evaluation at shear coordinates

Values: a monomial goes to the product of the powers of the square roots, a generator `Z i` to
`√(x i)`, its square to `x i`, the unit to `1`; in the triangle with `x = (4, 9, 1)` the
monomial `Z₀ Z₁` goes to `6` and `Z₀⁻¹` to `1 / 2`.  Properties: for the parameter `1` and
positive `x` the evaluation is multiplicative, so it is an algebra homomorphism.  Failures: for
the parameter `-1` it is not multiplicative; at a negative number the generator goes to `0`.
-/

namespace Teichmuller

namespace ShearEvaluationSanity

open Complex

variable {F E : Type*} [Fintype F] [Fintype E]

/-! ### Values -/

/-- A monomial is sent to the product of the powers of the square roots. -/
theorem shearEval_monomial (ω : ℂˣ) (side : F → Fin 3 → E) (x : E → ℝ) (k : E → ℤ) :
    shearEval ω side x (Skein.ChekhovFock.monomial ω side k) =
      ∏ i, ((Real.sqrt (x i) : ℝ) : ℂ) ^ k i := by
  rw [Skein.ChekhovFock.monomial_eq_e]
  unfold shearEval
  rw [← Skein.QuantumTorus.basis_apply, Module.Basis.constr_basis]

/-- The unit is sent to `1`. -/
theorem shearEval_one (ω : ℂˣ) (side : F → Fin 3 → E) (x : E → ℝ) :
    shearEval ω side x 1 = 1 := by
  have h := shearEval_monomial ω side x 0
  rw [Skein.ChekhovFock.monomial_eq_e, Skein.QuantumTorus.e_zero] at h
  simpa using h

/-- The generator of an edge is sent to the square root of the number on this edge. -/
theorem shearEval_gen [DecidableEq E] (ω : ℂˣ) (side : F → Fin 3 → E) (x : E → ℝ) (i : E) :
    shearEval ω side x (Skein.ChekhovFock.gen ω side i : Skein.ChekhovFock ℂ ω side) =
      ((Real.sqrt (x i) : ℝ) : ℂ) := by
  have h := shearEval_monomial ω side x (Pi.single i 1)
  rw [Finset.prod_eq_single i] at h
  · have hg : (Skein.ChekhovFock.gen ω side i : Skein.ChekhovFock ℂ ω side) =
        Skein.ChekhovFock.monomial ω side (Pi.single i 1) := Skein.ChekhovFock.coe_gen ω side i
    rw [hg, h]
    simp
  · intro j _ hj
    simp [Pi.single_eq_of_ne hj]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

/-- The square of the generator of an edge, the generator `X i` of the algebra without square
roots, is sent to the number on this edge when it is not negative: the shear coordinate
itself. -/
theorem shearEval_gen_sq [DecidableEq E] (ω : ℂˣ) (side : F → Fin 3 → E) (x : E → ℝ) (i : E)
    (hx : 0 ≤ x i) :
    shearEval ω side x (Skein.ChekhovFock.monomial ω side (2 • Pi.single i 1)) = (x i : ℂ) := by
  rw [shearEval_monomial, Finset.prod_eq_single i]
  · have h2 : ((2 : ℕ) • (Pi.single i 1 : E → ℤ)) i = 2 := by simp
    rw [h2]
    have h3 : ((Real.sqrt (x i) : ℝ) : ℂ) ^ (2 : ℤ) = ((Real.sqrt (x i) ^ 2 : ℝ) : ℂ) := by
      push_cast
      norm_cast
    rw [h3, Real.sq_sqrt hx]
  · intro j _ hj
    simp [Pi.single_eq_of_ne hj]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

/-- At a negative number the generator is sent to `0`: the square root of a negative number is
`0` by convention, and the evaluation is meant for positive numbers only. -/
theorem shearEval_gen_of_neg [DecidableEq E] (ω : ℂˣ) (side : F → Fin 3 → E) (x : E → ℝ)
    (i : E) (hx : x i < 0) :
    shearEval ω side x (Skein.ChekhovFock.gen ω side i : Skein.ChekhovFock ℂ ω side) = 0 := by
  rw [shearEval_gen, Real.sqrt_eq_zero_of_nonpos hx.le]
  simp

/-! ### The commutative case -/

/-- For the parameter `1` and positive numbers the evaluation is multiplicative. -/
theorem shearEval_mul (side : F → Fin 3 → E) (x : E → ℝ) (hx : ∀ i, 0 < x i)
    (y z : Skein.ChekhovFock ℂ 1 side) :
    shearEval 1 side x (y * z) = shearEval 1 side x y * shearEval 1 side x z := by
  have hne : ∀ i, ((Real.sqrt (x i) : ℝ) : ℂ) ≠ 0 := fun i => by
    have := Real.sqrt_pos.mpr (hx i)
    exact_mod_cast this.ne'
  have key : ∀ a b : E → ℤ,
      shearEval 1 side x (Skein.QuantumTorus.e 1 (Surface.edgeForm side) a *
        Skein.QuantumTorus.e 1 (Surface.edgeForm side) b) =
      shearEval 1 side x (Skein.QuantumTorus.e 1 (Surface.edgeForm side) a) *
        shearEval 1 side x (Skein.QuantumTorus.e 1 (Surface.edgeForm side) b) := by
    intro a b
    rw [Skein.QuantumTorus.e_mul_e]
    have h1 := shearEval_monomial 1 side x (a + b)
    have h2 := shearEval_monomial 1 side x a
    have h3 := shearEval_monomial 1 side x b
    rw [Skein.ChekhovFock.monomial_eq_e] at h1 h2 h3
    rw [map_smul, h1, h2, h3, ← Finset.prod_mul_distrib]
    simp only [one_zpow, Units.val_one, one_smul, Pi.add_apply]
    exact Finset.prod_congr rfl fun i _ => zpow_add₀ (hne i) _ _
  have h1 : ∀ a : E → ℤ, (shearEval 1 side x) ∘ₗ
      LinearMap.mulLeft ℂ (Skein.QuantumTorus.e 1 (Surface.edgeForm side) a) =
      (shearEval 1 side x (Skein.QuantumTorus.e 1 (Surface.edgeForm side) a)) •
        shearEval 1 side x := by
    intro a
    refine Skein.QuantumTorus.linearMap_ext fun b => ?_
    simpa using key a b
  have h2 : (shearEval 1 side x) ∘ₗ LinearMap.mulRight ℂ z =
      (shearEval 1 side x z) • shearEval 1 side x := by
    refine Skein.QuantumTorus.linearMap_ext fun a => ?_
    have := congrArg (fun f : Skein.ChekhovFock ℂ 1 side →ₗ[ℂ] ℂ => f z) (h1 a)
    simpa [mul_comm] using this
  have := congrArg (fun f : Skein.ChekhovFock ℂ 1 side →ₗ[ℂ] ℂ => f y) h2
  simpa [mul_comm] using this

/-- For the parameter `1` and positive numbers the evaluation is an algebra homomorphism to the
complex numbers: the substitution of `√(x i)` for the generator `Z i`. -/
theorem exists_algHom_eq_shearEval (side : F → Fin 3 → E) (x : E → ℝ) (hx : ∀ i, 0 < x i) :
    ∃ g : Skein.ChekhovFock ℂ 1 side →ₐ[ℂ] ℂ, ∀ y, g y = shearEval 1 side x y :=
  ⟨AlgHom.ofLinearMap (shearEval 1 side x) (shearEval_one 1 side x) (shearEval_mul side x hx),
    fun _ => rfl⟩

/-! ### The triangle -/

/-- The labelling of the single triangle: the side `k` lies on the edge `k`. -/
def triangle : Unit → Fin 3 → Fin 3 := fun _ k => k

/-- In the triangle with the numbers `4, 9, 1` on its edges, the monomial `Z₀ Z₁` is sent to
`√4 * √9 = 6`. -/
theorem shearEval_triangle_mul :
    shearEval 1 triangle ![4, 9, 1] (Skein.ChekhovFock.monomial 1 triangle ![1, 1, 0]) = 6 := by
  rw [shearEval_monomial, Fin.prod_univ_three]
  have h4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  have h9 : Real.sqrt 9 = 3 := by
    rw [show (9 : ℝ) = 3 ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  simp [h4, h9]
  norm_num

/-- In the same triangle the inverse of the generator `Z₀` is sent to `1 / √4 = 1 / 2`. -/
theorem shearEval_triangle_inv :
    shearEval 1 triangle ![4, 9, 1] (Skein.ChekhovFock.monomial 1 triangle ![-1, 0, 0]) =
      1 / 2 := by
  rw [shearEval_monomial, Fin.prod_univ_three]
  have h4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  simp [h4]

/-- For the parameter `-1` the evaluation is not multiplicative: in the triangle the generators
`Z₀` and `Z₁`, the monomials with exponents `(1, 0, 0)` and `(0, 1, 0)`, have a product equal
to `-1` times the Weyl ordered monomial with exponents `(1, 1, 0)`; its value at
`x = (1, 1, 1)` is `-1`, while both factors have the value `1`. -/
theorem shearEval_neg_one_mul_ne :
    shearEval (-1) triangle (fun _ => 1)
        (Skein.ChekhovFock.monomial (-1) triangle (Pi.single 0 1) *
          Skein.ChekhovFock.monomial (-1) triangle (Pi.single 1 1)) ≠
      shearEval (-1) triangle (fun _ => 1)
          (Skein.ChekhovFock.monomial (-1) triangle (Pi.single 0 1)) *
        shearEval (-1) triangle (fun _ => 1)
          (Skein.ChekhovFock.monomial (-1) triangle (Pi.single 1 1)) := by
  have hmul : Skein.ChekhovFock.monomial (R := ℂ) (-1) triangle (Pi.single 0 1) *
      Skein.ChekhovFock.monomial (-1) triangle (Pi.single 1 1) =
      (((-1 : ℂˣ) ^ (Surface.edgeForm triangle (Pi.single 0 1) (Pi.single 1 1)) : ℂˣ) : ℂ) •
        Skein.ChekhovFock.monomial (-1) triangle (Pi.single 0 1 + Pi.single 1 1) :=
    Skein.ChekhovFock.monomial_mul_monomial _ _ _ _
  have hform : Surface.edgeForm triangle (Pi.single 0 1) (Pi.single 1 1) = -1 := by
    change ∑ f : Unit, ∑ k : Fin 3,
      ((Pi.single 0 1 : Fin 3 → ℤ) (triangle f (k + 1)) *
          (Pi.single 1 1 : Fin 3 → ℤ) (triangle f k) -
        (Pi.single 0 1 : Fin 3 → ℤ) (triangle f k) *
          (Pi.single 1 1 : Fin 3 → ℤ) (triangle f (k + 1))) = -1
    simp [triangle, Pi.single_apply]
  rw [hmul, hform, map_smul, shearEval_monomial, shearEval_monomial, shearEval_monomial]
  simp
  norm_num

end ShearEvaluationSanity

end Teichmuller
