/-
Tests for the graded polynomial ring in which every variable has degree two.
-/
import Canon.RingTheory.NilHecke.GradedPolynomialRing
import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# Tests for `NilHecke.gradedPolynomialRing`

* The degrees: every variable has degree `2` (`X_mem`, `decompose_X`), not `1` (`X_notMem_one`);
  the integers have degree `0` (`C_mem`); degrees add under products (`mul_mem`), so
  `x₀ x₁` has degree `4` (`X_mul_X_mem`).
* The ring is the direct sum of its homogeneous components (`isInternal`).
* The components: the component of degree `2 d` of a polynomial is its homogeneous component of
  degree `d` for the usual grading (`proj_two_mul`), and the components of odd degree are `0`
  (`proj_two_mul_add_one`). So the polynomials of degree `2 d` are the homogeneous polynomials of
  usual degree `d` (`polynomialComponent_two_mul`), and only `0` has an odd degree
  (`polynomialComponent_two_mul_add_one`).
* Values: the polynomials of degree `0` are the integers (`polynomialComponent_zero`), those of
  degree `2` are the linear combinations of the variables (`polynomialComponent_two`); the
  components of `x₀ x₁ + x₀ + 3` in `P_2` are `3`, `x₀` and `x₀ x₁` in the degrees `0`, `2` and
  `4` (`proj_example_zero`, `proj_example_two`, `proj_example_four`).
-/

namespace NilHecke.GradedPolynomialRingSanity

open MvPolynomial

variable (a : ℕ)

/-- Every variable `x_i` has degree `2`. -/
theorem X_mem (i : Fin a) : (X i : MvPolynomial (Fin a) ℤ) ∈ polynomialComponent a 2 :=
  isWeightedHomogeneous_X ℤ _ i

/-- The integers have degree `0`. -/
theorem C_mem (n : ℤ) : (C n : MvPolynomial (Fin a) ℤ) ∈ polynomialComponent a 0 :=
  isWeightedHomogeneous_C _ n

/-- The variable `x_i` is its own component of degree `2`, its other components being `0`. -/
theorem decompose_X (i : Fin a) :
    DirectSum.decompose (polynomialComponent a) (X i) =
      DirectSum.of (fun d => polynomialComponent a d) 2 ⟨X i, X_mem a i⟩ :=
  DirectSum.decompose_of_mem _ (X_mem a i)

/-- The ring `P_a` is the direct sum of its homogeneous components. -/
theorem isInternal : DirectSum.IsInternal (polynomialComponent a) :=
  DirectSum.Decomposition.isInternal _

/-- The degree of a product of homogeneous polynomials is the sum of their degrees. -/
theorem mul_mem {m n : ℕ} {p q : MvPolynomial (Fin a) ℤ} (hp : p ∈ polynomialComponent a m)
    (hq : q ∈ polynomialComponent a n) : p * q ∈ polynomialComponent a (m + n) :=
  SetLike.mul_mem_graded hp hq

/-- The product `x₀ x₁` has degree `4` in `P_2`. -/
theorem X_mul_X_mem : (X 0 * X 1 : MvPolynomial (Fin 2) ℤ) ∈ polynomialComponent 2 4 :=
  mul_mem 2 (X_mem 2 0) (X_mem 2 1)

/-- With every variable in degree `2`, the degree of a monomial is twice its usual degree. -/
theorem weight_eq (m : Fin a →₀ ℕ) : Finsupp.weight (fun _ : Fin a => 2) m = 2 * m.degree := by
  simp [Finsupp.weight_apply, Finsupp.degree_apply, Finsupp.sum, Finset.mul_sum, mul_comm]

/-- The component of degree `n` of a polynomial `p` of `P_a` is the sum of the terms of `p` whose
monomials have degree `n`. -/
theorem proj_eq (n : ℕ) (p : MvPolynomial (Fin a) ℤ) :
    GradedRing.proj (polynomialComponent a) n p =
      weightedHomogeneousComponent (fun _ : Fin a => 2) n p := by
  classical
  exact weightedDecomposition.decompose'_apply ℤ (fun _ : Fin a => 2) p n

/-- The component of degree `2 d` of a polynomial of `P_a` is its homogeneous component of degree
`d` for the usual grading, in which the variables have degree `1`. -/
theorem proj_two_mul (d : ℕ) (p : MvPolynomial (Fin a) ℤ) :
    GradedRing.proj (polynomialComponent a) (2 * d) p = homogeneousComponent d p := by
  classical
  rw [proj_eq]
  ext m
  rw [coeff_weightedHomogeneousComponent, coeff_homogeneousComponent, weight_eq]
  simp

/-- The components of odd degree of a polynomial of `P_a` are `0`. -/
theorem proj_two_mul_add_one (d : ℕ) (p : MvPolynomial (Fin a) ℤ) :
    GradedRing.proj (polynomialComponent a) (2 * d + 1) p = 0 := by
  classical
  rw [proj_eq]
  ext m
  rw [coeff_weightedHomogeneousComponent, weight_eq, if_neg (by omega), coeff_zero]

/-- The polynomials of degree `2 d` in `P_a` are the homogeneous polynomials of degree `d` for the
usual grading. -/
theorem polynomialComponent_two_mul (d : ℕ) :
    polynomialComponent a (2 * d) = homogeneousSubmodule (Fin a) ℤ d := by
  ext p
  change (∀ ⦃m⦄, coeff m p ≠ 0 → Finsupp.weight (fun _ : Fin a => 2) m = 2 * d) ↔
    ∀ ⦃m⦄, coeff m p ≠ 0 → Finsupp.weight (1 : Fin a → ℕ) m = d
  refine forall_congr' fun m => imp_congr_right fun _ => ?_
  have h : Finsupp.weight (1 : Fin a → ℕ) m = m.degree :=
    (DFunLike.congr_fun Finsupp.degree_eq_weight_one m).symm
  rw [weight_eq, h]
  omega

/-- Only `0` has an odd degree in `P_a`. -/
theorem polynomialComponent_two_mul_add_one (d : ℕ) : polynomialComponent a (2 * d + 1) = ⊥ := by
  rw [eq_bot_iff]
  intro p hp
  rw [Submodule.mem_bot]
  have h := proj_two_mul_add_one a d p
  rwa [GradedRing.proj_apply, DirectSum.decompose_of_mem_same _ hp] at h

/-- The polynomials of degree `0` in `P_a` are the integers. -/
theorem polynomialComponent_zero : polynomialComponent a 0 = 1 := by
  rw [← mul_zero 2, polynomialComponent_two_mul, homogeneousSubmodule_zero]

/-- The polynomials of degree `2` in `P_a` are the linear combinations of the variables. -/
theorem polynomialComponent_two :
    polynomialComponent a 2 = Submodule.span ℤ (Set.range X) := by
  rw [← mul_one 2, polynomialComponent_two_mul, homogeneousSubmodule_one_eq_span_X]

/-- The variables do not have degree `1`. -/
theorem X_notMem_one (i : Fin a) : (X i : MvPolynomial (Fin a) ℤ) ∉ polynomialComponent a 1 := by
  have h := polynomialComponent_two_mul_add_one a 0
  rw [mul_zero, zero_add] at h
  rw [h, Submodule.mem_bot]
  exact X_ne_zero i

/-- The component of degree `0` of `x₀ x₁ + x₀ + 3` in `P_2` is `3`. -/
theorem proj_example_zero :
    GradedRing.proj (polynomialComponent 2) 0 (X 0 * X 1 + X 0 + C 3) = C 3 := by
  have h4 := DirectSum.decompose_of_mem_ne (polynomialComponent 2) X_mul_X_mem (show 4 ≠ 0 by omega)
  have h2 := DirectSum.decompose_of_mem_ne (polynomialComponent 2) (X_mem 2 0) (show 2 ≠ 0 by omega)
  have h0 := DirectSum.decompose_of_mem_same (polynomialComponent 2) (C_mem 2 3)
  simp only [GradedRing.proj_apply, DirectSum.decompose_add, DirectSum.add_apply,
    Submodule.coe_add, h4, h2, h0, zero_add]

/-- The component of degree `2` of `x₀ x₁ + x₀ + 3` in `P_2` is `x₀`. -/
theorem proj_example_two :
    GradedRing.proj (polynomialComponent 2) 2 (X 0 * X 1 + X 0 + C 3) = X 0 := by
  have h4 := DirectSum.decompose_of_mem_ne (polynomialComponent 2) X_mul_X_mem (show 4 ≠ 2 by omega)
  have h2 := DirectSum.decompose_of_mem_same (polynomialComponent 2) (X_mem 2 0)
  have h0 := DirectSum.decompose_of_mem_ne (polynomialComponent 2) (C_mem 2 3) (show 0 ≠ 2 by omega)
  simp only [GradedRing.proj_apply, DirectSum.decompose_add, DirectSum.add_apply,
    Submodule.coe_add, h4, h2, h0, zero_add, add_zero]

/-- The component of degree `4` of `x₀ x₁ + x₀ + 3` in `P_2` is `x₀ x₁`. -/
theorem proj_example_four :
    GradedRing.proj (polynomialComponent 2) 4 (X 0 * X 1 + X 0 + C 3) = X 0 * X 1 := by
  have h4 := DirectSum.decompose_of_mem_same (polynomialComponent 2) X_mul_X_mem
  have h2 := DirectSum.decompose_of_mem_ne (polynomialComponent 2) (X_mem 2 0) (show 2 ≠ 4 by omega)
  have h0 := DirectSum.decompose_of_mem_ne (polynomialComponent 2) (C_mem 2 3) (show 0 ≠ 4 by omega)
  simp only [GradedRing.proj_apply, DirectSum.decompose_add, DirectSum.add_apply,
    Submodule.coe_add, h4, h2, h0, add_zero]

end NilHecke.GradedPolynomialRingSanity
