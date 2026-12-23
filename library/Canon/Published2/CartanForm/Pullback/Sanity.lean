/-
Tests for `Canon.Published2.CartanForm.Pullback`.
-/
import Canon.Hyperbolic.ChernSimons
import Canon.Published2.CartanForm.Pullback
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# Tests for the invariant three-form of a matrix group

* For an invariant bilinear form the values are alternating (`pullback_swap`), and multiplication by
  a constant element of the group on the left changes nothing.
* For the product of three one-parameter subgroups `exp (x a) exp (y b) exp (z c)` the value at the
  identity is `-P(a, [b, c])`. In `SL(2, ℂ)` it is `-1` for `P = (1/2) Tr` and the standard basis.
* On maps of hyperbolic 3-space to `SL(2, ℂ)` it is the density by which the library computes the
  Chern–Simons invariant of a hyperbolic manifold.
* Values on real matrices; the form vanishes on commutative groups.
-/

namespace Published2.CartanForm.Sanity

variable {E A F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedRing A] [NormedAlgebra ℝ A]
  [AddCommGroup F] [Module ℝ F]

/-- An invariant bilinear form gives an alternating form: exchanging two neighbouring vectors
changes the sign. -/
theorem pullback_swap {P : A →ₗ[ℝ] A →ₗ[ℝ] F}
    (hP : ∀ a b c, P (a * b - b * a) c = P a (b * c - c * b)) (f : E → A) (x u v w : E) :
    pullback P f x v u w = -pullback P f x u v w ∧
      pullback P f x u w v = -pullback P f x u v w := by
  constructor
  · simp only [pullback]
    rw [← hP, ← neg_sub (_ * _), map_neg, LinearMap.neg_apply, hP]
  · simp only [pullback]
    rw [← neg_sub (_ * _), map_neg]

/-- The form is invariant under left multiplication by a constant element of the group. -/
theorem pullback_mul_left (P : A →ₗ[ℝ] A →ₗ[ℝ] F) (f : E → A) {x : E} (hf : DifferentiableAt ℝ f x)
    (c : Aˣ) (u v w : E) :
    pullback P (fun y => c * f y) x u v w = pullback P f x u v w := by
  have h : ∀ y, Ring.inverse (c * f x) * fderiv ℝ (fun y => c * f y) x y =
      Ring.inverse (f x) * fderiv ℝ f x y := fun y => by
    have hi : Ring.inverse (c * f x) = Ring.inverse (f x) * (c⁻¹ : Aˣ) := by
      by_cases hx : IsUnit (f x)
      · obtain ⟨d, hd⟩ := hx
        rw [← hd, ← Units.val_mul, Ring.inverse_unit, Ring.inverse_unit, mul_inv_rev, Units.val_mul]
      · rw [Ring.inverse_non_unit _ hx, Ring.inverse_non_unit _ (by simpa using hx), zero_mul]
    rw [hi, fderiv_const_mul hf]
    simp [mul_assoc]
  simp only [pullback, h]

open NormedSpace in
/-- The value at the identity for the product of three one-parameter subgroups. -/
theorem pullback_exp [CompleteSpace A] (P : A →ₗ[ℝ] A →ₗ[ℝ] F) (a b c : A) :
    pullback P (fun x : Fin 3 → ℝ => exp (x 0 • a) * exp (x 1 • b) * exp (x 2 • c)) 0
        (Pi.single 0 1) (Pi.single 1 1) (Pi.single 2 1) = -P a (b * c - c * b) := by
  have h1 : ∀ (i : Fin 3) (a : A), HasFDerivAt (fun x : Fin 3 → ℝ => exp (x i • a))
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => ℝ) i).smulRight a) 0 := fun i a => by
    have := (hasFDerivAt_exp_zero (𝕂 := ℝ) (𝔸 := A))
    have h0 : HasFDerivAt (fun x : Fin 3 → ℝ => x i • a)
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => ℝ) i).smulRight a) 0 :=
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i).smulRight a).hasFDerivAt
    have h2 := HasFDerivAt.comp (g := exp) (0 : Fin 3 → ℝ) (by simpa using this) h0
    simpa using! h2
  have h := ((h1 0 a).mul' (h1 1 b)).mul' (h1 2 c)
  have hd : fderiv ℝ (fun x : Fin 3 → ℝ => exp (x 0 • a) * exp (x 1 • b) * exp (x 2 • c)) 0 = _ :=
    h.fderiv
  simp only [pullback, hd]
  simp

/-- The derivative may be taken in any coordinates of the algebra. -/
theorem pullback_comp {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (P : A →ₗ[ℝ] A →ₗ[ℝ] F) (L : V ≃L[ℝ] A) (f : E → V) (x u v w : E) :
    pullback P (fun y => L (f y)) x u v w =
      -P (Ring.inverse (L (f x)) * L (fderiv ℝ f x u))
        (Ring.inverse (L (f x)) * L (fderiv ℝ f x v) * (Ring.inverse (L (f x)) * L (fderiv ℝ f x w)) -
          Ring.inverse (L (f x)) * L (fderiv ℝ f x w) *
            (Ring.inverse (L (f x)) * L (fderiv ℝ f x v))) := by
  have h : fderiv ℝ (fun y => L (f y)) x = _ := L.comp_fderiv
  simp only [pullback, h, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe]

/-- On a commutative group the form vanishes. -/
theorem pullback_of_commute (P : A →ₗ[ℝ] A →ₗ[ℝ] F) (hA : ∀ a b : A, a * b = b * a) (f : E → A)
    (x u v w : E) : pullback P f x u v w = 0 := by
  simp only [pullback]
  rw [sub_eq_zero.2 (hA _ _), map_zero, neg_zero]

/-- The value on the group of all invertible elements, in the coordinates of the algebra. -/
theorem pullback_id (P : A →ₗ[ℝ] A →ₗ[ℝ] F) (x u v w : A) :
    pullback P (fun a => a) x u v w = -P (Ring.inverse x * u)
      (Ring.inverse x * v * (Ring.inverse x * w) - Ring.inverse x * w * (Ring.inverse x * v)) := by
  simp [pullback]

open scoped Matrix.Norms.Operator

/-- On real matrices, with the product as bilinear form, the value at the identity on the standard
basis `h, e, f` of `sl(2)` is `-h [e, f] = -1`. -/
theorem pullback_one :
    pullback (LinearMap.mul ℝ (Matrix (Fin 2) (Fin 2) ℝ)) (fun a => a) 1 !![1, 0; 0, -1]
      !![0, 1; 0, 0] !![0, 0; 1, 0] = !![-1, 0; 0, -1] := by
  refine (pullback_id (A := Matrix (Fin 2) (Fin 2) ℝ) _ _ _ _ _).trans ?_
  simp

/-- At twice the identity the same vectors are divided by `2`. -/
theorem pullback_two :
    pullback (LinearMap.mul ℝ (Matrix (Fin 2) (Fin 2) ℝ)) (fun a => a) !![2, 0; 0, 2]
      !![1, 0; 0, -1] !![0, 1; 0, 0] !![0, 0; 1, 0] = !![-1 / 8, 0; 0, -1 / 8] := by
  refine (pullback_id (A := Matrix (Fin 2) (Fin 2) ℝ) _ _ _ _ _).trans ?_
  have h : Ring.inverse !![(2 : ℝ), 0; 0, 2] = !![1 / 2, 0; 0, 1 / 2] := by
    rw [← Matrix.nonsing_inv_eq_ringInverse]
    exact Matrix.inv_eq_left_inv (by simp [Matrix.one_fin_two])
  rw [h]
  simp
  norm_num

/-- The form `(1/2) Tr` on complex matrices. -/
noncomputable def halfTrace (n : ℕ) :
    Matrix (Fin n) (Fin n) ℂ →ₗ[ℝ] Matrix (Fin n) (Fin n) ℂ →ₗ[ℝ] ℂ :=
  LinearMap.mk₂ ℝ (fun X Y => 1 / 2 * (X * Y).trace)
    (fun X Y Z => by rw [add_mul, Matrix.trace_add, mul_add])
    (fun c X Y => by rw [smul_mul_assoc, Matrix.trace_smul, mul_smul_comm])
    (fun X Y Z => by rw [mul_add, Matrix.trace_add, mul_add])
    (fun c X Y => by rw [mul_smul_comm, Matrix.trace_smul, mul_smul_comm])

/-- The form `(1/2) Tr` is invariant. -/
theorem halfTrace_invariant (n : ℕ) (a b c : Matrix (Fin n) (Fin n) ℂ) :
    halfTrace n (a * b - b * a) c = halfTrace n a (b * c - c * b) := by
  simp only [halfTrace, LinearMap.mk₂_apply, sub_mul, mul_sub, Matrix.trace_sub]
  rw [mul_assoc b, Matrix.trace_mul_comm b, mul_assoc, mul_assoc]

open NormedSpace in
/-- For the coordinates `exp (x h) exp (y e) exp (z f)` of `SL(2, ℂ)` the value at the identity
is `-1`. -/
theorem pullback_sl2 :
    pullback (halfTrace 2) (fun x : Fin 3 → ℝ => exp (x 0 • !![(1 : ℂ), 0; 0, -1]) *
        exp (x 1 • !![(0 : ℂ), 1; 0, 0]) * exp (x 2 • !![(0 : ℂ), 0; 1, 0])) 0
        (Pi.single 0 1) (Pi.single 1 1) (Pi.single 2 1) = -1 := by
  refine (pullback_exp (A := Matrix (Fin 2) (Fin 2) ℂ) _ _ _ _).trans ?_
  simp [halfTrace]
  norm_num

/-- On maps of hyperbolic 3-space to `SL(2, ℂ)` the values on the coordinate vectors are the
density with which the library computes the Chern–Simons invariant. -/
theorem pullback_eq_chernSimonsDensity
    (g : Hyperbolic.UpperHalfSpace → Matrix.SpecialLinearGroup (Fin 2) ℂ) (x : ℂ × ℝ) :
    pullback (halfTrace 2) (fun y => Matrix.of (Hyperbolic.gaugeEntries g y)) x
      (1, 0) (Complex.I, 0) (0, 1) = Hyperbolic.chernSimonsDensity g x := by
  refine (pullback_comp (halfTrace 2) (LinearEquiv.toContinuousLinearEquiv
    (Matrix.ofLinearEquiv (m := Fin 2) (n := Fin 2) (α := ℂ) ℝ)) (Hyperbolic.gaugeEntries g) x
      _ _ _).trans ?_
  simp only [Hyperbolic.chernSimonsDensity, Matrix.nonsing_inv_eq_ringInverse, halfTrace,
    LinearMap.mk₂_apply]
  exact (neg_mul _ _).symm

end Published2.CartanForm.Sanity
