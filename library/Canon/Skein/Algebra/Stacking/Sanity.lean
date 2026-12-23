import Canon.Skein.Algebra.Stacking
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Data.Rat.Init
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

/-!
# Tests for the stacking algebras

## The deformed commutator

Values in `ℚ` and in `2 × 2` matrices, the cases `u = 1` and `u = -1`, the commutative case,
bilinearity, the symmetry under `u ↦ u⁻¹`, and the identity that turns a pair of resolutions
`a * b = u • c + u⁻¹ • z`, `b * a = u⁻¹ • c + u • z` into `[a, b]_u = (u² - u⁻²) • c`.
-/

namespace deformedCommutator

section Values

/-- In `ℚ`, with `u = 2`: `[3, 5]_2 = 2 * 15 - 15 / 2 = 45 / 2`. -/
theorem rat_two : deformedCommutator (Units.mk0 (2 : ℚ) two_ne_zero) (3 : ℚ) 5 = 45 / 2 := by
  simp only [deformedCommutator, Units.val_mk0, Units.val_inv_eq_inv_val, smul_eq_mul]
  norm_num

/-- In `2 × 2` rational matrices, with `u = 2`, the matrix units `a = E₁₂` and `b = E₂₁` have
`a * b = E₁₁` and `b * a = E₂₂`, so `[a, b]_2 = diag (2, -1 / 2)`. -/
theorem matrix_units :
    deformedCommutator (Units.mk0 (2 : ℚ) two_ne_zero) !![(0 : ℚ), 1; 0, 0] !![(0 : ℚ), 0; 1, 0] =
      !![(2 : ℚ), 0; 0, -1 / 2] := by
  simp only [deformedCommutator, Units.val_mk0, Units.val_inv_eq_inv_val]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num

/-- The same matrix units in the other order: `[b, a]_2 = diag (-1 / 2, 2)`, which is not
`-[a, b]_2`. -/
theorem matrix_units_swap :
    deformedCommutator (Units.mk0 (2 : ℚ) two_ne_zero) !![(0 : ℚ), 0; 1, 0] !![(0 : ℚ), 1; 0, 0] =
      !![(-1 / 2 : ℚ), 0; 0, 2] := by
  simp only [deformedCommutator, Units.val_mk0, Units.val_inv_eq_inv_val]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num

end Values

section Properties

variable {R B : Type*} [CommRing R] [Ring B] [Algebra R B]

/-- For `u = 1` it is the commutator `a * b - b * a`. -/
theorem one_eq_commutator (a b : B) : deformedCommutator (1 : Rˣ) a b = a * b - b * a := by
  simp [deformedCommutator]

/-- For `u = -1` it is the opposite commutator `b * a - a * b`. -/
theorem neg_one_eq (a b : B) : deformedCommutator (-1 : Rˣ) a b = b * a - a * b := by
  simp only [deformedCommutator, Units.val_neg, Units.val_one, inv_neg, inv_one, neg_smul,
    one_smul]
  abel

/-- Exchanging the two elements and inverting `u` changes the sign. -/
theorem swap_inv (u : Rˣ) (a b : B) :
    deformedCommutator u⁻¹ b a = -deformedCommutator u a b := by
  simp [deformedCommutator]

/-- It is additive in the first element. -/
theorem add_left (u : Rˣ) (a a' b : B) :
    deformedCommutator u (a + a') b = deformedCommutator u a b + deformedCommutator u a' b := by
  simp only [deformedCommutator, add_mul, mul_add, smul_add]
  abel

/-- It is additive in the second element. -/
theorem add_right (u : Rˣ) (a b b' : B) :
    deformedCommutator u a (b + b') = deformedCommutator u a b + deformedCommutator u a b' := by
  simp only [deformedCommutator, add_mul, mul_add, smul_add]
  abel

/-- Scalars come out of the first element. -/
theorem smul_left (u : Rˣ) (r : R) (a b : B) :
    deformedCommutator u (r • a) b = r • deformedCommutator u a b := by
  simp only [deformedCommutator, smul_mul_assoc, mul_smul_comm, smul_sub, smul_comm r]

/-- Where `a` and `b` commute, `[a, b]_u = (u - u⁻¹) • (a * b)`. -/
theorem of_commute (u : Rˣ) {a b : B} (h : Commute a b) :
    deformedCommutator u a b = ((u : R) - (↑u⁻¹ : R)) • (a * b) := by
  rw [deformedCommutator, sub_smul, h.eq]

/-- If `a * b = u • c + u⁻¹ • z` and `b * a = u⁻¹ • c + u • z`, then
`[a, b]_u = (u² - u⁻²) • c`: the term in `z` cancels. -/
theorem of_resolutions (u : Rˣ) {a b c z : B} (hab : a * b = (u : R) • c + (↑u⁻¹ : R) • z)
    (hba : b * a = (↑u⁻¹ : R) • c + (u : R) • z) :
    deformedCommutator u a b = ((u : R) ^ 2 - (↑u⁻¹ : R) ^ 2) • c := by
  rw [deformedCommutator, hab, hba, smul_add, smul_add, smul_smul, smul_smul, smul_smul,
    smul_smul, Units.mul_inv, Units.inv_mul, sub_smul, ← sq, ← sq]
  abel

end Properties

end deformedCommutator

/-!
## The element `δ = A² - A⁻²`

Values in `ℚ` and for the skein variable of `ℤ[T, T⁻¹]`, the factorisation
`δ = (A - A⁻¹)(A + A⁻¹)`, the behaviour under `A ↦ A⁻¹` and `A ↦ -A`, the vanishing exactly at the
fourth roots of unity, and the identity of the source: two elements with
`x₁ x₂ = A x₃ + A⁻¹ z` and `x₂ x₁ = A⁻¹ x₃ + A z` have deformed commutator `δ x₃`.
-/

namespace KauffmanDeltaSanity

open Kauffman LaurentPolynomial

variable {R : Type*} [CommRing R]

/-- Value: for the unit `A = 2` of `ℚ` the element is `2² - 2⁻² = 15/4`. -/
theorem delta_two : delta (Units.mk0 (2 : ℚ) two_ne_zero) = 15 / 4 := by
  norm_num [delta]

/-- Value: for the unit `A = 1/3` of `ℚ` the element is `1/9 - 9 = -80/9`. -/
theorem delta_one_third : delta (Units.mk0 (1 / 3 : ℚ) (by norm_num)) = -80 / 9 := by
  norm_num [delta]

/-- Value: the element vanishes at `A = 1`. -/
theorem delta_one : delta (1 : ℚˣ) = 0 := by
  norm_num [delta]

/-- Value: at the imaginary unit, `i² - i⁻² = -1 - (-1) = 0`. -/
theorem delta_I : delta (Units.mk0 Complex.I Complex.I_ne_zero) = 0 := by
  simp [delta, Complex.inv_I]

/-- The skein variable itself: in the ring `ℤ[T, T⁻¹]` of Laurent polynomials, with `A = T`, the
element is the Laurent polynomial `T² - T⁻²`. -/
theorem delta_T :
    delta (isUnit_T (R := ℤ) 1).unit = (T 2 - T (-2) : ℤ[T;T⁻¹]) := by
  have h : ((isUnit_T (R := ℤ) 1).unit⁻¹ : ℤ[T;T⁻¹]ˣ).1 = T (-1) := by
    rw [← mul_right_inj' (isUnit_T (R := ℤ) 1).ne_zero]
    change ((isUnit_T (R := ℤ) 1).unit * (isUnit_T (R := ℤ) 1).unit⁻¹ : ℤ[T;T⁻¹]ˣ).1 = _
    rw [mul_inv_cancel, Units.val_one, ← T_add]
    simp
  rw [delta, h, IsUnit.unit_spec, T_pow, T_pow]
  norm_num

/-- For the skein variable of `ℤ[T, T⁻¹]` the element is not zero: its coefficient at `T²` is
`1`. -/
theorem delta_T_ne_zero : delta (isUnit_T (R := ℤ) 1).unit ≠ 0 := by
  rw [delta_T]
  intro h
  have h2 := congrArg LaurentPolynomial.degree (sub_eq_zero.1 h)
  rw [degree_T, degree_T] at h2
  exact absurd (WithBot.coe_injective h2) (by decide)

/-- Multiplied by `A²` the element becomes `A⁴ - 1`. -/
theorem sq_mul_delta (A : Rˣ) : (A : R) ^ 2 * delta A = (A : R) ^ 4 - 1 := by
  have h : (A : R) ^ 2 * (↑A⁻¹ : R) ^ 2 = 1 := by rw [← mul_pow, A.mul_inv, one_pow]
  rw [delta, mul_sub, h]
  ring

/-- The element vanishes exactly when `A` is a fourth root of unity. -/
theorem delta_eq_zero_iff (A : Rˣ) : delta A = 0 ↔ (A : R) ^ 4 = 1 := by
  rw [← sub_eq_zero (a := (A : R) ^ 4), ← sq_mul_delta]
  exact ⟨fun h => by rw [h, mul_zero],
    fun h => (A ^ 2).isUnit.mul_right_eq_zero.1 (by simpa using h)⟩

/-- Over a field in which `A⁴ ≠ 1` the element is invertible in the sense of being nonzero:
for `A = 2` in `ℚ`. -/
theorem delta_two_ne_zero : delta (Units.mk0 (2 : ℚ) two_ne_zero) ≠ 0 := by
  rw [delta_two]
  norm_num

/-- The element is the product `(A - A⁻¹)(A + A⁻¹)`. -/
theorem delta_eq_mul (A : Rˣ) :
    delta A = ((A : R) - (↑A⁻¹ : R)) * ((A : R) + (↑A⁻¹ : R)) := by
  rw [delta]
  ring

/-- Replacing `A` by its inverse changes the sign. -/
theorem delta_inv (A : Rˣ) : delta A⁻¹ = -delta A := by
  rw [delta, delta, inv_inv]
  ring

/-- Replacing `A` by `-A` changes nothing. -/
theorem delta_neg (A : Rˣ) : delta (-A) = delta A := by
  rw [delta, delta, ← neg_inv, Units.val_neg, Units.val_neg]
  ring

/-- The role of the element in the source: if two elements of an algebra satisfy
`x₁ x₂ = A x₃ + A⁻¹ z` and `x₂ x₁ = A⁻¹ x₃ + A z`, as two curves on a torus meeting once do in
the skein algebra, then their deformed commutator `A x₁ x₂ - A⁻¹ x₂ x₁` is `δ x₃`. -/
theorem deformedCommutator_eq_delta_smul {B : Type*} [Ring B] [Algebra R B] (A : Rˣ)
    (x₁ x₂ x₃ z : B) (h₁ : x₁ * x₂ = (A : R) • x₃ + (↑A⁻¹ : R) • z)
    (h₂ : x₂ * x₁ = (↑A⁻¹ : R) • x₃ + (A : R) • z) :
    deformedCommutator A x₁ x₂ = delta A • x₃ := by
  have h : (A : R) * (↑A⁻¹ : R) = 1 := A.mul_inv
  have h' : (↑A⁻¹ : R) * (A : R) = 1 := A.inv_mul
  rw [deformedCommutator, h₁, h₂, smul_add, smul_add, smul_smul, smul_smul, smul_smul, smul_smul,
    h, h', delta, sub_smul, ← sq, ← sq]
  abel

/-- With `u = A²` the deformed commutator of `1` with itself, in the ring itself, is the
element. -/
theorem deformedCommutator_sq_one_one (A : Rˣ) :
    deformedCommutator (A ^ 2) (1 : R) 1 = delta A := by
  simp [deformedCommutator, delta]

end KauffmanDeltaSanity

/-!
## Central polynomials

Constants are central at every number.
-/

namespace KauffmanCentralSanity

open Kauffman

/-- Threading by a constant polynomial replaces every link by a multiple of the empty link, the
unit of the algebra.  So constants are central at every number. -/
theorem isCentralAt_C (c : ℂ) (ξ : ℂˣ) : IsCentralAt (Polynomial.C c) ξ := by
  classical
  intro E H _ _ _ _ 𝓝 F _ _ _ _ _ _ o L
  unfold threadComponents
  rw [map_sum]
  refine Subalgebra.sum_mem _ fun f hf => ?_
  obtain rfl : f = fun _ => 0 := funext fun k =>
    Finset.mem_singleton.1 (Polynomial.support_C_subset c (Fintype.mem_piFinset.1 hf k))
  rw [map_smul]
  refine Subalgebra.smul_mem _ ?_ _
  rw [SkeinAlgebra.ofSkeinModule, Submodule.liftQ_apply, LinearMap.comp_apply,
    Finsupp.linearCombination_single, one_smul, AlgHom.toLinearMap_apply,
    (RingQuot.mkAlgHom_rel ℂ (s := stackRel F o ℂ ξ) (Or.inr (Or.inl
      ⟨L.cable fun _ => 0, Set.eq_empty_of_forall_notMem fun _ ⟨k, _⟩ => k.2.elim0, rfl, rfl⟩))),
    map_one]
  exact one_mem _

end KauffmanCentralSanity
