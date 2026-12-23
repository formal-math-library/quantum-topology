/-
Tests for the q-exponential in topological algebras.
-/
import Canon.QuantumGroup.QExponential
import Canon.QuantumGroup.QNumber
import Canon.Lemmas.QuantumGroup.RMatrix.QExpDivided
import Canon.Hadic.Exp
import Canon.Lemmas.Hadic.ExpSeries
import Canon.Lemmas.Hadic.Sum
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.RingTheory.PowerSeries.PiTopology
import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Topology.Algebra.InfiniteSum.Constructions
import Mathlib.Topology.Algebra.Nonarchimedean.AdicTopology
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Instances.Rat
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

/-!
# Tests for `QuantumGroup.qExponential`

* a nilpotent element has the finite sum as value in every topology, and an element of a product
  algebra whose coordinates are nilpotent has the coordinatewise finite sums;
* the functional equation for `y x = t x y` and the inverse at the inverse base, at low order;
* at the base `1` it is the exponential of real numbers, and at the base `1/2` it has a finite
  radius of convergence;
* in the completion of a polynomial ring at the variable, with an indeterminate as base, the
  coefficient of index `m` is `1 / (m)_t!`;
* the formula in divided powers for the factor of a root in a universal R-matrix;
* in the `h`-adic topology of a separated algebra it is `Hadic.qExp`.
-/

namespace QuantumGroup

namespace QExponentialSanity

section General

variable {R : Type*} [CommRing R] {A : Type*} [Ring A] [Algebra R A] [TopologicalSpace A]

/-- For `x ^ N = 0` the value is the finite sum, in every topology. -/
theorem qExponential_of_pow_eq_zero (t : R) {x : A} {N : ℕ} (hx : x ^ N = 0) :
    qExponential t x = ∑ m ∈ Finset.range N, Ring.inverse
      (algebraMap R A (∏ j ∈ Finset.range m, ∑ l ∈ Finset.range (j + 1), t ^ l)) * x ^ m := by
  refine tsum_eq_sum fun m hm => ?_
  rw [pow_eq_zero_of_le (by simpa using hm) hx, mul_zero]

/-- The value at an element of square zero is `1 + x`. -/
theorem qExponential_of_sq_eq_zero (t : R) {x : A} (hx : x ^ 2 = 0) :
    qExponential t x = 1 + x := by
  rw [qExponential_of_pow_eq_zero t hx]
  simp [Finset.sum_range_succ]

/-- The value at an element of cube zero is `1 + x + x ^ 2 / (1 + t)`. -/
theorem qExponential_of_pow_three_eq_zero (t : R) {x : A} (hx : x ^ 3 = 0) :
    qExponential t x = 1 + x + Ring.inverse (algebraMap R A (1 + t)) * x ^ 2 := by
  rw [qExponential_of_pow_eq_zero t hx]
  simp [Finset.sum_range_succ, Finset.prod_range_succ]

/-- The functional equation: if `y x = t x y`, `x ^ 2 = y ^ 2 = 0` and `1 + t` is invertible,
then the value at `x + y` is the product of the values at `x` and at `y`, in this order. -/
theorem qExponential_add (t : R) {x y : A} (hxy : y * x = t • (x * y)) (hx : x ^ 2 = 0)
    (hy : y ^ 2 = 0) (ht : IsUnit (1 + t)) :
    qExponential t (x + y) = qExponential t x * qExponential t y := by
  have hx' : x * x = 0 := by rw [← sq, hx]
  have hy' : y * y = 0 := by rw [← sq, hy]
  have h2 : (x + y) ^ 2 = (1 + t) • (x * y) := by
    rw [sq, add_mul, mul_add, mul_add, hx', hy', hxy, add_smul, one_smul]
    abel
  have h3 : (x + y) ^ 3 = 0 := by
    have e : x * y * (x + y) = 0 := by
      rw [mul_add, mul_assoc x y y, hy', mul_zero, add_zero, mul_assoc, hxy, mul_smul_comm,
        ← mul_assoc, hx', zero_mul, smul_zero]
    rw [pow_succ, h2, smul_mul_assoc, e, smul_zero]
  obtain ⟨u, hu⟩ := ht
  rw [qExponential_of_pow_three_eq_zero t h3, qExponential_of_sq_eq_zero t hx,
    qExponential_of_sq_eq_zero t hy, h2, ← hu, Algebra.smul_def, ← mul_assoc,
    Ring.inverse_mul_cancel _ (u.isUnit.map _), one_mul]
  noncomm_ring

/-- The values at `x` with base `t` and at `-x` with base `t⁻¹` are inverse to each other, for
`x ^ 3 = 0`. -/
theorem qExponential_mul_qExponential_neg (t : Rˣ) {x : A} (hx : x ^ 3 = 0)
    (ht : IsUnit (1 + (t : R))) :
    qExponential (t : R) x * qExponential ((t⁻¹ : Rˣ) : R) (-x) = 1 := by
  have hxn : (-x) ^ 3 = 0 := by rw [Odd.neg_pow (by decide), hx, neg_zero]
  obtain ⟨u, hu⟩ := ht
  have h : (1 + ((t⁻¹ : Rˣ) : R)) = ((t⁻¹ * u : Rˣ) : R) := by
    rw [Units.val_mul, hu, mul_add, mul_one, Units.inv_mul, add_comm]
  have e : ∀ v : Rˣ, Ring.inverse (algebraMap R A v) = algebraMap R A ((v⁻¹ : Rˣ) : R) := fun v =>
    Ring.inverse_unit (Units.map (algebraMap R A).toMonoidHom v)
  have hsum : ((u⁻¹ : Rˣ) : R) + (((t⁻¹ * u)⁻¹ : Rˣ) : R) = 1 := by
    rw [mul_inv_rev, inv_inv, Units.val_mul, ← mul_one ((u⁻¹ : Rˣ) : R), mul_assoc, one_mul,
      ← mul_add, ← hu, Units.inv_mul]
  have h4 : x ^ 4 = 0 := pow_eq_zero_of_le (by norm_num) hx
  rw [qExponential_of_pow_three_eq_zero _ hx, qExponential_of_pow_three_eq_zero _ hxn, ← hu, h,
    e, e, neg_sq, ← Algebra.smul_def, ← Algebra.smul_def]
  set a : R := ((u⁻¹ : Rˣ) : R)
  set b : R := (((t⁻¹ * u)⁻¹ : Rˣ) : R)
  have hab : a • x ^ 2 + b • x ^ 2 = x ^ 2 := by rw [← add_smul, hsum, one_smul]
  simp only [add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, mul_neg, ← sq,
    ← pow_succ, ← pow_succ', hx, smul_zero, add_zero]
  rw [show ((x ^ 2) ^ 2 : A) = 0 by rw [← pow_mul, h4], smul_zero, add_zero]
  linear_combination (norm := abel) hab

end General

section Pointwise

variable {R : Type*} [CommRing R] {ι : Type*} {A : Type*} [Ring A] [Algebra R A]
  [TopologicalSpace A] [T2Space A]

/-- In a product of algebras the value at an element with nilpotent coordinates is given by the
finite sum in each coordinate, though the element need not be nilpotent. -/
theorem qExponential_apply (t : R) (x : ι → A) (N : ι → ℕ)
    (hx : ∀ i, x i ^ N i = 0) (i : ι) :
    qExponential t x i = ∑ m ∈ Finset.range (N i),
      Ring.inverse (algebraMap R (ι → A)
        (∏ j ∈ Finset.range m, ∑ l ∈ Finset.range (j + 1), t ^ l)) i * x i ^ m := by
  have h : ∀ i, Summable fun m : ℕ => (Ring.inverse (algebraMap R (ι → A)
      (∏ j ∈ Finset.range m, ∑ l ∈ Finset.range (j + 1), t ^ l)) * x ^ m) i := fun i =>
    summable_of_ne_finset_zero (s := Finset.range (N i)) fun m hm => by
      rw [Pi.mul_apply, Pi.pow_apply, pow_eq_zero_of_le (by simpa using hm) (hx i), mul_zero]
  rw [qExponential, tsum_apply (Pi.summable.2 h)]
  refine (tsum_eq_sum fun m hm => ?_).trans rfl
  rw [Pi.mul_apply, Pi.pow_apply, pow_eq_zero_of_le (by simpa using hm) (hx i), mul_zero]

end Pointwise

/-- At the integral base `2` the value at the nilpotent Jordan block of size three has the
entry `1/3` in the corner: `(2)_2! = 3` is inverted in the algebra. -/
theorem qExponential_jordanBlock :
    qExponential (2 : ℤ) (!![0, 1, 0; 0, 0, 1; 0, 0, 0] : Matrix (Fin 3) (Fin 3) ℚ) =
      !![1, 1, 1 / 3; 0, 1, 1; 0, 0, 1] := by
  have h : (!![0, 1, 0; 0, 0, 1; 0, 0, 0] : Matrix (Fin 3) (Fin 3) ℚ) ^ 3 = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [pow_succ]
  have e : Ring.inverse (algebraMap ℤ (Matrix (Fin 3) (Fin 3) ℚ) (1 + 2)) =
      algebraMap ℚ (Matrix (Fin 3) (Fin 3) ℚ) (1 / 3) := by
    have h3 : algebraMap ℤ (Matrix (Fin 3) (Fin 3) ℚ) (1 + 2) =
        algebraMap ℚ (Matrix (Fin 3) (Fin 3) ℚ) ((Units.mk0 3 (by norm_num) : ℚˣ) : ℚ) := by
      rw [Units.val_mk0, map_ofNat]; norm_num [map_ofNat]
    rw [h3]
    refine (Ring.inverse_unit (Units.map (algebraMap ℚ (Matrix (Fin 3) (Fin 3) ℚ)).toMonoidHom
      (Units.mk0 3 (by norm_num)))).trans ?_
    simp
  rw [qExponential_of_pow_three_eq_zero _ h, e]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pow_two, Matrix.algebraMap_eq_diagonal]

/-- At the base `1` the value is the exponential function of a real number. -/
theorem qExponential_one_real (x : ℝ) : qExponential (1 : ℝ) x = Real.exp x := by
  rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  refine tsum_congr fun m => ?_
  simp [Ring.inverse_eq_inv', ← Finset.prod_range_add_one_eq_factorial, div_eq_inv_mul]

/-- At the base `1/2` the numbers `(j)_t` stay below `2`, so the series at `3` has no sum and
the value is `0`: the series has a finite radius of convergence. -/
theorem qExponential_half_three : qExponential (1 / 2 : ℝ) (3 : ℝ) = 0 := by
  refine tsum_eq_zero_of_not_summable fun hs => ?_
  have h1 : ∀ j : ℕ, ∑ l ∈ Finset.range (j + 1), (1 / 2 : ℝ) ^ l ≤ 2 := fun j =>
    sum_geometric_two_le (j + 1)
  have h0 : ∀ j : ℕ, 0 < ∑ l ∈ Finset.range (j + 1), (1 / 2 : ℝ) ^ l := fun j =>
    Finset.sum_pos (fun l _ => by positivity) ⟨0, by simp⟩
  have h2 : ∀ m : ℕ, (1 : ℝ) ≤ Ring.inverse (algebraMap ℝ ℝ
      (∏ j ∈ Finset.range m, ∑ l ∈ Finset.range (j + 1), (1 / 2 : ℝ) ^ l)) * 3 ^ m := by
    intro m
    rw [Ring.inverse_eq_inv', Algebra.algebraMap_self, RingHom.id_apply, ← div_eq_inv_mul,
      one_le_div (Finset.prod_pos fun j _ => h0 j)]
    calc ∏ j ∈ Finset.range m, ∑ l ∈ Finset.range (j + 1), (1 / 2 : ℝ) ^ l
        ≤ ∏ _j ∈ Finset.range m, (3 : ℝ) :=
          Finset.prod_le_prod (fun j _ => (h0 j).le) fun j _ => (h1 j).trans (by norm_num)
      _ = 3 ^ m := by rw [Finset.prod_const, Finset.card_range]
  have h3 := hs.tendsto_atTop_zero.eventually (Iio_mem_nhds (show (0 : ℝ) < 1 by norm_num))
  obtain ⟨m, hm⟩ := h3.exists
  exact absurd (h2 m) (not_le.2 hm)

section Completion

open PowerSeries

open scoped PowerSeries.WithPiTopology

variable {K : Type*} [Field K] [TopologicalSpace K] [T2Space K]

/-- In the completion `K⟦X⟧` of `K[X]` the value at `X` has coefficient `1 / (m)_t!` in degree
`m`, whatever the Hausdorff topology of the field `K`. -/
theorem coeff_qExponential_X (t : K) (m : ℕ) :
    coeff m (qExponential t (X : K⟦X⟧)) =
      (∏ j ∈ Finset.range m, ∑ l ∈ Finset.range (j + 1), t ^ l)⁻¹ := by
  have e : ∀ n : ℕ, Ring.inverse (algebraMap K K⟦X⟧
      (∏ j ∈ Finset.range n, ∑ l ∈ Finset.range (j + 1), t ^ l)) * (X : K⟦X⟧) ^ n =
      monomial n (∏ j ∈ Finset.range n, ∑ l ∈ Finset.range (j + 1), t ^ l)⁻¹ := by
    intro n
    rw [PowerSeries.algebraMap_eq, Hadic.ringInverse_C, Ring.inverse_eq_inv',
      monomial_eq_C_mul_X_pow]
  have h := PowerSeries.hasSum_of_monomials_self
    (PowerSeries.mk fun n => (∏ j ∈ Finset.range n, ∑ l ∈ Finset.range (j + 1), t ^ l)⁻¹)
  simp only [coeff_mk] at h
  rw [qExponential, tsum_congr e, h.tsum_eq, coeff_mk]

/-- With an indeterminate `t` as base the coefficient of `X ^ 3` is `1 / ((1 + t)(1 + t + t²))`,
in the completion of `ℚ(t)[X]`. -/
theorem coeff_three_qExponential_X [TopologicalSpace (RatFunc ℚ)] [T2Space (RatFunc ℚ)] :
    coeff 3 (qExponential (RatFunc.X : RatFunc ℚ) (X : (RatFunc ℚ)⟦X⟧)) =
      ((1 + RatFunc.X) * (1 + RatFunc.X + RatFunc.X ^ 2))⁻¹ := by
  rw [coeff_qExponential_X]
  simp [Finset.prod_range_succ, Finset.sum_range_succ]

end Completion

section DividedPowers

open scoped TensorProduct

variable {R : Type*} [CommRing R] {A B : Type*} [Ring A] [Algebra R A] [Ring B] [Algebra R B]
  [TopologicalSpace (A ⊗[R] B)]

/-- For a unit `v` with invertible quantum factorials the value at `(v - v⁻¹) • a ⊗ b` with base
`v⁻²` is `∑ v^(m(m-1)) (v - v⁻¹)^m (m)_{v⁻²}! • a^(m) ⊗ b^(m)` in the divided powers
`a^(m) = a^m / [m]_v!`. -/
theorem qExponential_dividedPowers (v : Rˣ) (hv : ∀ m : ℕ, IsUnit (qFactorial v m)) (a : A)
    (b : B) :
    qExponential ((v ^ (-2 : ℤ) : Rˣ) : R) (((v : R) - ((v⁻¹ : Rˣ) : R)) • (a ⊗ₜ[R] b)) =
      ∑' m : ℕ,
        ((((v ^ (m * (m - 1)) : Rˣ)) : R) * ((v : R) - ((v⁻¹ : Rˣ) : R)) ^ m *
            ∏ j ∈ Finset.range m, ∑ l ∈ Finset.range (j + 1),
              ((v ^ (-2 : ℤ) : Rˣ) : R) ^ l) •
          ((Ring.inverse (qFactorial v m) • a ^ m) ⊗ₜ[R]
            (Ring.inverse (qFactorial v m) • b ^ m)) := by
  refine tsum_congr fun m => ?_
  obtain ⟨f, hf⟩ := hv m
  set P : R := ∏ j ∈ Finset.range m, ∑ l ∈ Finset.range (j + 1), ((v ^ (-2 : ℤ) : Rˣ) : R) ^ l
  have hfac : (f : R) = ((v ^ m.choose 2 : Rˣ) : R) * P := by
    rw [hf, qFactorial_eq_pow_choose_mul_prod]
  have hP : P = (((v ^ m.choose 2)⁻¹ * f : Rˣ) : R) := by
    rw [Units.val_mul, hfac, ← mul_assoc, Units.inv_mul, one_mul]
  have hm : m * (m - 1) = m.choose 2 + m.choose 2 := by
    have h2 : 2 ∣ m * (m - 1) := even_iff_two_dvd.1 (Nat.even_mul_pred_self m)
    rw [Nat.choose_two_right]
    omega
  have e : Ring.inverse (algebraMap R (A ⊗[R] B) P) =
      algebraMap R (A ⊗[R] B) ((((v ^ m.choose 2)⁻¹ * f)⁻¹ : Rˣ) : R) := by
    rw [hP]
    exact Ring.inverse_unit (Units.map (algebraMap R (A ⊗[R] B)).toMonoidHom _)
  rw [e, ← Algebra.smul_def, smul_pow, Algebra.TensorProduct.tmul_pow, ← hf, Ring.inverse_unit]
  simp only [TensorProduct.tmul_smul, ← TensorProduct.smul_tmul', smul_smul]
  congr 1
  rw [hP, hm, mul_inv_rev, inv_inv, pow_add, Units.val_mul, Units.val_mul, Units.val_mul]
  linear_combination (-(((v : R) - ((v⁻¹ : Rˣ) : R)) ^ m) * ((f⁻¹ : Rˣ) : R) *
      ((v ^ m.choose 2 : Rˣ) : R)) * (v ^ m.choose 2).mul_inv +
    (-(((v : R) - ((v⁻¹ : Rˣ) : R)) ^ m) * ((f⁻¹ : Rˣ) : R) * ((v ^ m.choose 2 : Rˣ) : R) *
      (((v ^ m.choose 2 : Rˣ) : R) * (((v ^ m.choose 2)⁻¹ : Rˣ) : R))) * f.mul_inv

end DividedPowers

section Hadic

open PowerSeries

variable (k : Type*) [CommRing k] {A : Type*} [Ring A] [Algebra k⟦X⟧ A]

/-- In the `h`-adic topology of a separated algebra over `k⟦X⟧` the value is `Hadic.qExp`. -/
theorem qExponential_eq_qExp [IsHausdorff (Ideal.span {(X : k⟦X⟧)}) A] (p : k⟦X⟧) (x : A) :
    letI := (Ideal.span {(X : k⟦X⟧)}).adicModuleTopology A
    qExponential p x = Hadic.qExp k p x := by
  let I : Ideal k⟦X⟧ := Ideal.span {X}
  let := I.adicModuleTopology A
  let f : ℕ → A := Hadic.qExpTerm k p x
  have hnhds : ∀ s : A, (nhds s).HasBasis (fun _ : ℕ => True)
      fun n => {z : A | ∃ y : A, s - z = (X ^ n : k⟦X⟧) • y} := by
    intro s
    let : TopologicalSpace k⟦X⟧ := I.adic_basis.topology
    have hB := (I.ringFilterBasis.moduleFilterBasis
      (I.adic_module_basis A)).toAddGroupFilterBasis.nhds_hasBasis s
    have hmem : ∀ (n : ℕ) (y : A),
        y ∈ (I ^ n • (⊤ : Submodule k⟦X⟧ A)) ↔ ∃ z : A, y = (X ^ n : k⟦X⟧) • z := fun n y => by
      rw [Ideal.span_singleton_pow, Submodule.ideal_span_singleton_smul,
        Submodule.mem_smul_pointwise_iff_exists]
      simp [eq_comm]
    refine hB.to_hasBasis ?_ ?_
    · rintro V hV
      obtain ⟨n, rfl⟩ := hV
      refine ⟨n, trivial, fun z ⟨y, hy⟩ => ⟨z - s, (hmem n _).2 ⟨-y, ?_⟩, add_sub_cancel s z⟩⟩
      rw [smul_neg, ← hy, neg_sub]
    · rintro n -
      refine ⟨_, ⟨n, rfl⟩, ?_⟩
      rintro z ⟨y, hy, rfl⟩
      obtain ⟨w, rfl⟩ := (hmem n y).1 hy
      exact ⟨-w, by rw [smul_neg, sub_add_cancel_left]⟩
  have hiff : ∀ s : A, HasSum f s ↔ Hadic.HasSum k f s := fun s => by
    rw [HasSum, (hnhds s).tendsto_right_iff]
    simp [SummationFilter.unconditional_filter, Filter.eventually_atTop, Hadic.HasSum]
  rw [show Hadic.qExp k p x = Hadic.tsum k f from ?_]
  · change ∑' m, f m = _
    by_cases h : ∃ s, Hadic.HasSum k f s
    · obtain ⟨s, hs⟩ := h
      rw [Hadic.tsum_eq_of_hasSum k hs]
      exact Hadic.HasSum.unique k ((hiff _).1 (((hiff s).2 hs).summable.hasSum)) hs
    · rw [not_exists] at h
      rw [Hadic.tsum_eq_zero_of_forall_not_hasSum k h,
        tsum_eq_zero_of_not_summable fun ⟨s, hs⟩ => h s ((hiff s).1 hs)]
  · unfold Hadic.qExp
    split_ifs with hfin
    · exact (Hadic.tsum_eq_of_hasSum k (Hadic.hasSum_finsum k hfin)).symm
    · rfl

end Hadic

end QExponentialSanity

end QuantumGroup
