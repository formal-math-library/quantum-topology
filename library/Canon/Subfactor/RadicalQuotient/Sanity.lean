/-
Tests of the C*-quotient by the radical of a linear form.
-/
import Canon.Subfactor.RadicalQuotient
import Canon.Lemmas.FurtherTheory.RadicalQuotient.BMW
import Canon.Lemmas.FurtherTheory.RadicalQuotient.Gns
import Canon.Lemmas.FurtherTheory.RadicalQuotient.Operators
import Mathlib.Algebra.DualNumber
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Analysis.PSeries

/-!
# Tests for the C*-quotient by the radical

* The Birman–Murakami–Wenzl algebras `C_n` at `q = exp (π i / ℓ)`, `r = q ^ (m - 1)`, with the
  adjoint `g ↦ g⁻¹`, `e ↦ e` and the Markov trace: they have such quotients, and in `C_2` the
  norm of `e` is the loop value.
* A positive trace on a finite-dimensional *-algebra always has a quotient, and the norm on the
  quotient is the same for every representation.
* `ℂ × ℂ`, pairs of matrices and the polynomials with the evaluation at zero are examples.
* Failing examples: the wrong kernel; an image not closed under adjoints; a form not positive; a
  form positive for another involution than the given one; a representation which is not a
  *-representation; a positive form whose radical is no two-sided ideal; an image of infinite
  dimension.
* The Hilbert space may have infinite dimension; a map `st` that is no involution is refused.
* Properties: the form is hermitian, faithful on the quotient and non-negative on the positive
  operators of the image, which is a closed *-subalgebra.
-/

noncomputable section

open scoped InnerProductSpace ComplexOrder ComplexConjugate

namespace Subfactor

namespace RadicalQuotientSanity

/-- The first coordinate, acting by scalars. -/
def firstCoordinate : ℂ × ℂ →ₐ[ℂ] (ℂ →L[ℂ] ℂ) :=
  (Algebra.ofId ℂ (ℂ →L[ℂ] ℂ)).comp (AlgHom.fst ℂ ℂ ℂ)

/-- The *-laws of a conjugate-linear involution given as a `StarRing`. -/
theorem star_laws {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A] :
    (∀ (c : ℂ) (a b : A), star (a + c • b) = star a + conj c • star b) ∧
      (∀ a b : A, star (a * b) = star b * star a) ∧ ∀ a : A, star (star a) = a :=
  ⟨fun c a b => by rw [star_add, star_smul]; rfl, star_mul, star_star⟩

/-- For a Mathlib *-algebra the notion is a *-representation with kernel the radical and an image
of finite dimension, together with a positive form. -/
theorem isRadicalCStarQuotient_star_iff {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A]
    [StarModule ℂ A] (f : A →ₗ[ℂ] ℂ) (π : A →ₐ[ℂ] (H →L[ℂ] H)) :
    IsRadicalCStarQuotient f star π ↔ ∃ φ : A →⋆ₐ[ℂ] (H →L[ℂ] H), φ.toAlgHom = π ∧
      (RingHom.ker π : Set A) = {a | ∀ b, f (a * b) = 0} ∧ FiniteDimensional ℂ π.range ∧
      ∀ a, 0 ≤ f (star a * a) := by
  refine ⟨fun h => ⟨⟨π, h.map_adjoint⟩, rfl, Set.ext fun a => h.ker_eq_radical a,
    h.finiteDimensional_range, fun a => Complex.nonneg_iff.2 ⟨(h.nonneg a).1, (h.nonneg a).2.symm⟩⟩,
    ?_⟩
  rintro ⟨φ, rfl, hker, hfin, hpos⟩
  exact ⟨star_laws.1, star_laws.2.1, star_laws.2.2,
    fun a => ⟨(Complex.nonneg_iff.1 (hpos a)).1, (Complex.nonneg_iff.1 (hpos a)).2.symm⟩,
    fun a => Set.ext_iff.1 hker a, map_star φ, hfin⟩

/-- Example: the quotient of `ℂ × ℂ` by the radical of the first coordinate. -/
theorem isRadicalCStarQuotient_fst :
    IsRadicalCStarQuotient (LinearMap.fst ℂ ℂ ℂ) star firstCoordinate := by
  refine ⟨star_laws.1, star_laws.2.1, star_laws.2.2, fun a => ?_, fun a => ⟨fun h b => ?_,
    fun h => ?_⟩, fun a => ?_, inferInstance⟩
  · simp [mul_self_nonneg, add_nonneg, mul_comm]
  · have h1 : a.1 = 0 := by simpa [firstCoordinate] using h
    simp [h1]
  · have h1 : a.1 = 0 := by simpa using h 1
    simp [firstCoordinate, h1]
  · simpa [firstCoordinate] using algebraMap_star_comm (A := ℂ →L[ℂ] ℂ) a.1

/-- Failing example: it is not the quotient by the radical of the second coordinate. -/
theorem not_isRadicalCStarQuotient_snd :
    ¬ IsRadicalCStarQuotient (LinearMap.snd ℂ ℂ ℂ) star firstCoordinate := fun h => by
  have h1 := (h.ker_eq_radical (0, 1)).1 (by simp [firstCoordinate]) 1
  simp at h1

/-- Failing example: the first coordinate kills more than the radical of `(a, b) ↦ a + b`, which
is zero. -/
theorem not_isRadicalCStarQuotient_add :
    ¬ IsRadicalCStarQuotient (LinearMap.fst ℂ ℂ ℂ + LinearMap.snd ℂ ℂ ℂ) star firstCoordinate :=
  fun h => by
  have h1 := (h.ker_eq_radical (0, 1)).1 (by simp [firstCoordinate]) 1
  simp at h1

/-- The plane. -/
abbrev Plane : Type := EuclideanSpace ℂ (Fin 2)

/-- The operators of the plane given by matrices. -/
def ofMatrix : Matrix (Fin 2) (Fin 2) ℂ →ₐ[ℂ] (Plane →L[ℂ] Plane) :=
  (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)).toAlgEquiv.toAlgHom

/-- The diagonal representation of `ℂ × ℂ` on the plane. -/
def diagonal : ℂ × ℂ →ₐ[ℂ] (Plane →L[ℂ] Plane) :=
  ofMatrix.comp ((Matrix.diagonalAlgHom ℂ).comp
    (AlgHom.pi (R := ℂ) (A := fun _ : Fin 2 => ℂ) ![AlgHom.fst ℂ ℂ ℂ, AlgHom.snd ℂ ℂ ℂ]))

/-- Failing example: a faithful representation is not the quotient by a radical which is not
zero. -/
theorem not_isRadicalCStarQuotient_diagonal :
    ¬ IsRadicalCStarQuotient (LinearMap.fst ℂ ℂ ℂ) star diagonal := fun h => by
  have h1 := (h.ker_eq_radical (0, 1)).2 fun b => by simp
  rw [diagonal, AlgHom.comp_apply, map_eq_zero_iff ofMatrix
    (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)).injective] at h1
  simpa using congrFun (congrFun h1 1) 1

/-- A nilpotent matrix. -/
def nilpotent : Matrix (Fin 2) (Fin 2) ℂ := Matrix.single 0 1 1

/-- The dual numbers on the plane. -/
def dualRep : DualNumber ℂ →ₐ[ℂ] (Plane →L[ℂ] Plane) :=
  ofMatrix.comp (DualNumber.lift ⟨(Algebra.ofId ℂ _, nilpotent),
    by simp [nilpotent], fun c => Algebra.commutes c nilpotent |>.symm⟩)

/-- Failing example: the dual numbers act faithfully with radical zero for the form `ε`, on a
finite-dimensional space, but their image is not closed under adjoints. -/
theorem not_isRadicalCStarQuotient_dualRep (st : DualNumber ℂ → DualNumber ℂ) :
    ¬ IsRadicalCStarQuotient (TrivSqZeroExt.sndHom ℂ ℂ) st dualRep := fun h => by
  obtain ⟨x, hx⟩ : ∃ x, dualRep x = star (dualRep DualNumber.eps) :=
    ⟨_, h.map_adjoint DualNumber.eps⟩
  change ofMatrix _ = star (ofMatrix _) at hx
  erw [DualNumber.lift_apply_eps] at hx
  rw [ofMatrix,
    show star ((Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)).toAlgEquiv.toAlgHom nilpotent) =
      (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)) (star nilpotent) from
      (map_star (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)) nilpotent).symm] at hx
  have h1 := congrFun (congrFun ((Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)).injective hx) 1) 0
  simp [DualNumber.lift, TrivSqZeroExt.liftEquiv, TrivSqZeroExt.lift, nilpotent,
    Matrix.algebraMap_eq_diagonal] at h1

/-- The sequence space `ℓ²`. -/
abbrev SequenceSpace : Type := lp (fun _ : ℕ => ℂ) 2

/-- The entries `1 / (n + 1)`. -/
def entry (n : ℕ) : ℂ := ((1 / (n + 1 : ℝ) : ℝ) : ℂ)

/-- The entries are at most one. -/
theorem norm_entry_le (n : ℕ) : ‖entry n‖ ≤ 1 := by
  rw [entry, Complex.norm_real, Real.norm_of_nonneg (by positivity), div_le_one (by positivity)]
  simp

/-- The diagonal operator with these entries. -/
def diagonalOperator : SequenceSpace →L[ℂ] SequenceSpace :=
  LinearMap.mkContinuous
    { toFun := fun x => ⟨fun n => entry n * x n, (lp.memℓp x).mono' fun n => by
        rw [norm_mul]
        exact mul_le_of_le_one_left (norm_nonneg _) (norm_entry_le n)⟩
      map_add' := fun x y => lp.ext (funext fun n => mul_add (entry n) (x n) (y n))
      map_smul' := fun c x => by ext n; simp [mul_left_comm] }
    1 fun x => by
      rw [one_mul]
      refine lp.norm_mono (by norm_num) fun n => ?_
      show ‖entry n * x n‖ ≤ ‖x n‖
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (norm_entry_le n)

/-- The value of the operator. -/
@[simp] theorem diagonalOperator_apply (x : SequenceSpace) (n : ℕ) :
    diagonalOperator x n = entry n * x n :=
  rfl

/-- It is self-adjoint. -/
theorem isSelfAdjoint_diagonalOperator : IsSelfAdjoint diagonalOperator := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro x y
  simp only [ContinuousLinearMap.coe_coe, lp.inner_eq_tsum, diagonalOperator_apply]
  refine tsum_congr fun n => ?_
  simp [entry, mul_left_comm, mul_assoc]

/-- The polynomials in the diagonal operator. -/
def polynomialRep : Polynomial ℂ →ₐ[ℂ] (SequenceSpace →L[ℂ] SequenceSpace) :=
  Polynomial.aeval diagonalOperator

/-- A polynomial in the operator acts by its values at the entries. -/
theorem polynomialRep_apply (p : Polynomial ℂ) (x : SequenceSpace) (n : ℕ) :
    polynomialRep p x n = p.eval (entry n) * x n := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [map_add, hp, hq, add_mul]
  | monomial k c =>
    have hk : ∀ k : ℕ, (diagonalOperator ^ k) x n = entry n ^ k * x n := fun k => by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ']
        show diagonalOperator ((diagonalOperator ^ k) x) n = _
        rw [diagonalOperator_apply, ih, pow_succ', mul_assoc]
    rw [polynomialRep, Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc,
      one_mul, Polynomial.eval_monomial, mul_assoc, ← hk k]
    rfl

/-- The weight sequence `1 / (n + 1)`, a vector without a zero entry. -/
def weight : SequenceSpace :=
  ⟨entry, memℓp_gen (by
    have h : Summable fun n : ℕ => (1 / (n + 1 : ℝ)) ^ 2 := by
      have := (Real.summable_one_div_nat_pow (p := 2)).2 one_lt_two
      simpa [Function.comp_def, div_pow] using this.comp_injective Nat.succ_injective
    refine h.congr fun n => ?_
    rw [entry, Complex.norm_real, Real.norm_of_nonneg (by positivity), ENNReal.toReal_ofNat,
      Real.rpow_two])⟩

/-- No entry is zero, and different indices have different entries. -/
theorem entry_ne_zero_injective : (∀ n, entry n ≠ 0) ∧ Function.Injective entry := by
  refine ⟨fun n => ?_, fun a b h => ?_⟩
  · simp only [entry, ne_eq, Complex.ofReal_eq_zero]
    positivity
  · simpa [entry] using h

/-- The vector form of the weight. -/
def weightForm : Polynomial ℂ →ₗ[ℂ] ℂ :=
  (innerSL ℂ weight).toLinearMap.comp
    ((ContinuousLinearMap.apply ℂ SequenceSpace weight).toLinearMap.comp polynomialRep.toLinearMap)

/-- A polynomial killing the weight is zero. -/
theorem eq_zero_of_apply_weight {p : Polynomial ℂ} (h : polynomialRep p weight = 0) : p = 0 := by
  refine Polynomial.eq_zero_of_infinite_isRoot p
    ((Set.infinite_range_of_injective entry_ne_zero_injective.2).mono ?_)
  rintro _ ⟨n, rfl⟩
  have h1 := congrArg (fun y : SequenceSpace => y n) h
  simp only [polynomialRep_apply, lp.coeFn_zero, Pi.zero_apply, mul_eq_zero] at h1
  exact h1.resolve_right (entry_ne_zero_injective.1 n)

/-- The adjoint of a polynomial in the operator is the polynomial with conjugate coefficients. -/
theorem star_polynomialRep (p : Polynomial ℂ) :
    star (polynomialRep p) = polynomialRep (p.map (starRingEnd ℂ)) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [map_add, hp, hq]
  | monomial k c =>
    simp [polynomialRep, Polynomial.aeval_monomial, star_pow,
      isSelfAdjoint_diagonalOperator.star_eq, ← algebraMap_star_comm, Algebra.commutes]

/-- The conjugation of coefficients, the involution of the polynomials. -/
def polynomialStar (p : Polynomial ℂ) : Polynomial ℂ := p.map (starRingEnd ℂ)

/-- It is a conjugate-linear anti-multiplicative involution. -/
theorem polynomialStar_laws :
    (∀ (c : ℂ) a b, polynomialStar (a + c • b) = polynomialStar a + conj c • polynomialStar b) ∧
      (∀ a b, polynomialStar (a * b) = polynomialStar b * polynomialStar a) ∧
      ∀ a, polynomialStar (polynomialStar a) = a := by
  refine ⟨fun c a b => by simp [polynomialStar, Polynomial.smul_eq_C_mul],
    fun a b => by simp [polynomialStar, mul_comm], fun a => ?_⟩
  ext n
  simp [polynomialStar]

/-- The weight form is a squared norm at squares. -/
theorem weightForm_star_mul (a : Polynomial ℂ) :
    weightForm (polynomialStar a * a) = ⟪polynomialRep a weight, polynomialRep a weight⟫_ℂ := by
  simp only [weightForm, LinearMap.coe_comp, Function.comp_apply, ContinuousLinearMap.coe_coe,
    AlgHom.toLinearMap_apply, map_mul, ContinuousLinearMap.apply_apply, innerSL_apply_apply,
    polynomialStar, ← star_polynomialRep]
  rw [show (star (polynomialRep a) * polynomialRep a) weight =
      star (polynomialRep a) (polynomialRep a weight) from rfl,
    ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]

/-- Failing example: the polynomials in the diagonal operator, with conjugation of coefficients,
have a positive form and a *-representation with the right kernel, but the image has infinite
dimension. -/
theorem not_isRadicalCStarQuotient_polynomialRep :
    (∀ a, 0 ≤ (weightForm (polynomialStar a * a)).re ∧
        (weightForm (polynomialStar a * a)).im = 0) ∧
      (∀ a, polynomialRep a = 0 ↔ ∀ b, weightForm (a * b) = 0) ∧
      (∀ a, polynomialRep (polynomialStar a) = star (polynomialRep a)) ∧
      ¬ IsRadicalCStarQuotient weightForm polynomialStar polynomialRep := by
  refine ⟨fun a => ?_, fun a => ⟨fun h b => by simp [weightForm, map_mul, h], fun h => ?_⟩,
    fun a => (star_polynomialRep a).symm, fun h => ?_⟩
  · rw [weightForm_star_mul]
    exact ⟨inner_self_nonneg (𝕜 := ℂ), inner_self_im (𝕜 := ℂ) _⟩
  · have h1 : ⟪polynomialRep a weight, polynomialRep a weight⟫_ℂ = 0 := by
      rw [← weightForm_star_mul, mul_comm]
      exact h _
    rw [eq_zero_of_apply_weight (inner_self_eq_zero.1 h1), map_zero]
  · have : FiniteDimensional ℂ polynomialRep.range := h.finiteDimensional_range
    have hinj : Function.Injective polynomialRep := (injective_iff_map_eq_zero _).2
      fun p hp => eq_zero_of_apply_weight (by rw [hp]; rfl)
    exact Polynomial.not_finite (R := ℂ)
      (Module.Finite.equiv (AlgEquiv.ofInjective polynomialRep hinj).toLinearEquiv.symm)

/-- Example: the polynomials, an algebra of infinite dimension, with conjugation of coefficients
and the evaluation at zero; the quotient is `ℂ`. -/
theorem isRadicalCStarQuotient_evalZero :
    ¬ FiniteDimensional ℂ (Polynomial ℂ) ∧
      IsRadicalCStarQuotient (Polynomial.aeval (0 : ℂ)).toLinearMap polynomialStar
        ((Algebra.ofId ℂ (ℂ →L[ℂ] ℂ)).comp (Polynomial.aeval (0 : ℂ))) := by
  refine ⟨Polynomial.not_finite, polynomialStar_laws.1, polynomialStar_laws.2.1,
    polynomialStar_laws.2.2, fun a => ?_, fun a => ⟨fun h b => ?_, fun h => ?_⟩, fun a => ?_,
    inferInstance⟩
  · simp [polynomialStar, mul_comm, mul_self_nonneg, add_nonneg]
  · have h1 : Polynomial.aeval (0 : ℂ) a = 0 :=
      (algebraMap ℂ (ℂ →L[ℂ] ℂ)).injective (h.trans (map_zero _).symm)
    rw [AlgHom.toLinearMap_apply, map_mul, h1, zero_mul]
  · have h1 : Polynomial.aeval (0 : ℂ) a = 0 := by
      have := h 1
      rwa [AlgHom.toLinearMap_apply, mul_one] at this
    rw [AlgHom.comp_apply, h1, map_zero]
  · simp [polynomialStar, ← algebraMap_star_comm]

/-- The form `(x, y) ↦ trace x` on pairs of matrices. -/
def firstTrace : Matrix (Fin 2) (Fin 2) ℂ × Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] ℂ :=
  (Matrix.traceLinearMap (Fin 2) ℂ ℂ).comp (LinearMap.fst ℂ _ _)

/-- Pairs of matrices acting on the plane by the first one. -/
def firstMatrix : Matrix (Fin 2) (Fin 2) ℂ × Matrix (Fin 2) (Fin 2) ℂ →ₐ[ℂ] (Plane →L[ℂ] Plane) :=
  ofMatrix.comp (AlgHom.fst ℂ _ _)

/-- Example: for pairs of matrices with conjugate transposition and the trace of the first one,
the quotient is the full matrix algebra on the plane, with the trace positive and faithful on
it. -/
theorem isRadicalCStarQuotient_firstTrace :
    IsRadicalCStarQuotient firstTrace star firstMatrix := by
  let e := Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)
  refine ⟨star_laws.1, star_laws.2.1, star_laws.2.2, fun a => ?_, fun a => ⟨fun h b => ?_,
    fun h => ?_⟩, fun a => map_star e a.1, inferInstance⟩
  · simp only [firstTrace, LinearMap.comp_apply, LinearMap.fst_apply, Prod.fst_mul,
      Prod.fst_star, Matrix.traceLinearMap_apply]
    simp [Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two, mul_comm]
    nlinarith [mul_self_nonneg (a.1 0 0).re, mul_self_nonneg (a.1 0 0).im,
      mul_self_nonneg (a.1 0 1).re, mul_self_nonneg (a.1 0 1).im,
      mul_self_nonneg (a.1 1 0).re, mul_self_nonneg (a.1 1 0).im,
      mul_self_nonneg (a.1 1 1).re, mul_self_nonneg (a.1 1 1).im]
  · have h1 : a.1 = 0 := e.injective (h.trans (map_zero e).symm)
    simp [firstTrace, h1]
  · have h1 : (a.1 * star a.1).trace = 0 := h (star a.1, 0)
    rw [Matrix.star_eq_conjTranspose, Matrix.trace_mul_conjTranspose_self_eq_zero_iff] at h1
    simp [firstMatrix, h1]

/-- A similarity of the plane which is not unitary. -/
def similarity : Matrix (Fin 2) (Fin 2) ℂ →ₐ[ℂ] (Plane →L[ℂ] Plane) :=
  ofMatrix.comp (AlgHom.ofLinearMap
    { toFun := fun x => Matrix.diagonal ![1, 2] * x * Matrix.diagonal ![1, 1 / 2]
      map_add' := fun x y => by simp [mul_add, add_mul]
      map_smul' := fun c x => by simp }
    (by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Matrix.diagonal])
    (fun x y => by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal] <;> ring))

/-- Failing example: conjugation by a matrix which is not unitary has the right kernel and an
image closed under adjoints, and the trace is positive, but conjugate transposition does not go
to the adjoint. -/
theorem not_isRadicalCStarQuotient_similarity :
    (∀ a, similarity a = 0 ↔ ∀ b, Matrix.traceLinearMap (Fin 2) ℂ ℂ (a * b) = 0) ∧
      (∀ a, star (similarity a) ∈ similarity.range) ∧
      ¬ IsRadicalCStarQuotient (Matrix.traceLinearMap (Fin 2) ℂ ℂ) star similarity := by
  let e := Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)
  have happ : ∀ x, similarity x =
      e (Matrix.diagonal ![1, 2] * x * Matrix.diagonal ![1, 1 / 2]) := fun x => rfl
  refine ⟨fun a => ⟨fun h b => ?_, fun h => ?_⟩, fun a => ?_, fun h => ?_⟩
  · have h1 := e.injective ((happ a).symm.trans (h.trans (map_zero e).symm))
    have h2 : a = 0 := by
      ext i j
      have := congrFun (congrFun h1 i) j
      fin_cases i <;> fin_cases j <;> simpa [Matrix.mul_apply, Matrix.diagonal] using this
    simp [h2]
  · have h1 : (a * star a).trace = 0 := h (star a)
    rw [Matrix.star_eq_conjTranspose, Matrix.trace_mul_conjTranspose_self_eq_zero_iff] at h1
    simp [h1]
  · refine ⟨Matrix.diagonal ![1, 1 / 2] *
      star (Matrix.diagonal ![1, 2] * a * Matrix.diagonal ![1, 1 / 2]) *
      Matrix.diagonal ![1, 2], ?_⟩
    show similarity _ = _
    rw [happ, happ, ← map_star]
    refine congrArg e ?_
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal, map_ofNat] <;> ring
  · have h1 := h.map_adjoint (Matrix.single 0 1 1)
    rw [happ, happ, ← map_star] at h1
    have h2 := congrFun (congrFun (e.injective h1) 1) 0
    simp [Matrix.mul_apply, Matrix.diagonal] at h2
    norm_num at h2

/-- Failing example: the vector state of the first basis vector is positive on the matrices, but
its radical is no two-sided ideal, so that no representation realises the quotient. -/
theorem not_isRadicalCStarQuotient_vectorState :
    (∀ a : Matrix (Fin 2) (Fin 2) ℂ, 0 ≤ ((star a * a) 0 0).re ∧ ((star a * a) 0 0).im = 0) ∧
      ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
        (π : Matrix (Fin 2) (Fin 2) ℂ →ₐ[ℂ] (H →L[ℂ] H)),
        ¬ IsRadicalCStarQuotient (Matrix.entryLinearMap ℂ ℂ (0 : Fin 2) (0 : Fin 2)) star π := by
  refine ⟨fun a => ?_, fun H _ _ _ π h => ?_⟩
  · simp [Matrix.mul_apply, Fin.sum_univ_two, mul_comm]
    nlinarith [mul_self_nonneg (a 0 0).re, mul_self_nonneg (a 0 0).im,
      mul_self_nonneg (a 1 0).re, mul_self_nonneg (a 1 0).im]
  · have h1 : π (Matrix.single 1 0 1) = 0 :=
      (h.ker_eq_radical _).2 fun b => by simp [Matrix.mul_apply, Matrix.single]
    have h2 : π (Matrix.single 0 1 1 * Matrix.single 1 0 1) = 0 := by
      rw [map_mul, h1, mul_zero]
    have h3 := (h.ker_eq_radical _).1 h2 1
    simp at h3

/-- Failing example: for `(a, b) ↦ a - b` the diagonal representation has the radical as kernel
and a finite-dimensional image closed under adjoints, but the form is not positive on it. -/
theorem not_isRadicalCStarQuotient_difference :
    (∀ a, diagonal a = 0 ↔ ∀ b, (LinearMap.fst ℂ ℂ ℂ - LinearMap.snd ℂ ℂ ℂ) (a * b) = 0) ∧
      (∀ a, diagonal (star a) = star (diagonal a)) ∧ FiniteDimensional ℂ diagonal.range ∧
      ¬ IsRadicalCStarQuotient (LinearMap.fst ℂ ℂ ℂ - LinearMap.snd ℂ ℂ ℂ) star diagonal := by
  have hdiag : ∀ a : ℂ × ℂ, diagonal a = ofMatrix (Matrix.diagonal ![a.1, a.2]) := fun a => by
    simp only [diagonal, AlgHom.comp_apply]
    congr 1
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.diagonal]
  have hinj : ∀ a : ℂ × ℂ, diagonal a = 0 → a = 0 := fun a h => by
    rw [hdiag, map_eq_zero_iff ofMatrix
      (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)).injective] at h
    exact Prod.ext (by simpa using congrFun (congrFun h 0) 0)
      (by simpa using congrFun (congrFun h 1) 1)
  have hstar : ∀ a : ℂ × ℂ, diagonal (star a) = star (diagonal a) := fun a => by
    rw [hdiag, hdiag, show star (ofMatrix (Matrix.diagonal ![a.1, a.2])) =
      ofMatrix (star (Matrix.diagonal ![a.1, a.2])) from
        (map_star (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)) _).symm]
    congr 1
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.diagonal]
  refine ⟨fun a => ⟨fun h b => by simp [hinj a h], fun h => ?_⟩, hstar,
    inferInstance, fun h => ?_⟩
  · have h1 : a = 0 := Prod.ext (by simpa using h (1, 0)) (by simpa using h (0, 1))
    simp [h1]
  · have h1 := (h.nonneg (0, 1)).1
    simp at h1
    norm_num at h1

/-- The involution exchanging the two coordinates, besides conjugating them. -/
def swapStar (a : ℂ × ℂ) : ℂ × ℂ := (star a.2, star a.1)

/-- Failing example: the sum of the coordinates is positive for the conjugation, for which the
diagonal representation realises the quotient, but not for the exchange of coordinates, for
which no representation does: positivity refers to the involution of the algebra. -/
theorem not_isRadicalCStarQuotient_swapStar :
    IsRadicalCStarQuotient (LinearMap.fst ℂ ℂ ℂ + LinearMap.snd ℂ ℂ ℂ) star diagonal ∧
      (∀ (c : ℂ) a b, swapStar (a + c • b) = swapStar a + conj c • swapStar b) ∧
      (∀ a b, swapStar (a * b) = swapStar b * swapStar a) ∧
      (∀ a, swapStar (swapStar a) = a) ∧
      ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
        (π : ℂ × ℂ →ₐ[ℂ] (H →L[ℂ] H)),
        ¬ IsRadicalCStarQuotient (LinearMap.fst ℂ ℂ ℂ + LinearMap.snd ℂ ℂ ℂ) swapStar π := by
  let e := Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)
  have hdiag : ∀ a : ℂ × ℂ, diagonal a = e (Matrix.diagonal ![a.1, a.2]) := fun a => by
    simp only [diagonal, AlgHom.comp_apply]
    show e _ = _
    congr 1
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.diagonal]
  refine ⟨⟨star_laws.1, star_laws.2.1, star_laws.2.2, fun a => ?_,
    fun a => ⟨fun h b => ?_, fun h => ?_⟩, fun a => ?_, inferInstance⟩,
    fun c a b => by simp [swapStar], fun a b => by simp [swapStar, mul_comm],
    fun a => by simp [swapStar], fun H _ _ _ π h => ?_⟩
  · simp [mul_comm]
    nlinarith [mul_self_nonneg a.1.re, mul_self_nonneg a.1.im, mul_self_nonneg a.2.re,
      mul_self_nonneg a.2.im]
  · have h1 := e.injective ((hdiag a).symm.trans (h.trans (map_zero e).symm))
    have ha : a = 0 := Prod.ext (by simpa using congrFun (congrFun h1 0) 0)
      (by simpa using congrFun (congrFun h1 1) 1)
    simp [ha]
  · have ha : a = 0 := Prod.ext (by simpa using h (1, 0)) (by simpa using h (0, 1))
    simp [ha]
  · rw [hdiag, hdiag, ← map_star]
    refine congrArg e ?_
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.diagonal]
  · have h1 := (h.nonneg (1, -1)).1
    norm_num [swapStar] at h1

/-- The conjugation on the first coordinate only. -/
def halfStar (a : ℂ × ℂ) : ℂ × ℂ := (star a.1, a.2)

/-- Failing example: conjugation of the first coordinate alone is additive, multiplicative and
involutive, and the first coordinate is positive and takes it to the adjoint, but it is linear on
the radical: it makes no *-algebra. -/
theorem not_isRadicalCStarQuotient_halfStar :
    (∀ a, halfStar (halfStar a) = a) ∧
      (∀ a, firstCoordinate (halfStar a) = star (firstCoordinate a)) ∧
      ¬ IsRadicalCStarQuotient (LinearMap.fst ℂ ℂ ℂ) halfStar firstCoordinate := by
  refine ⟨fun a => by simp [halfStar],
    fun a => by simpa [firstCoordinate, halfStar] using algebraMap_star_comm (A := ℂ →L[ℂ] ℂ) a.1,
    fun h => ?_⟩
  have h1 := congrArg (fun x : ℂ × ℂ => x.2.im) (h.st_add_smul Complex.I 0 (0, 1))
  simp [halfStar] at h1
  norm_num at h1

/-- Conjugate transposition of the first matrix, conjugation of the entries of the second. -/
def halfTranspose (a : Matrix (Fin 2) (Fin 2) ℂ × Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ × Matrix (Fin 2) (Fin 2) ℂ :=
  (star a.1, a.2.map (starRingEnd ℂ))

/-- Failing example: without transposing the second matrix the map is involutive and goes to the
adjoint, but keeps the order of products on the radical: it makes no *-algebra. -/
theorem not_isRadicalCStarQuotient_halfTranspose :
    (∀ a, halfTranspose (halfTranspose a) = a) ∧
      (∀ a, firstMatrix (halfTranspose a) = star (firstMatrix a)) ∧
      ¬ IsRadicalCStarQuotient firstTrace halfTranspose firstMatrix := by
  refine ⟨fun a => ?_, fun a => map_star (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)) a.1,
    fun h => ?_⟩
  · simp only [halfTranspose, star_star]
    exact Prod.ext rfl (by ext i j; simp)
  · have h1 := congrArg Prod.snd (h.st_mul (0, Matrix.single 0 1 1) (0, Matrix.single 1 0 1))
    simpa [halfTranspose, Matrix.mul_apply, Matrix.single] using congrFun (congrFun h1 0) 0

/-- The scalars of the first coordinate on the sequence space: the Hilbert space may have infinite
dimension, only the image is of finite dimension. -/
theorem isRadicalCStarQuotient_scalarSequence :
    IsRadicalCStarQuotient (LinearMap.fst ℂ ℂ ℂ) star
      ((Algebra.ofId ℂ (SequenceSpace →L[ℂ] SequenceSpace)).comp (AlgHom.fst ℂ ℂ ℂ)) := by
  have hinj : Function.Injective (algebraMap ℂ (SequenceSpace →L[ℂ] SequenceSpace)) := by
    intro a b h
    have h1 := congrArg (fun T : SequenceSpace →L[ℂ] SequenceSpace => T weight 0) h
    simp [Algebra.algebraMap_eq_smul_one, weight, entry] at h1
    exact h1
  refine ⟨star_laws.1, star_laws.2.1, star_laws.2.2, fun a => ?_, fun a => ⟨fun h b => ?_,
    fun h => ?_⟩, fun a => ?_, ?_⟩
  · simp [mul_self_nonneg, add_nonneg, mul_comm]
  · have h1 : a.1 = 0 := hinj (by simpa using h)
    simp [h1]
  · have h1 : a.1 = 0 := by simpa using h 1
    simp [h1]
  · simpa using algebraMap_star_comm (A := SequenceSpace →L[ℂ] SequenceSpace) a.1
  · exact Module.Finite.of_surjective
      (AlgHom.rangeRestrict ((Algebra.ofId ℂ (SequenceSpace →L[ℂ] SequenceSpace)).comp
        (AlgHom.fst ℂ ℂ ℂ))).toLinearMap (AlgHom.rangeRestrict_surjective _)

/-- A map with both coordinates the conjugate of the first: conjugate-linear, antimultiplicative
and taken to the adjoint, but no involution. -/
def collapseStar (a : ℂ × ℂ) : ℂ × ℂ := (star a.1, star a.1)

/-- An adjoint map which is not of square the identity is refused. -/
theorem not_isRadicalCStarQuotient_collapseStar :
    (∀ (c : ℂ) a b, collapseStar (a + c • b) = collapseStar a + conj c • collapseStar b) ∧
    (∀ a b, collapseStar (a * b) = collapseStar b * collapseStar a) ∧
    (∀ a, 0 ≤ ((collapseStar a * a).1).re ∧ ((collapseStar a * a).1).im = 0) ∧
    (∀ a, firstCoordinate (collapseStar a) = star (firstCoordinate a)) ∧
    ¬ IsRadicalCStarQuotient (LinearMap.fst ℂ ℂ ℂ) collapseStar firstCoordinate := by
  refine ⟨fun c a b => by simp [collapseStar], fun a b => by simp [collapseStar, mul_comm],
    fun a => by simp [collapseStar, mul_self_nonneg, add_nonneg, mul_comm],
    fun a => by
      simpa [firstCoordinate, collapseStar] using algebraMap_star_comm (A := ℂ →L[ℂ] ℂ) a.1,
    fun h => ?_⟩
  have h1 := congrArg Prod.snd (h.st_st (0, 1))
  simp [collapseStar] at h1

section Properties

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {A : Type*} [Ring A] [Algebra ℂ A] {f : A →ₗ[ℂ] ℂ} {st : A → A} {π : A →ₐ[ℂ] (H →L[ℂ] H)}

/-- Property: the form is hermitian for the involution. -/
theorem form_hermitian (h : IsRadicalCStarQuotient f st π) (a : A) :
    f (st a) = conj (f a) :=
  FurtherTheory.RadicalQuotient.map_st h.st_add_smul h.st_mul h.st_st h.nonneg a

/-- Property: the form descends to the quotient. -/
theorem form_descends (h : IsRadicalCStarQuotient f st π) {a b : A} (hab : π a = π b) :
    f a = f b := by
  rw [← sub_eq_zero, ← map_sub]
  exact FurtherTheory.RadicalQuotient.form_eq_zero h (by rw [map_sub, hab, sub_self])

/-- Property: the form is faithful on the quotient. -/
theorem form_faithful (h : IsRadicalCStarQuotient f st π) (a : A) :
    f (st a * a) = 0 ↔ π a = 0 :=
  (FurtherTheory.RadicalQuotient.eq_zero_iff_null h a).symm

/-- Property: the radical is the same on either side and stable under the involution, without a
trace property. -/
theorem radical_two_sided_stable (h : IsRadicalCStarQuotient f st π) (a : A) :
    (π a = 0 ↔ ∀ b, f (b * a) = 0) ∧
      ((∀ b, f (a * b) = 0) ↔ ∀ b, f (st a * b) = 0) := by
  refine ⟨FurtherTheory.RadicalQuotient.eq_zero_iff_right h a, ?_⟩
  rw [← h.ker_eq_radical, ← h.ker_eq_radical, h.map_adjoint, star_eq_zero]

/-- Property: the image is a closed *-subalgebra of the operators, the C*-identity holds for the
involution of the algebra, and the quotient of the algebra by the radical has finite dimension. -/
theorem quotient_cstarAlgebra (h : IsRadicalCStarQuotient f st π) :
    (∃ S : StarSubalgebra ℂ (H →L[ℂ] H),
        (S : Set (H →L[ℂ] H)) = Set.range π ∧ IsClosed (S : Set (H →L[ℂ] H))) ∧
      (∀ a, ‖π (st a * a)‖ = ‖π a‖ * ‖π a‖) ∧
      FiniteDimensional ℂ (A ⧸ LinearMap.ker π.toLinearMap) := by
  have : FiniteDimensional ℂ (LinearMap.range π.toLinearMap) := h.finiteDimensional_range
  exact ⟨FurtherTheory.RadicalQuotient.exists_starSubalgebra h,
    fun a => by rw [map_mul, h.map_adjoint, CStarRing.norm_star_mul_self],
    Module.Finite.equiv π.toLinearMap.quotKerEquivRange.symm⟩

/-- Property: the form is positive on the C*-algebra of the image, for the order of operators. -/
theorem form_nonneg_of_positive_operator (h : IsRadicalCStarQuotient f st π) {a : A}
    (ha : 0 ≤ π a) : 0 ≤ f a := by
  obtain ⟨hre, him⟩ := FurtherTheory.RadicalQuotient.form_nonneg_of_nonneg h ha
  exact Complex.nonneg_iff.2 ⟨hre, him.symm⟩

/-- Property: the norm of the quotient does not depend on the representation. -/
theorem norm_unique (h : IsRadicalCStarQuotient f st π) {H' : Type*} [NormedAddCommGroup H']
    [InnerProductSpace ℂ H'] [CompleteSpace H'] {π' : A →ₐ[ℂ] (H' →L[ℂ] H')}
    (h' : IsRadicalCStarQuotient f st π') (a : A) : ‖π a‖ = ‖π' a‖ :=
  FurtherTheory.RadicalQuotient.norm_eq h h' a

/-- A positive trace on a finite-dimensional *-algebra has a C*-quotient by its radical. -/
theorem exists_of_positive_trace {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A]
    [StarModule ℂ A] [FiniteDimensional ℂ A] (f : A →ₗ[ℂ] ℂ)
    (hpos : ∀ a, 0 ≤ f (star a * a)) (htr : ∀ a b, f (a * b) = f (b * a)) :
    ∃ (k : ℕ) (π : A →ₐ[ℂ] (EuclideanSpace ℂ (Fin k) →L[ℂ] EuclideanSpace ℂ (Fin k))),
      IsRadicalCStarQuotient f star π :=
  FurtherTheory.RadicalQuotient.exists_of_trace star_laws.1 star_laws.2.1 star_laws.2.2
    (fun a => ⟨(Complex.nonneg_iff.1 (hpos a)).1, (Complex.nonneg_iff.1 (hpos a)).2.symm⟩) htr

end Properties

section BMW

open BWMAlgebra

attribute [local instance 2000] InnerProductSpace.toInner

variable {r q : ℂˣ}

/-- Example: Wenzl's algebras of types B and D.  For `m ≥ 3`, `ℓ ≥ m + 1`, `q = exp (π i / ℓ)`
and `r = q ^ (m - 1)` every `C_n(r, q)`, with `g ↦ g⁻¹`, `e ↦ e`, has a C*-quotient by the radical
of the Markov trace, and in the quotient of `C_2` the norm of `e` is the loop value, which is
greater than one. -/
theorem isRadicalCStarQuotient_bmw {m ℓ : ℕ} (hm : 3 ≤ m) (hl : m + 1 ≤ ℓ)
    (hq : (q : ℂ) = Complex.exp ((Real.pi / ℓ : ℝ) * Complex.I))
    (hr : (r : ℂ) = (q : ℂ) ^ (m - 1)) :
    ∃ (tr : ∀ n : ℕ, BWMAlgebra ℂ r (loopValue (r : ℂ) q) ((q : ℂ)⁻¹ - q) n →ₗ[ℂ] ℂ)
      (st : ∀ n : ℕ, BWMAlgebra ℂ r (loopValue (r : ℂ) q) ((q : ℂ)⁻¹ - q) n →
        BWMAlgebra ℂ r (loopValue (r : ℂ) q) ((q : ℂ)⁻¹ - q) n),
      IsMarkovTrace r q tr ∧ (∀ n, IsUnitaryAdjoint r q n (st n)) ∧
      ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
        (π : ∀ n : ℕ, BWMAlgebra ℂ r (loopValue (r : ℂ) q) ((q : ℂ)⁻¹ - q) n →ₐ[ℂ] (H →L[ℂ] H)),
        (∀ n, IsRadicalCStarQuotient (tr n) (st n) (π n)) ∧
          ∃ x : ℝ, 1 < x ∧ loopValue (r : ℂ) q = x ∧
            ‖π 2 (e r (loopValue (r : ℂ) q) ((q : ℂ)⁻¹ - q) ⟨0, Nat.one_pos⟩)‖ = x := by
  obtain ⟨tr, st, htr, hst, H, _, _, _, π, hπ⟩ :=
    FurtherTheory.RadicalQuotient.exists_bmw_orthogonal hm hl hq hr
  obtain ⟨-, x, hx1, hx⟩ := FurtherTheory.RadicalQuotient.exists_loopValue_eq hm hl hq hr
  refine ⟨tr, st, htr, hst, H, inferInstance, inferInstance, inferInstance, π, hπ, x, hx1, hx, ?_⟩
  set P := π 2 (e r (loopValue (r : ℂ) q) ((q : ℂ)⁻¹ - q) ⟨0, Nat.one_pos⟩) with hP
  have hP0 : P ≠ 0 := fun h0 => by
    have h1 := (((hπ 2).ker_eq_radical _).1 h0) 1
    rw [mul_one, htr.map_e, hx, one_div, inv_eq_zero, Complex.ofReal_eq_zero] at h1
    linarith
  have hPs : star P = P := by rw [hP, ← (hπ 2).map_adjoint, (hst 2).map_e]
  have hPP : P * P = (x : ℂ) • P := by
    rw [hP, ← map_mul, (relations r _ _).e_mul_e, map_smul]
    exact congrArg (fun z => z • _) hx
  have h := CStarRing.norm_star_mul_self (x := P)
  rw [hPs, hPP, norm_smul, Complex.norm_real, Real.norm_of_nonneg (by linarith)] at h
  exact (mul_right_cancel₀ (norm_ne_zero_iff.2 hP0) h).symm

end BMW

end RadicalQuotientSanity

end Subfactor

end
