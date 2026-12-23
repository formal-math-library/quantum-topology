/-
Tests for the commutative R-matrix of the quantum loop algebra.
-/
import Canon.Lemmas.QuantumGroup.CartanExamples
import Canon.Lemmas.QuantumGroup.GTL.Tensor.Descend
import Canon.Lemmas.QuantumGroup.GTL.Tensor.LoopStep
import Canon.Lemmas.QuantumGroup.QuantumAffine.CommutativeRMatrixEquation
import Canon.Lemmas.QuantumGroup.QuantumAffine.EvalRMatrixSlTwo
import Canon.Lemmas.QuantumGroup.QuantumAffine.EvalStepSlTwo
import Canon.Lemmas.QuantumGroup.QuantumAffine.Presentation
import Canon.Lemmas.QuantumGroup.TCartanInverse
import Canon.Lemmas.QuantumInvariant.WeightForm
import Canon.QuantumGroup.QuantumAffine.CommutativeRMatrix

/-!
# Tests for `QuantumGroup.QuantumAffine.IsCommutativeRMatrix`

* `isCommutativeRMatrix_eval_spinOne`: for `q = 2`, `(l, c) = (2, 1)` and the evaluation modules
  of spin `1/2` and `1` of quantum affine `sl(2)` the R-matrix is an explicit rational function,
  on the two highest weight vectors `(1/2) (1 - 4 ζ) / (1 - ζ)`
  (`entry_top_top`).
* `not_isCommutativeRMatrix_eval_spinOne_one`: the identity is not that R-matrix.
* `logStepCoeff_apply`, `stepOperator_top_top`: the operator `A(ζ)` of these modules, on the two
  highest weight vectors `(1 - 64 ζ) (1 - ζ) / ((1 - 16 ζ) (1 - 4 ζ))`.
* `logRMatrixCoeff_four`: the inverse `(4, T^2 + T⁻²)` gives the same exponent as `(2, 1)`.
* `isCommutativeRMatrix_trivial`, `not_isCommutativeRMatrix_trivial_two`: on trivial modules it is
  the identity and not twice the identity.
* `not_isCommutativeRMatrix_trivial_zero`: `ħ` has to give `q`.
* `not_isCommutativeRMatrix_trivial_one`: `q = 1` is outside the domain.
* `not_isCommutativeRMatrix_trivial_three`: `(l, c)` has to invert the `T`-Cartan matrix.
* `not_isCommutativeRMatrix_infinite`, `not_isCommutativeRMatrix_sign`: the modules have to be
  finite-dimensional and of type `1`.
* `logRMatrixCoeff_commutator`: the commutator of the exponent with `1 ⊗ x^+_{k,r}`, for every
  Cartan datum.
* `stepOperator_trivial`: on trivial modules `A(ζ) = 1`.
* `not_isCommutativeRMatrix_trivial_jump`: the expansion at `0` alone does not suffice.
* `eventually_apply_eq`: two commutative R-matrices agree near `0` on weight vectors.
* `eventuallyEq_codiscrete`, `isCommutativeRMatrix_of_isTCartanInverse`: two R-matrices agree off
  a discrete set, and the pair `(l, c)` does not matter (`logRMatrixCoeff_eq`, `weightForm_eq`,
  `formalRMatrixCoeff_eq`).
* `weightForm_simpleRoot_left`, `weightForm_eq_cartanDatum_weightForm`: the form is the invariant
  form, `(α_k, ν) = d_k ν_k`.
* `tendsto_intertwining`: at `ζ = 0` the flip after `R` intertwines the coproducts of `x^+_k`,
  which fixes the sign in `q^(-Ω)`; `tendsto_apply_top`: the value `1/2` of the example.
* `pow_smul_formalRMatrixCoeff`, `eventually_eq_prod_stepOperator`: the formal equation and the
  finite products of the operators `A`.
* `eventually_apply_top`, `eventually_commute`: the pole and the commuting values of the example.
-/

noncomputable section

open Filter Topology TensorProduct

namespace QuantumGroup.QuantumAffine

open EvalTensor EvalRMatrix

/-- Property (uniqueness). Near `0` the values on weight vectors are determined. -/
theorem eventually_apply_eq {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I} {q : ℂˣ}
    {V : Type*} [AddCommGroup V] [Module ℂ V] [Module (QuantumAffine C q) V]
    [IsScalarTower ℂ (QuantumAffine C q) V]
    {W : Type*} [AddCommGroup W] [Module ℂ W] [Module (QuantumAffine C q) W]
    [IsScalarTower ℂ (QuantumAffine C q) W] {ħ : ℂ} {l : ℕ}
    {c : I → I → LaurentPolynomial ℤ} {R R' : ℂ → Module.End ℂ (V ⊗[ℂ] W)}
    (hR : IsCommutativeRMatrix C q ħ l c R) (hR' : IsCommutativeRMatrix C q ħ l c R')
    (μ ν : I → ℤ) (v : V) (hv : v ∈ weightSpace C q V μ) (w : W)
    (hw : w ∈ weightSpace C q W ν) (φ : Module.Dual ℂ (V ⊗[ℂ] W)) :
    ∀ᶠ ζ in 𝓝[≠] (0 : ℂ), φ (R ζ (v ⊗ₜ w)) = φ (R' ζ (v ⊗ₜ w)) := by
  filter_upwards [hR.hasSum_expansion μ ν v hv w hw φ, hR'.hasSum_expansion μ ν v hv w hw φ]
    with ζ h h' using h.unique h'

section General

variable {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I} {q : ℂˣ}

/-- At a number `y` the matrix `c(y)` times `(y^b - y^(-b))` is the scalar `y^l - y^(-l)`. -/
theorem sum_eval_mul_sub {l : ℕ} {c : I → I → LaurentPolynomial ℤ} (hc : C.IsTCartanInverse l c)
    {y : ℂ} (hy : y ≠ 0) (i k : I) :
    ∑ j, (∑ r ∈ (c i j).coeff.support, ((c i j).coeff r : ℂ) * y ^ r) *
        (y ^ C.pairing j k - y ^ (-C.pairing j k)) =
      if i = k then y ^ (l : ℤ) - y ^ (-(l : ℤ)) else 0 := by
  rw [← hc.sum_sub (fun n : ℤ => y ^ n) i k]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [zsmul_eq_mul, zpow_add₀ hy, zpow_sub₀ hy, zpow_neg]
  ring

/-- `c(y) / (y^l - y^(-l))` does not depend on the pair inverting the `T`-Cartan matrix. -/
theorem eval_div_eq {l l' : ℕ} {c c' : I → I → LaurentPolynomial ℤ}
    (hc : C.IsTCartanInverse l c) (hc' : C.IsTCartanInverse l' c') {y : ℂ} (hy : y ≠ 0)
    (hl : y ^ (l : ℤ) - y ^ (-(l : ℤ)) ≠ 0) (hl' : y ^ (l' : ℤ) - y ^ (-(l' : ℤ)) ≠ 0) (i j : I) :
    (∑ r ∈ (c i j).coeff.support, ((c i j).coeff r : ℂ) * y ^ r) /
        (y ^ (l : ℤ) - y ^ (-(l : ℤ))) =
      (∑ r ∈ (c' i j).coeff.support, ((c' i j).coeff r : ℂ) * y ^ r) /
        (y ^ (l' : ℤ) - y ^ (-(l' : ℤ))) := by
  set N : Matrix I I ℂ := Matrix.of fun j k => y ^ C.pairing j k - y ^ (-C.pairing j k)
  have key : ∀ {n : ℕ} {e : I → I → LaurentPolynomial ℤ}, C.IsTCartanInverse n e →
      y ^ (n : ℤ) - y ^ (-(n : ℤ)) ≠ 0 →
        (Matrix.of fun a b => (∑ r ∈ (e a b).coeff.support, ((e a b).coeff r : ℂ) * y ^ r) /
          (y ^ (n : ℤ) - y ^ (-(n : ℤ)))) * N = 1 := fun {n e} he hn => by
    ext a k
    simp only [N, Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply, div_mul_eq_mul_div,
      ← Finset.sum_div, sum_eval_mul_sub he hy a k]
    split_ifs
    exacts [div_self hn, zero_div _]
  exact congrFun₂ ((Matrix.inv_eq_left_inv (key hc hl)).symm.trans
    (Matrix.inv_eq_left_inv (key hc' hl'))) i j

variable (V : Type*) [AddCommGroup V] [Module ℂ V] [Module (QuantumAffine C q) V]
  [IsScalarTower ℂ (QuantumAffine C q) V]
  (W : Type*) [AddCommGroup W] [Module ℂ W] [Module (QuantumAffine C q) W]
  [IsScalarTower ℂ (QuantumAffine C q) W]

/-- Property. Off the unit circle all pairs inverting the `T`-Cartan matrix give the same
exponent. -/
theorem logRMatrixCoeff_eq (hq : ‖(q : ℂ)‖ ≠ 1) {l l' : ℕ}
    {c c' : I → I → LaurentPolynomial ℤ} (hc : C.IsTCartanInverse l c)
    (hc' : C.IsTCartanInverse l' c') (m : ℕ) :
    logRMatrixCoeff C q V W l c m = logRMatrixCoeff C q V W l' c' m := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp [logRMatrixCoeff]
  set y : ℂ := (q : ℂ) ^ (m : ℤ)
  have hy : y ≠ 0 := zpow_ne_zero _ q.ne_zero
  have hne : ∀ n : ℕ, 0 < n → y ^ (n : ℤ) - y ^ (-(n : ℤ)) ≠ 0 := fun n hn h => by
    refine pow_two_mul_pow_ne_one (q := q) hq hn hm ?_
    have h2 : y ^ (n : ℤ) * y ^ (n : ℤ) = 1 := by
      nth_rw 2 [sub_eq_zero.1 h]
      rw [← zpow_add₀ hy, add_neg_cancel, zpow_zero]
    rw [← h2]
    simp only [y, zpow_natCast, ← pow_mul, ← pow_add]
    congr 1
    ring
  have e : ∀ z : ℤ, (q : ℂ) ^ ((m : ℤ) * z) = y ^ z := fun z => zpow_mul _ _ _
  simp only [logRMatrixCoeff, dif_neg hm, Nat.cast_mul, neg_mul_eq_mul_neg, e]
  refine congrArg Neg.neg (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_)
  rw [mul_div_assoc, eval_div_eq hc hc' hy (hne l hc.1) (hne l' hc'.1), ← mul_div_assoc]

/-- Property (commutation with `1 ⊗ x^+_{k,r}`). The exponent turns `h_{j,-m}` into the dual of
`h_{k,m}`: its commutator with `1 ⊗ x^+_{k,r}` is
`-(q_k - q_k⁻¹) h_{k,m} ⊗ x^+_{k,r-m}`, whatever the Cartan datum is. -/
theorem logRMatrixCoeff_commutator (hW : ∀ w : W, cHalf C q 1 • w = w) (hq : ‖(q : ℂ)‖ ≠ 1) {l : ℕ}
    {c : I → I → LaurentPolynomial ℤ} (hc : C.IsTCartanInverse l c) {m : ℕ} (hm : (m : ℤ) ≠ 0)
    (k₀ : I) (r : ℤ) (v : V) (w : W) :
    logRMatrixCoeff C q V W l c m (v ⊗ₜ (x C q 1 k₀ r • w)) -
        TensorProduct.map LinearMap.id (Algebra.lsmul ℂ ℂ W (x C q 1 k₀ r))
          (logRMatrixCoeff C q V W l c m (v ⊗ₜ w)) =
      -((qPow C q k₀ : ℂ) - ((qPow C q k₀)⁻¹ : ℂˣ)) •
        ((h C q k₀ ⟨m, hm⟩ • v) ⊗ₜ (x C q 1 k₀ (r - m) • w)) := by
  have hm' : m ≠ 0 := by exact_mod_cast hm
  set y : ℂ := (q : ℂ) ^ (m : ℤ) with hy
  have hy0 : y ≠ 0 := zpow_ne_zero _ q.ne_zero
  have hl : y ^ (l : ℤ) - y ^ (-(l : ℤ)) ≠ 0 := fun h => by
    refine pow_two_mul_pow_ne_one (q := q) hq hc.1 hm' ?_
    have h2 : y ^ (l : ℤ) * y ^ (l : ℤ) = 1 := by
      nth_rw 2 [sub_eq_zero.1 h]
      rw [← zpow_add₀ hy0, add_neg_cancel, zpow_zero]
    rw [← h2]
    simp only [y, zpow_natCast, ← pow_mul, ← pow_add]
    congr 1
    ring
  -- the commutator of `h_{j,-m}` with `x^+_{k,r}`
  have hx : ∀ j, h C q j ⟨-m, neg_ne_zero.2 hm⟩ • x C q 1 k₀ r • w -
      x C q 1 k₀ r • h C q j ⟨-m, neg_ne_zero.2 hm⟩ • w =
      (((m : ℂ))⁻¹ * qInt (qPow C q j) ((m : ℤ) * C.cartan j k₀)) • x C q 1 k₀ (r - m) • w := by
    intro j
    have h1 := congrArg (· • w) (mk_eq_of_rel (C := C) (q := q)
      (.inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inl
        ⟨1, j, k₀, ⟨-m, neg_ne_zero.2 hm⟩, r, rfl, rfl⟩))
    simp only [map_sub, map_mul, map_smul, sub_smul, mul_smul, smul_assoc, ← cHalfPow.eq_1,
      cHalfPow_smul hW] at h1
    refine h1.trans ?_
    rw [neg_mul, qInt_neg]
    push_cast
    simp only [one_smul, inv_neg, neg_smul, smul_neg, neg_neg, mul_smul]
    rw [show -(m : ℤ) + r = r - m by ring]
    rfl
  simp only [logRMatrixCoeff, dif_neg hm', LinearMap.neg_apply, LinearMap.sum_apply,
    LinearMap.smul_apply, TensorProduct.map_tmul, map_neg, map_sum, map_smul, Algebra.lsmul_coe,
    LinearMap.id_coe, id_eq]
  rw [neg_sub_neg, ← neg_sub, ← Finset.sum_sub_distrib, neg_smul]
  congr 1
  -- the coefficients of the commutator
  have hA : ∀ j, ((qPow C q j : ℂ) - ((qPow C q j)⁻¹ : ℂˣ)) *
      qInt (qPow C q j) ((m : ℤ) * C.cartan j k₀) =
      y ^ C.pairing j k₀ - y ^ (-C.pairing j k₀) := fun j => by
    rw [sub_inv_mul_qInt, qPow, CartanDatum.pairing, hy]
    simp only [Units.val_zpow_eq_zpow_val, ← zpow_natCast, ← zpow_mul]
    ring_nf
  have hsum : ∀ i, ∑ j, ((m : ℂ) * ((qPow C q i : ℂ) - ((qPow C q i)⁻¹ : ℂˣ)) *
      ((qPow C q j : ℂ) - ((qPow C q j)⁻¹ : ℂˣ)) *
      (∑ r ∈ (c i j).coeff.support, ((c i j).coeff r : ℂ) * (q : ℂ) ^ ((m : ℤ) * r)) /
      ((q : ℂ) ^ ((m * l : ℕ) : ℤ) - (q : ℂ) ^ (-((m * l : ℕ) : ℤ)))) *
      ((m : ℂ)⁻¹ * qInt (qPow C q j) ((m : ℤ) * C.cartan j k₀)) =
      if i = k₀ then (qPow C q i : ℂ) - ((qPow C q i)⁻¹ : ℂˣ) else 0 := fun i => by
    have h1 := sum_eval_mul_sub hc hy0 i k₀
    have e : ∀ z : ℤ, (q : ℂ) ^ ((m : ℤ) * z) = y ^ z := fun z => zpow_mul _ _ _
    have hm1 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hm'
    simp only [← hA, Nat.cast_mul, neg_mul_eq_mul_neg, e] at h1 ⊢
    rw [← mul_right_inj' hl, Finset.mul_sum]
    refine (Finset.sum_congr rfl fun j _ => ?_).trans ((Finset.mul_sum ..).symm.trans
      ((congrArg (((qPow C q i : ℂ) - ((qPow C q i)⁻¹ : ℂˣ)) * ·) h1).trans ?_))
    · field_simp
    · split_ifs <;> ring
  simp only [← Finset.sum_sub_distrib, ← smul_sub]
  refine (Finset.sum_congr rfl fun i _ => (Finset.sum_congr rfl fun j _ => ?_).trans
    ((Finset.sum_smul (s := Finset.univ)
      (x := (h C q i ⟨m, hm⟩ • v) ⊗ₜ[ℂ] (x C q 1 k₀ (r - m) • w))).symm.trans
        (congrArg (· • _) (hsum i)))).trans ?_
  · rw [← TensorProduct.tmul_sub, hx, TensorProduct.tmul_smul, smul_smul]
  · simp

omit [AddCommGroup V] in
/-- `c(1) / l` is the inverse of the symmetrised Cartan matrix `(d_i a_ij)`. -/
theorem eval_one_mul_pairing {l : ℕ} {c : I → I → LaurentPolynomial ℤ}
    (hc : C.IsTCartanInverse l c) :
    (Matrix.of fun i j => (∑ r ∈ (c i j).coeff.support, ((c i j).coeff r : ℂ)) / l) *
      (Matrix.of fun j k => (C.pairing j k : ℂ)) = 1 := by
  ext i k
  have h := hc.sum_sub (fun n : ℤ => (n : ℂ)) i k
  simp only [zsmul_eq_mul, Int.cast_add, Int.cast_sub, Int.cast_neg, Int.cast_natCast] at h
  simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply, div_mul_eq_mul_div,
    ← Finset.sum_div, div_eq_iff (Nat.cast_ne_zero.2 hc.1.ne' : (l : ℂ) ≠ 0)]
  refine mul_left_cancel₀ (two_ne_zero (α := ℂ)) ?_
  split_ifs at h ⊢ <;>
  · simp only [Finset.mul_sum, Finset.sum_mul]
    refine (Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun r _ => ?_).trans (h.trans ?_)
    · ring
    · ring

/-- Property. The form does not depend on the pair. -/
theorem weightForm_eq {l l' : ℕ} {c c' : I → I → LaurentPolynomial ℤ}
    (hc : C.IsTCartanInverse l c) (hc' : C.IsTCartanInverse l' c') (μ ν : I → ℤ) :
    weightForm C l c μ ν = weightForm C l' c' μ ν := by
  have h := congrFun₂ ((Matrix.inv_eq_left_inv (eval_one_mul_pairing hc)).symm.trans
    (Matrix.inv_eq_left_inv (eval_one_mul_pairing hc')))
  simp only [Matrix.of_apply] at h
  simp only [weightForm, h]

/-- Property. The coefficients of the formal R-matrix do not depend on the pair. -/
theorem formalRMatrixCoeff_eq (hq : ‖(q : ℂ)‖ ≠ 1) {ħ : ℂ}
    (hħ : (q : ℂ) = Complex.exp (Real.pi * Complex.I * ħ)) {l l' : ℕ}
    {c c' : I → I → LaurentPolynomial ℤ} (hc : C.IsTCartanInverse l c)
    (hc' : C.IsTCartanInverse l' c') (μ ν : I → ℤ) (n : ℕ) :
    formalRMatrixCoeff C q V W hħ hc μ ν n = formalRMatrixCoeff C q V W hħ hc' μ ν n := by
  simp only [formalRMatrixCoeff, weightForm_eq hc hc' μ ν,
    funext (logRMatrixCoeff_eq V W hq hc hc')]

/-- The form of a simple root and a weight: `(α_k, ν) = d_k ν_k`. -/
theorem weightForm_simpleRoot_left {l : ℕ} {c : I → I → LaurentPolynomial ℤ}
    (hc : C.IsTCartanInverse l c) (k : I) (ν : I → ℤ) :
    weightForm C l c (fun i => C.cartan i k) ν = (C.d k : ℂ) * ν k := by
  have h := mul_eq_one_comm.1 (eval_one_mul_pairing hc)
  have hcol : ∀ j, ∑ i, (C.pairing k i : ℂ) *
      ((∑ r ∈ (c i j).coeff.support, ((c i j).coeff r : ℂ)) / l) = if k = j then 1 else 0 :=
    fun j => by simpa [Matrix.mul_apply, Matrix.one_apply] using congrFun₂ h k j
  rw [weightForm, Finset.sum_comm]
  refine (Finset.sum_congr rfl (g := fun j => (if k = j then (1 : ℂ) else 0) *
    ((C.d j : ℂ) * ν j)) fun j _ => ?_).trans (by simp)
  rw [← hcol, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [show C.pairing k i = (C.d i : ℤ) * C.cartan i k from C.symm k i]
  push_cast
  ring

/-- The form is symmetric. -/
theorem weightForm_comm {l : ℕ} {c : I → I → LaurentPolynomial ℤ}
    (hc : C.IsTCartanInverse l c) (μ ν : I → ℤ) : weightForm C l c μ ν = weightForm C l c ν μ := by
  rw [weightForm, weightForm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [hc.symm j i]
  ring

/-- Property (link). When a symmetrizer is `1` the form is `CartanDatum.weightForm`. -/
theorem weightForm_eq_cartanDatum_weightForm {l : ℕ} {c : I → I → LaurentPolynomial ℤ}
    (hc : C.IsTCartanInverse l c) (hd : ∃ i, C.d i = 1) (μ ν : I → ℤ) :
    weightForm C l c μ ν = (C.weightForm μ ν : ℂ) := by
  set A : Matrix I I ℂ := C.cartan.map (Int.castRingHom ℂ)
  set M : Matrix I I ℂ :=
    Matrix.of fun i j => (∑ r ∈ (c i j).coeff.support, ((c i j).coeff r : ℂ)) / l
  set D : Matrix I I ℂ := Matrix.diagonal fun i => (C.d i : ℂ)
  have hDA : Matrix.of (fun j k => (C.pairing j k : ℂ)) = D * A := by
    ext j k
    simp [D, A, CartanDatum.pairing]
  have h1 : M * D * A = 1 := by rw [mul_assoc, ← hDA]; exact eval_one_mul_pairing hc
  have h2 : A.det • (M * D) = A.adjugate := by
    rw [← mul_one (M * D), ← Matrix.mul_smul, ← Matrix.mul_adjugate, ← mul_assoc, h1, one_mul]
  have hA : A.det ≠ 0 := fun h0 => by
    have := congrArg Matrix.det h1
    rw [Matrix.det_mul, h0, mul_zero, Matrix.det_one] at this
    exact zero_ne_one this
  have hdet : A.det = (C.index : ℂ) :=
    ((Int.castRingHom ℂ).map_det C.cartan).symm
  have hadj : A.adjugate = C.cartan.adjugate.map (Int.castRingHom ℂ) :=
    ((Int.castRingHom ℂ).map_adjugate C.cartan).symm
  rw [C.weightForm_eq_div hd, Rat.cast_div, Rat.cast_intCast, Rat.cast_intCast,
    eq_div_iff (hdet ▸ hA), weightForm, Finset.sum_mul, CartanDatum.scaledWeightForm]
  simp only [dotProduct, Matrix.mulVec, Matrix.diagonal_mul, Finset.mul_sum, Finset.sum_mul,
    Int.cast_sum, Int.cast_mul, Int.cast_natCast]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have h3 := congrFun₂ h2 i j
  simp only [hdet, hadj, Matrix.smul_apply, D, M, Matrix.mul_diagonal, Matrix.of_apply,
    Matrix.map_apply, Int.coe_castRingHom, smul_eq_mul] at h3
  rw [← h3]
  ring

variable {V W}
variable {ħ : ℂ} {l : ℕ} {c : I → I → LaurentPolynomial ℤ} {R : ℂ → Module.End ℂ (V ⊗[ℂ] W)}

/-- Property (uniqueness). Two commutative R-matrices agree outside a discrete set. -/
theorem eventuallyEq_codiscrete {R' : ℂ → Module.End ℂ (V ⊗[ℂ] W)}
    (hR : IsCommutativeRMatrix C q ħ l c R) (hR' : IsCommutativeRMatrix C q ħ l c R') :
    R =ᶠ[codiscrete ℂ] R' := by
  obtain ⟨hV, hW⟩ := hR.finiteDimensional
  let S : Submodule ℂ (V ⊗[ℂ] W) :=
    { carrier := {t | ∀ φ : Module.Dual ℂ (V ⊗[ℂ] W),
        ∀ᶠ ζ in 𝓝[≠] (0 : ℂ), φ (R ζ t) = φ (R' ζ t)}
      add_mem' := fun {a b} ha hb φ => ((ha φ).and (hb φ)).mono fun ζ h => by simp [h.1, h.2]
      zero_mem' := fun φ => Eventually.of_forall fun ζ => by simp
      smul_mem' := fun r t ht φ => (ht φ).mono fun ζ h => by simp [h] }
  have hS : ∀ t, t ∈ S := mem_of_tmul_weightSpace_mem hR.isTypeOne.1 hR.isTypeOne.2 S
    fun μ ν v hv w hw φ => eventually_apply_eq hR hR' μ ν v hv w hw φ
  set b := Module.finBasis ℂ (V ⊗[ℂ] W)
  filter_upwards [eventually_all.2 fun i => eventually_all.2 fun j =>
    GTL.eventuallyEq_codiscrete_of_meromorphicOn (hR.meromorphic (b.coord i) (b j))
      (hR'.meromorphic (b.coord i) (b j)) (hS (b j) (b.coord i))] with ζ hζ
  exact b.ext fun j => b.ext_elem fun i => hζ i j

/-- Property (choice of the pair). Any other pair inverting the `T`-Cartan matrix has the same
R-matrices. -/
theorem isCommutativeRMatrix_of_isTCartanInverse (hR : IsCommutativeRMatrix C q ħ l c R)
    {l' : ℕ} {c' : I → I → LaurentPolynomial ℤ} (hc' : C.IsTCartanInverse l' c') :
    IsCommutativeRMatrix C q ħ l' c' R := by
  obtain ⟨hV, hW⟩ := hR.finiteDimensional
  have hexp := fun μ ν v hv w hw φ => hR.hasSum_expansion μ ν v hv w hw φ
  simp only [formalRMatrixCoeff_eq V W hR.norm_ne_one hR.q_eq hR.isTCartanInverse hc'] at hexp
  exact ⟨hR.q_eq, hR.norm_ne_one, hR.finiteDimensional, hR.isTypeOne, hc', hR.meromorphic,
    eventually_eq_step_of_expansion hR.isTypeOne.1 hR.isTypeOne.2 hR.norm_ne_one hc'.1
      hR.meromorphic fun μ ν v hv w hw φ => by
        simpa [formalRMatrixCoeff] using hexp μ ν v hv w hw φ, hexp⟩

/-- Property (products of the operators `A`). `R` at `q^(2lN) ζ` is the product of the `A` at
`q^(2ln) ζ`, `n < N`, times `R ζ`, as in the product formula of the source. -/
theorem eventually_eq_prod_stepOperator (hR : IsCommutativeRMatrix C q ħ l c R) (N : ℕ) :
    ∀ᶠ ζ in codiscrete ℂ, R (((q : ℂ) ^ (2 * l)) ^ N * ζ) =
      ((List.range N).map fun n =>
        stepOperator C q V W l c (((q : ℂ) ^ (2 * l)) ^ n * ζ)).reverse.prod * R ζ := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hmul : Tendsto (fun ζ => ((q : ℂ) ^ (2 * l)) ^ N * ζ) (codiscrete ℂ) (codiscrete ℂ) :=
      GTL.tendsto_codiscrete_of_hasDerivAt (fun ζ => (hasDerivAt_id' ζ).const_mul _)
        fun _ => by simp
    filter_upwards [ih, hmul.eventually hR.eq_step] with ζ h₁ h₂
    rw [pow_succ', mul_assoc, h₂, h₁, List.range_succ, List.map_append, List.reverse_append,
      List.map_singleton, List.reverse_singleton, List.singleton_append, List.prod_cons,
      mul_assoc]

/-- Property (the sign at `0`). As `ζ → 0` the R-matrix takes `x^+_k ⊗ 1 + k_k ⊗ x^+_k` to
`x^+_k ⊗ k_k⁻¹ + 1 ⊗ x^+_k`, the limits at `0` of the two coproducts of `x^+_k`: with `q^Ω` in
place of `q^(-Ω)` the flip after `R` would be no morphism. -/
theorem tendsto_intertwining (hR : IsCommutativeRMatrix C q ħ l c R) (k₀ : I) (r : ℤ)
    {μ ν : I → ℤ} {v : V} (hv : v ∈ weightSpace C q V μ) {w : W} (hw : w ∈ weightSpace C q W ν)
    (φ : Module.Dual ℂ (V ⊗[ℂ] W)) :
    Tendsto (fun ζ => φ (R ζ ((x C q 1 k₀ r • v) ⊗ₜ w + (k C q 1 k₀ • v) ⊗ₜ (x C q 1 k₀ r • w))))
      (𝓝[≠] 0) (𝓝 (Complex.exp (-(Real.pi * Complex.I * ħ) * weightForm C l c μ ν) *
        φ ((x C q 1 k₀ r • v) ⊗ₜ (k C q (-1) k₀ • w) + v ⊗ₜ (x C q 1 k₀ r • w)))) := by
  have hxv : x C q 1 k₀ r • v ∈ weightSpace C q V (μ + fun i => C.cartan i k₀) := fun i => by
    rw [smul_smul, k_mul_x, smul_assoc, mul_smul, hv i, smul_comm, smul_smul, ← Units.val_mul,
      ← zpow_add, Units.val_one, one_mul, Pi.add_apply, add_comm]
    exact smul_comm _ _ _
  have hxw : x C q 1 k₀ r • w ∈ weightSpace C q W (ν + fun i => C.cartan i k₀) := fun i => by
    rw [smul_smul, k_mul_x, smul_assoc, mul_smul, hw i, smul_comm, smul_smul, ← Units.val_mul,
      ← zpow_add, Units.val_one, one_mul, Pi.add_apply, add_comm]
    exact smul_comm _ _ _
  have hkw : k C q (-1) k₀ • w = ((qPow C q k₀ ^ (-ν k₀) : ℂˣ) : ℂ) • w := by
    have h := congrArg (fun a => a • w) (k_mul_k_neg (C := C) (q := q) (-1) k₀)
    simp only [neg_neg, mul_smul, one_smul, hw k₀] at h
    conv_rhs => rw [← h, smul_comm, smul_smul, mul_comm, ← Units.val_mul, ← zpow_add]
    rw [add_neg_cancel, zpow_zero, Units.val_one, one_smul]
  have hqp : ∀ n : ℤ, ((qPow C q k₀ ^ n : ℂˣ) : ℂ) =
      Complex.exp (Real.pi * Complex.I * ħ * ((C.d k₀ : ℂ) * n)) := fun n => by
    rw [qPow, Units.val_zpow_eq_zpow_val, Units.val_pow_eq_pow_val, hR.q_eq, ← Complex.exp_nat_mul,
      ← Complex.exp_int_mul]
    ring_nf
  have hlin : ∀ μ' μ'' ν', weightForm C l c (μ' + μ'') ν' =
      weightForm C l c μ' ν' + weightForm C l c μ'' ν' := fun μ' μ'' ν' => by
    simp [weightForm, mul_add, add_mul, Finset.sum_add_distrib]
  have hl : weightForm C l c (μ + fun i => C.cartan i k₀) ν =
      weightForm C l c μ ν + (C.d k₀ : ℂ) * ν k₀ := by
    rw [hlin, weightForm_simpleRoot_left hR.isTCartanInverse]
  have hr : weightForm C l c μ (ν + fun i => C.cartan i k₀) =
      weightForm C l c μ ν + (C.d k₀ : ℂ) * μ k₀ := by
    rw [weightForm_comm hR.isTCartanInverse, hlin, weightForm_simpleRoot_left hR.isTCartanInverse,
      weightForm_comm hR.isTCartanInverse ν]
  have h := (hR.tendsto_nhdsNE_zero hxv hw φ).add
    ((hR.tendsto_nhdsNE_zero hv hxw φ).const_mul ((qPow C q k₀ ^ μ k₀ : ℂˣ) : ℂ))
  rw [hl, hr, hqp] at h
  have e₁ : ∀ (a : ℂ) (v' : V) (w' : W), (a • v') ⊗ₜ[ℂ] w' = a • (v' ⊗ₜ[ℂ] w') :=
    fun a v' w' => (TensorProduct.smul_tmul' a v' w').symm
  simp only [hv k₀, hkw, e₁, tmul_smul, map_add, map_smul, smul_eq_mul, hqp]
  convert h using 2
  simp only [mul_add, ← mul_assoc, ← Complex.exp_add]
  push_cast
  ring_nf

/-- Property (the formal equation). The formal R-matrix at `q^(2l) ζ` is the formal series of
`A(ζ)` times the formal R-matrix at `ζ`, as on p.36 of the source. -/
theorem pow_smul_formalRMatrixCoeff (hV : ∀ v : V, cHalf C q 1 • v = v)
    (hW : ∀ w : W, cHalf C q 1 • w = w) (hq : ‖(q : ℂ)‖ ≠ 1)
    (hħ : (q : ℂ) = Complex.exp (Real.pi * Complex.I * ħ)) (hc : C.IsTCartanInverse l c)
    (μ ν : I → ℤ) (n : ℕ) :
    ((q : ℂ) ^ (2 * l)) ^ n • formalRMatrixCoeff C q V W hħ hc μ ν n =
      ∑ x ∈ Finset.antidiagonal n, expCoeff (logStepCoeff C q V W l c) x.1 *
        formalRMatrixCoeff C q V W hħ hc μ ν x.2 := by
  simp only [formalRMatrixCoeff, mul_smul_comm, ← Finset.smul_sum, logStepCoeff_eq hq hc.1]
  rw [smul_comm, pow_smul_expCoeff_logRMatrixCoeff hV hW]

end General

section Eval

/-- The exponent on a pair of basis vectors. -/
theorem logRMatrixCoeff_apply (i : Fin 2) (j : Fin 3) (m : ℕ) (hm : m ≠ 0) :
    logRMatrixCoeff CartanDatum.slTwo two Factor Spin 2 (fun _ _ => 1) m
      (basis i ⊗ₜ spinBasis j) = logValue i j m • (basis i ⊗ₜ spinBasis j) := by
  have h4 : (2 : ℂ) ^ ((m * 2 : ℕ) : ℤ) = 4 ^ m := by
    rw [zpow_natCast, mul_comm, pow_mul]
    norm_num
  rw [logRMatrixCoeff, dif_neg hm]
  simp only [Fin.sum_univ_one, LinearMap.neg_apply, LinearMap.smul_apply, map_h_apply m hm,
    smul_smul, ← neg_smul, qPow_two, Units.val_mk0, Units.val_inv_eq_inv_val, zpow_neg, h4]
  refine congrArg (fun t : ℂ => t • (basis i ⊗ₜ[ℂ] spinBasis j)) ?_
  rw [show (∑ r ∈ (1 : LaurentPolynomial ℤ).coeff.support,
      (((1 : LaurentPolynomial ℤ).coeff r : ℤ) : ℂ) * (2 : ℂ) ^ ((m : ℤ) * r)) = 1 by
        rw [sum_coeff_one]; simp,
    logValue]
  have hm' : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hm
  field_simp
  ring

/-- Values. The exponent of `A(ζ)` on a pair of basis vectors is that of the R-matrix times
`q^(2lm) - 1`. -/
theorem logStepCoeff_apply (i : Fin 2) (j : Fin 3) (m : ℕ) (hm : m ≠ 0) :
    logStepCoeff CartanDatum.slTwo two Factor Spin 2 (fun _ _ => 1) m
      (basis i ⊗ₜ spinBasis j) = (((16 : ℂ) ^ m - 1) * logValue i j m) •
        (basis i ⊗ₜ spinBasis j) := by
  rw [logStepCoeff_eq norm_two_ne_one two_pos, LinearMap.smul_apply,
    logRMatrixCoeff_apply i j m hm, smul_smul]
  norm_num

/-- The pair `(4, T^2 + T⁻²)` inverts the `T`-Cartan matrix of `sl(2)` as well as `(2, 1)` does. It
gives the same exponent, as `c(T)` is taken at `q^m`. -/
theorem logRMatrixCoeff_four (m : ℕ) :
    logRMatrixCoeff CartanDatum.slTwo two Factor Spin 4
        (fun _ _ => LaurentPolynomial.T 2 + LaurentPolynomial.T (-2)) m =
      logRMatrixCoeff CartanDatum.slTwo two Factor Spin 2 (fun _ _ => 1) m := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp [logRMatrixCoeff]
  have hc : (∑ r ∈ (LaurentPolynomial.T 2 + LaurentPolynomial.T (-2) :
      LaurentPolynomial ℤ).coeff.support,
      (((LaurentPolynomial.T 2 + LaurentPolynomial.T (-2) : LaurentPolynomial ℤ).coeff r : ℤ) : ℂ) *
        (two : ℂ) ^ ((m : ℤ) * r)) = 4 ^ m + (4 ^ m)⁻¹ := by
    have h4 : (4 : ℂ) = (2 : ℂ) ^ 2 := by norm_num
    change Finsupp.sum (LaurentPolynomial.T 2 + LaurentPolynomial.T (-2) :
      LaurentPolynomial ℤ).coeff (fun r a => (a : ℂ) * (two : ℂ) ^ ((m : ℤ) * r)) = _
    simp only [LaurentPolynomial.T, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_single]
    rw [Finsupp.sum_add_index' (by simp) (by intros; push_cast; ring),
      Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp), h4, ← pow_mul]
    simp [← zpow_natCast, mul_comm]
  have h1 : (∑ r ∈ (1 : LaurentPolynomial ℤ).coeff.support,
      (((1 : LaurentPolynomial ℤ).coeff r : ℤ) : ℂ) * (two : ℂ) ^ ((m : ℤ) * r)) = 1 := by
    rw [sum_coeff_one]; simp
  have e2 : (two : ℂ) ^ ((m * 2 : ℕ) : ℤ) = 4 ^ m := by
    rw [zpow_natCast, mul_comm, pow_mul]
    norm_num
  have e4 : (two : ℂ) ^ ((m * 4 : ℕ) : ℤ) = 4 ^ m * 4 ^ m := by
    rw [zpow_natCast, ← mul_pow, mul_comm m, pow_mul]
    norm_num
  have hy : (4 : ℂ) ^ m ≠ 0 := pow_ne_zero _ (by norm_num)
  have hy' : (4 : ℂ) ^ m * 4 ^ m + 1 ≠ 0 := by
    exact_mod_cast (show (4 : ℕ) ^ m * 4 ^ m + 1 ≠ 0 by omega)
  simp only [logRMatrixCoeff, dif_neg hm, Fin.sum_univ_one, hc, h1, zpow_neg, e2, e4]
  congr 2
  field_simp
  rw [show ((4 : ℂ) ^ m) ^ 4 - 1 = (((4 : ℂ) ^ m) ^ 2 + 1) * (((4 : ℂ) ^ m) ^ 2 - 1) by ring,
    mul_comm _ (((4 : ℂ) ^ m) ^ 2 + 1), mul_div_mul_left _ _ (by rwa [pow_two])]

/-- The scalar at `ζ = 0`. -/
theorem exp_weightForm (i : Fin 2) (j : Fin 3) (μ ν : Fin 1 → ℤ) (hμ : μ 0 = factorWeight i)
    (hν : ν 0 = spinWeight j) :
    Complex.exp (-(Real.pi * Complex.I * hbar) *
      weightForm CartanDatum.slTwo 2 (fun _ _ => 1) μ ν) = leading i j := by
  have hd : CartanDatum.slTwo.d 0 = 1 := rfl
  have hw : weightForm CartanDatum.slTwo 2 (fun _ _ => 1) μ ν =
      ((factorWeight i * spinWeight j / 2 : ℤ) : ℂ) := by
    have hc : (∑ r ∈ (1 : LaurentPolynomial ℤ).coeff.support,
        (((1 : LaurentPolynomial ℤ).coeff r : ℤ) : ℂ)) = 1 := by
      simpa only [mul_one] using sum_coeff_one (fun _ => 1)
    rw [weightForm]
    simp only [Fin.sum_univ_one, hd, hμ, hν, hc]
    fin_cases i <;> fin_cases j <;> norm_num [factorWeight, spinWeight]
  rw [hw, neg_mul, mul_comm, ← mul_neg, mul_comm, ← Int.cast_comm, Complex.exp_int_mul,
    Complex.exp_neg, exp_hbar]
  fin_cases i <;> fin_cases j <;> norm_num [factorWeight, spinWeight, leading]

/-- Example (rational R-matrix). For `q = 2` and the evaluation modules of spin `1/2` and `1` of
quantum affine `sl(2)`, both at `1`, the diagonal operator `op` with rational entries is the
commutative R-matrix. -/
theorem isCommutativeRMatrix_eval_spinOne :
    IsCommutativeRMatrix CartanDatum.slTwo two (V := Factor) (W := Spin) hbar 2
      (fun _ _ => 1) op := by
  have hmero : ∀ (φ : Module.Dual ℂ (Factor ⊗[ℂ] Spin)) t,
      MeromorphicOn (fun ζ => φ (op ζ t)) Set.univ := by
    intro φ t ζ _
    have e : (fun ζ => φ (op ζ t)) = fun ζ => ∑ p : Fin 2 × Fin 3,
        ((basis.tensorProduct spinBasis).repr t p * φ (basis p.1 ⊗ₜ spinBasis p.2)) *
          entry p.1 p.2 ζ := by
      funext ζ
      conv_lhs => rw [← (basis.tensorProduct spinBasis).sum_repr t]
      simp only [map_sum, map_smul, Module.Basis.tensorProduct_apply', op_apply, smul_eq_mul]
      exact Finset.sum_congr rfl fun p _ => by ring
    rw [e]
    refine MeromorphicAt.fun_sum fun p _ => ?_
    unfold entry
    fun_prop
  have hexpansion : ∀ (μ ν : Fin 1 → ℤ), ∀ v ∈ weightSpace CartanDatum.slTwo two Factor μ,
      ∀ w ∈ weightSpace CartanDatum.slTwo two Spin ν, ∀ φ : Module.Dual ℂ (Factor ⊗[ℂ] Spin),
      ∀ᶠ ζ in 𝓝[≠] (0 : ℂ), HasSum
        (fun n : ℕ => Complex.exp (-(Real.pi * Complex.I * hbar) *
            weightForm CartanDatum.slTwo 2 (fun _ _ => 1) μ ν) *
          φ (expCoeff (logRMatrixCoeff CartanDatum.slTwo two Factor Spin 2 fun _ _ => 1) n
            (v ⊗ₜ w)) * ζ ^ n)
        (φ (op ζ (v ⊗ₜ w))) := by
    intro μ ν v hv w hw φ
    have hent : ∀ i j, ∀ᶠ ζ in 𝓝[≠] (0 : ℂ), HasSum
        (fun n => leading i j * expCoeff (logValue i j) n * ζ ^ n) (entry i j ζ) := fun i j =>
      hasSum_entry i j _ fun _ _ => rfl
    filter_upwards [eventually_all.2 fun i => eventually_all.2 (hent i)] with ζ hζ
    have hexp : v ⊗ₜ[ℂ] w = ∑ p : Fin 2 × Fin 3,
        (basis.repr v p.1 * spinBasis.repr w p.2) • (basis p.1 ⊗ₜ spinBasis p.2) := by
      rw [← (basis.tensorProduct spinBasis).sum_repr (v ⊗ₜ w)]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Module.Basis.tensorProduct_apply']
      obtain ⟨i, j⟩ := p
      simp [mul_comm]
    have hterm : ∀ p : Fin 2 × Fin 3, HasSum (fun n =>
        Complex.exp (-(Real.pi * Complex.I * hbar) *
            weightForm CartanDatum.slTwo 2 (fun _ _ => 1) μ ν) *
          φ (expCoeff (logRMatrixCoeff CartanDatum.slTwo two Factor Spin 2 fun _ _ => 1) n
            ((basis.repr v p.1 * spinBasis.repr w p.2) • (basis p.1 ⊗ₜ spinBasis p.2))) * ζ ^ n)
        (φ (op ζ ((basis.repr v p.1 * spinBasis.repr w p.2) •
          (basis p.1 ⊗ₜ spinBasis p.2)))) := by
      rintro ⟨i, j⟩
      rcases eq_or_ne (basis.repr v i * spinBasis.repr w j) 0 with h0 | h0
      · simp [h0, hasSum_zero]
      rw [exp_weightForm i j μ ν (weight_factor μ v hv i (left_ne_zero_of_mul h0))
        (weight_spin ν w hw j (right_ne_zero_of_mul h0))]
      simp only [map_smul, op_apply, smul_eq_mul,
        expCoeff_apply _ _ _ (fun m hm => logRMatrixCoeff_apply i j m hm)]
      have h' := (hζ i j).mul_left
        (basis.repr v i * spinBasis.repr w j * φ (basis i ⊗ₜ spinBasis j))
      rw [show basis.repr v i * spinBasis.repr w j * (entry i j ζ * φ (basis i ⊗ₜ spinBasis j)) =
        basis.repr v i * spinBasis.repr w j * φ (basis i ⊗ₜ spinBasis j) * entry i j ζ by ring]
      exact h'.congr_fun fun n => by ring
    have h := hasSum_sum (s := Finset.univ) fun p _ => hterm p
    rw [hexp]
    simpa only [map_sum, Finset.mul_sum, Finset.sum_mul] using h
  exact ⟨exp_hbar.symm, norm_two_ne_one, ⟨inferInstance, inferInstance⟩,
    ⟨isTypeOne_factor, isTypeOne_spin⟩, isTCartanInverse_slTwo, hmero,
    eventually_eq_step_of_expansion isTypeOne_factor isTypeOne_spin norm_two_ne_one two_pos hmero
      hexpansion, fun μ ν v hv w hw φ => by
        simpa [formalRMatrixCoeff] using hexpansion μ ν v hv w hw φ⟩

/-- Value. The entry on the two highest weight vectors, and its value `q^(-1)` at `0`. -/
theorem entry_top_top (ζ : ℂ) :
    entry 0 0 ζ = 2⁻¹ * ((1 - 4 * ζ) / (1 - ζ)) ∧ entry 0 0 0 = 2⁻¹ := by
  constructor <;> simp [entry, ratios, leading]

/-- Value. Off a discrete set `A(ζ)` is `(1 - 64 ζ) (1 - ζ) / ((1 - 16 ζ) (1 - 4 ζ))` on the two
highest weight vectors. -/
theorem stepOperator_top_top :
    ∀ᶠ ζ in codiscrete ℂ,
      stepOperator CartanDatum.slTwo two Factor Spin 2 (fun _ _ => 1) ζ
          (basis 0 ⊗ₜ spinBasis 0) =
        ((1 - 64 * ζ) * (1 - ζ) / ((1 - 16 * ζ) * (1 - 4 * ζ))) •
          (basis 0 ⊗ₜ spinBasis 0) := by
  have h0 : ∀ᶠ ζ in codiscrete ℂ, ζ ∉ ({1, 4⁻¹, 16⁻¹} : Set ℂ) :=
    (Set.toFinite ({1, 4⁻¹, 16⁻¹} : Set ℂ)).compl_mem_codiscrete
  filter_upwards [isCommutativeRMatrix_eval_spinOne.eq_step, h0] with ζ h hz
  have h' := congrArg (fun f : Module.End ℂ _ => f (basis 0 ⊗ₜ[ℂ] spinBasis 0)) h
  simp only [Module.End.mul_apply, op_apply, map_smul, Units.val_mk0] at h'
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hz
  have d1 : 1 - ζ ≠ 0 := sub_ne_zero.2 (Ne.symm hz.1)
  have d4 : 1 - 4 * ζ ≠ 0 := fun e => hz.2.1 (by linear_combination -e / 4)
  have d16 : 1 - 16 * ζ ≠ 0 := fun e => hz.2.2 (by linear_combination -e / 16)
  have he : entry 0 0 ζ ≠ 0 := by simp [entry, ratios, leading, d1, d4]
  refine smul_right_injective _ he ?_
  dsimp only
  rw [← h', smul_smul]
  refine congrArg (· • _) ?_
  rw [show ((2 : ℂ) ^ (2 * 2) * ζ) = 16 * ζ from by norm_num, (entry_top_top ζ).1,
    (entry_top_top (16 * ζ)).1]
  field_simp
  ring

/-- Value (the formal equation). The equation of p.36 for these modules. -/
theorem pow_smul_formalRMatrixCoeff_eval :
    ∀ (hħ : (two : ℂ) = Complex.exp (Real.pi * Complex.I * hbar))
        (hc : CartanDatum.slTwo.IsTCartanInverse 2 (fun _ _ => 1)) (μ ν : Fin 1 → ℤ) (n : ℕ),
      ((two : ℂ) ^ (2 * 2)) ^ n •
          formalRMatrixCoeff CartanDatum.slTwo two Factor Spin hħ hc μ ν n =
        ∑ x ∈ Finset.antidiagonal n,
          expCoeff (logStepCoeff CartanDatum.slTwo two Factor Spin 2 fun _ _ => 1) x.1 *
            formalRMatrixCoeff CartanDatum.slTwo two Factor Spin hħ hc μ ν x.2 :=
  pow_smul_formalRMatrixCoeff isTypeOne_factor.1 isTypeOne_spin.1 norm_two_ne_one

/-- Value. The formal R-matrix on the two highest weight vectors starts with `q^(-1) (1 - 3 ζ)`. -/
theorem formalRMatrixCoeff_top :
    formalRMatrixCoeff CartanDatum.slTwo two Factor Spin exp_hbar.symm isTCartanInverse_slTwo
        (fun _ => 1) (fun _ => 2) 0 (basis 0 ⊗ₜ spinBasis 0) =
          (2⁻¹ : ℂ) • (basis 0 ⊗ₜ spinBasis 0) ∧
      formalRMatrixCoeff CartanDatum.slTwo two Factor Spin exp_hbar.symm isTCartanInverse_slTwo
        (fun _ => 1) (fun _ => 2) 1 (basis 0 ⊗ₜ spinBasis 0) = (-3 / 2 : ℂ) • (basis 0 ⊗ₜ spinBasis 0) := by
  have he := exp_weightForm 0 0 (fun _ => 1) (fun _ => 2) rfl rfl
  refine ⟨?_, ?_⟩
  · unfold formalRMatrixCoeff
    rw [LinearMap.smul_apply, he, expCoeff_apply _ _ _
      (fun m hm => logRMatrixCoeff_apply 0 0 m hm), smul_smul]
    refine congrArg (fun t : ℂ => t • (basis 0 ⊗ₜ[ℂ] spinBasis 0)) ?_
    simp [expCoeff, leading]
  · unfold formalRMatrixCoeff
    rw [LinearMap.smul_apply, he, expCoeff_one,
      logRMatrixCoeff_apply 0 0 1 one_ne_zero, smul_smul]
    refine congrArg (fun t : ℂ => t • (basis 0 ⊗ₜ[ℂ] spinBasis 0)) ?_
    norm_num [leading, logValue, factorLog, spinLog]

/-- Non-example. The identity is not the R-matrix of these modules. -/
theorem not_isCommutativeRMatrix_eval_spinOne_one :
    ¬ IsCommutativeRMatrix CartanDatum.slTwo two (V := Factor) (W := Spin) hbar 2
      (fun _ _ => 1) (fun _ => 1) := by
  intro h
  have hv : basis 0 ∈ weightSpace CartanDatum.slTwo two Factor (fun _ => 1) := top_mem_weightSpace
  have hw : spinBasis 0 ∈ weightSpace CartanDatum.slTwo two Spin (fun _ => 2) :=
    spinBasis_mem_weightSpace
  have he := eventually_apply_eq h isCommutativeRMatrix_eval_spinOne _ _ _ hv _ hw
    ((basis.tensorProduct spinBasis).coord (0, 0))
  have hlim : Tendsto (entry 0 0) (𝓝[≠] 0) (𝓝 (entry 0 0 0)) := by
    refine ContinuousAt.tendsto ?_ |>.mono_left nhdsWithin_le_nhds
    unfold entry
    fun_prop (disch := norm_num)
  have h1 : entry 0 0 0 = 1 := tendsto_nhds_unique hlim
    (tendsto_const_nhds.congr' (he.mono fun ζ hζ => by
      simpa [op_apply, Module.Basis.coord_apply] using hζ))
  rw [(entry_top_top 0).2] at h1
  norm_num at h1

/-- The pair `(4, T^2 + T⁻²)` inverts the `T`-Cartan matrix of `sl(2)`. -/
theorem isTCartanInverse_slTwo_four :
    CartanDatum.slTwo.IsTCartanInverse 4
      (fun _ _ => LaurentPolynomial.T 2 + LaurentPolynomial.T (-2)) := by
  refine ⟨by norm_num, fun i k => ?_⟩
  fin_cases i; fin_cases k
  have hp : CartanDatum.slTwo.pairing 0 0 = 2 := by decide
  simp only [Fin.sum_univ_one, Fin.zero_eta, hp, if_true, add_mul, mul_sub,
    ← LaurentPolynomial.T_add]
  norm_num
  abel

/-- Example (choice of the pair). The same function is the R-matrix for `(4, T^2 + T⁻²)`. -/
theorem isCommutativeRMatrix_eval_spinOne_four :
    IsCommutativeRMatrix CartanDatum.slTwo two (V := Factor) (W := Spin) hbar 4
      (fun _ _ => LaurentPolynomial.T 2 + LaurentPolynomial.T (-2)) op :=
  isCommutativeRMatrix_of_isTCartanInverse isCommutativeRMatrix_eval_spinOne
    isTCartanInverse_slTwo_four

/-- Value (at `0`). Any R-matrix of these modules tends to `q^(-(μ,ν)) = 1 / 2` on the two highest
weight vectors as `ζ → 0`. -/
theorem tendsto_apply_top {R : ℂ → Module.End ℂ (Factor ⊗[ℂ] Spin)}
    (hR : IsCommutativeRMatrix CartanDatum.slTwo two (V := Factor) (W := Spin) hbar 2
      (fun _ _ => 1) R) :
    Tendsto (fun ζ => topCoord (R ζ (basis 0 ⊗ₜ spinBasis 0))) (𝓝[≠] 0) (𝓝 (2⁻¹ : ℂ)) := by
  have h := hR.tendsto_nhdsNE_zero (μ := fun _ => 1) (ν := fun _ => 2) top_mem_weightSpace
    spinBasis_mem_weightSpace topCoord
  rw [exp_weightForm 0 0 _ _ rfl rfl, topCoord_apply, mul_one] at h
  simpa [leading] using h

/-- Value (pole). Off a discrete set any R-matrix of these modules is `(1/2) (1 - 4 ζ) / (1 - ζ)`
on the two highest weight vectors, with the one pole `ζ = 1`. -/
theorem eventually_apply_top {R : ℂ → Module.End ℂ (Factor ⊗[ℂ] Spin)}
    (hR : IsCommutativeRMatrix CartanDatum.slTwo two (V := Factor) (W := Spin) hbar 2
      (fun _ _ => 1) R) :
    ∀ᶠ ζ in codiscrete ℂ,
      R ζ (basis 0 ⊗ₜ spinBasis 0) =
        (2⁻¹ * ((1 - 4 * ζ) / (1 - ζ))) • (basis 0 ⊗ₜ spinBasis 0) := by
  filter_upwards [eventuallyEq_codiscrete hR isCommutativeRMatrix_eval_spinOne] with ζ h
  rw [h, op_apply, (entry_top_top ζ).1]

/-- Property (commutation). The values of the R-matrix of these modules commute. -/
theorem eventually_commute {R : ℂ → Module.End ℂ (Factor ⊗[ℂ] Spin)}
    (hR : IsCommutativeRMatrix CartanDatum.slTwo two (V := Factor) (W := Spin) hbar 2
      (fun _ _ => 1) R) :
    ∀ᶠ ζ in codiscrete ℂ, ∀ᶠ ζ' in codiscrete ℂ, Commute (R ζ) (R ζ') := by
  have h := eventuallyEq_codiscrete hR isCommutativeRMatrix_eval_spinOne
  filter_upwards [h] with ζ hζ
  filter_upwards [h] with ζ' hζ'
  rw [hζ, hζ']
  refine (basis.tensorProduct spinBasis).ext fun p => ?_
  obtain ⟨i, j⟩ := p
  rw [Module.Basis.tensorProduct_apply]
  simp [op_apply, mul_comm, smul_smul]

end Eval

section Trivial

/-- The trivial module. -/
abbrev One : Type :=
  RepModule (trivialEnd CartanDatum.slTwo two)

/-- On trivial modules only the leading coefficient is left. -/
theorem expansion_trivial (μ ν : Fin 1 → ℤ) (v : One)
    (hv : v ∈ weightSpace CartanDatum.slTwo two One μ) (w : One) (φ : Module.Dual ℂ (One ⊗[ℂ] One))
    (n : ℕ) :
    Complex.exp (-(Real.pi * Complex.I * hbar) *
        weightForm CartanDatum.slTwo 2 (fun _ _ => 1) μ ν) *
      φ (expCoeff (logRMatrixCoeff CartanDatum.slTwo two One One 2 fun _ _ => 1) n (v ⊗ₜ w)) =
    if n = 0 then φ (v ⊗ₜ w) else 0 := by
  rcases eq_or_ne v 0 with rfl | hne
  · simp
  have hz : ∀ m, m ≠ 0 →
      logRMatrixCoeff CartanDatum.slTwo two One One 2 (fun _ _ => 1) m (v ⊗ₜ w) =
        (0 : ℂ) • (v ⊗ₜ w) := fun m hm => by
    simp [logRMatrixCoeff, hm, h_smul_one]
  have hw : weightForm CartanDatum.slTwo 2 (fun _ _ => 1) μ ν = 0 := by
    simp [weightForm, weight_one μ v hv hne]
  rw [expCoeff_apply _ (fun _ => 0) _ hz, hw, mul_zero, Complex.exp_zero, one_mul]
  rcases n with _ | n
  · simp [expCoeff]
  · simp [expCoeff_ratio (fun _ => 0) 0 1 (fun m _ => by simp) (n + 1)]

/-- Value. On trivial modules `A(ζ) = 1`. -/
theorem stepOperator_trivial (ζ : ℂ) :
    stepOperator CartanDatum.slTwo two One One 2 (fun _ _ => 1) ζ = 1 := by
  rw [stepOperator, value_expCoeff_zero _ (fun m hm => ?_), add_zero]
  refine TensorProduct.ext' fun v w => ?_
  simp [logStepCoeff, hm, h_smul_one]

/-- Example (degenerate). On trivial modules the R-matrix is the identity. -/
theorem isCommutativeRMatrix_trivial :
    IsCommutativeRMatrix CartanDatum.slTwo two (V := One) (W := One) hbar 2 (fun _ _ => 1)
      (fun _ => 1) := by
  refine ⟨exp_hbar.symm, norm_two_ne_one, ⟨inferInstance, inferInstance⟩,
    ⟨isTypeOne_one, isTypeOne_one⟩, isTCartanInverse_slTwo, fun φ t => MeromorphicOn.const _,
    Eventually.of_forall fun ζ => by simp [stepOperator_trivial], fun μ ν v hv w _ φ => ?_⟩
  refine Eventually.of_forall fun ζ => ?_
  simp only [formalRMatrixCoeff, LinearMap.smul_apply, map_smul, smul_eq_mul,
    expansion_trivial μ ν v hv w φ, Module.End.one_apply]
  convert hasSum_ite_eq (0 : ℕ) (φ (v ⊗ₜ w)) using 2 with n
  rcases n with _ | n <;> simp

/-- Non-example. Twice the identity is not. -/
theorem not_isCommutativeRMatrix_trivial_two :
    ¬ IsCommutativeRMatrix CartanDatum.slTwo two (V := One) (W := One) hbar 2 (fun _ _ => 1)
      (fun _ => 2) := by
  intro h
  obtain ⟨ζ, hζ⟩ := (eventually_apply_eq h isCommutativeRMatrix_trivial _ _ _
    oneVector_mem_weightSpace _ oneVector_mem_weightSpace pairing).exists
  simp [pairing_oneVector] at hζ

/-- Non-example. `ħ = 0` does not belong to `q = 2`. -/
theorem not_isCommutativeRMatrix_trivial_zero :
    ¬ IsCommutativeRMatrix CartanDatum.slTwo two (V := One) (W := One) 0 2 (fun _ _ => 1)
      (fun _ => 1) := fun h => by
  have h2 := h.q_eq
  simp at h2

/-- Non-example. At `q = 1` there is no such R-matrix: the source asks `|q| ≠ 1`. -/
theorem not_isCommutativeRMatrix_trivial_one :
    ¬ IsCommutativeRMatrix CartanDatum.slTwo 1 (V := RepModule (trivialEnd CartanDatum.slTwo 1))
      (W := RepModule (trivialEnd CartanDatum.slTwo 1)) 0 2 (fun _ _ => 1) (fun _ => 1) :=
  fun h => h.norm_ne_one (by simp)

/-- Non-example. `(3, 1)` is not a pair of the source for `sl(2)`, whatever `R` is. -/
theorem not_isCommutativeRMatrix_trivial_three :
    ¬ IsCommutativeRMatrix CartanDatum.slTwo two (V := One) (W := One) hbar 3 (fun _ _ => 1)
      (fun _ => 1) := fun h => by
  have e := congrArg (fun P : LaurentPolynomial ℤ => P.coeff 3) (h.isTCartanInverse.2 0 0)
  have hp : CartanDatum.slTwo.pairing 0 0 = 2 := by decide
  simp only [Fin.sum_univ_one, hp, if_true, one_mul, LaurentPolynomial.T,
    AddMonoidAlgebra.coeff_sub, AddMonoidAlgebra.coeff_single, Finsupp.sub_apply,
    Finsupp.single_apply] at e
  norm_num at e

/-- Non-example. The source takes finite-dimensional modules: on an infinite sum of trivial modules
there is no such R-matrix. -/
theorem not_isCommutativeRMatrix_infinite :
    (∀ R, ¬ IsCommutativeRMatrix CartanDatum.slTwo two (V := ℕ →₀ One) (W := One) hbar 2
      (fun _ _ => 1) R) ∧
    ∀ R, ¬ IsCommutativeRMatrix CartanDatum.slTwo two (V := One) (W := ℕ →₀ One) hbar 2
      (fun _ _ => 1) R := by
  have hinf : ¬ Module.Finite ℂ (ℕ →₀ One) := fun (h : Module.Finite ℂ (ℕ →₀ ℂ)) =>
    have := Module.Finite.finite_basis (Finsupp.basisSingleOne (R := ℂ) (ι := ℕ))
    not_finite ℕ
  exact ⟨fun R h => hinf h.finiteDimensional.1, fun R h => hinf h.finiteDimensional.2⟩

/-- The values of a one-dimensional representation on which `k` acts as `-1`. -/
def signGen : Gen (Fin 1) → ℂ
  | .inl _ => 0
  | .inr (.inl _) => 0
  | .inr (.inr (.inl _)) => -1
  | .inr (.inr (.inr _)) => 1

/-- The central powers act by `1`. -/
theorem sign_freeCPow (n : ℤ) : FreeAlgebra.lift ℂ signGen (freeCPow n) = 1 := by
  unfold freeCPow freeC
  split <;> simp [signGen]

/-- The Cartan–Drinfeld elements act by `-δ_{n,0}`. -/
theorem sign_freePhi (s : ℤˣ) (i : Fin 1) (n : ℤ) :
    FreeAlgebra.lift ℂ signGen (freePhi CartanDatum.slTwo two s i n) = if n = 0 then -1 else 0 := by
  rw [freePhi]
  split
  · next h =>
    rcases eq_or_ne n 0 with rfl | hn
    · simp [expCoeff_zero, freeK, signGen]
    · have hN : ((s : ℤ) * n).toNat ≠ 0 := by
        rcases Int.units_eq_one_or s with rfl | rfl <;> simp at h ⊢ <;> omega
      rw [if_neg hn, map_mul, map_expCoeff]
      have hz : ∀ (a : ℕ → ℂ) (N : ℕ), N ≠ 0 → (∀ m, a m = 0) → expCoeff a N = 0 := by
        intro a N hN ha
        refine Finset.sum_eq_zero fun l _ => ?_
        have : (PowerSeries.mk fun m => if m = 0 then 0 else a m) = 0 := by ext m; simp [ha]
        rw [this]
        rcases l with _ | l <;> simp [hN]
      rw [hz _ _ hN (fun m => by split <;> simp [freeH, signGen]), mul_zero]
  · next h =>
    rw [map_zero, if_neg]
    rintro rfl
    simp at h

/-- The one-dimensional representation on which `k` acts as `-1`. -/
def signEnd : QuantumAffine CartanDatum.slTwo two →ₐ[ℂ] Module.End ℂ ℂ :=
  (Algebra.lmul ℂ ℂ).comp (lift signGen (by
    rintro u w (⟨s, rfl, rfl⟩ | ⟨a, rfl, rfl⟩ | ⟨s, i, rfl, rfl⟩ | ⟨i, j, rfl, rfl⟩ |
      ⟨i, j, r, rfl, rfl⟩ | ⟨s, i, j, r, rfl, rfl⟩ | ⟨i, j, r, t, rfl, rfl⟩ |
      ⟨s, i, j, r, l, rfl, rfl⟩ | ⟨s, i, j, r, l, rfl, rfl⟩ | ⟨i, r, l, rfl, rfl⟩ |
      ⟨i, j, r, l, hij, rfl, rfl⟩ | ⟨s, i, j, r, l, hij, rfl, rfl⟩)
    · simp [freeC, signGen]
    · simp [mul_comm]
    · simp [freeK, signGen]
    · simp [mul_comm]
    · simp [mul_comm]
    · simp [freeX, signGen]
    · split <;> simp [freeH, signGen, sign_freeCPow]
    · simp [freeH, freeX, signGen]
    · simp [freeX, signGen]
    · simp [freeX, signGen, sign_freePhi, sign_freeCPow]
    · simp [freeX, signGen]
    · simp [freeSerre, freeX, signGen]))

/-- The module on which `k` acts as `-1` has no vector of an integral weight but `0`. -/
theorem weightSpace_sign (μ : Fin 1 → ℤ) :
    weightSpace CartanDatum.slTwo two (RepModule signEnd) μ = ⊥ := by
  refine (Submodule.eq_bot_iff _).2 fun v hv => ?_
  have hk : k CartanDatum.slTwo two 1 0 • v = (-1 : ℂ) • v := by
    change lift signGen _ (k CartanDatum.slTwo two 1 0) * @id ℂ v = (-1 : ℂ) * @id ℂ v
    simp [k, freeK, signGen]
  by_contra hne
  have e := hv 0
  rw [hk, qPow_two] at e
  have e' : (-1 : ℂ) * @id ℂ v = ((two ^ μ 0 : ℂˣ) : ℂ) * @id ℂ v := e
  have hz : ((two ^ μ 0 : ℂˣ) : ℂ) = -1 := (mul_right_cancel₀ (show @id ℂ v ≠ 0 from hne) e').symm
  have h0 : μ 0 = 0 := by
    have := congrArg (‖·‖) hz
    simp only [Units.val_zpow_eq_zpow_val, norm_zpow, Units.val_mk0, Complex.norm_ofNat, norm_neg,
      norm_one] at this
    exact zpow_right_injective₀ (by norm_num) (by norm_num) (this.trans (zpow_zero (2 : ℝ)).symm)
  rw [h0, zpow_zero, Units.val_one] at hz
  norm_num at hz

/-- Non-example. The source takes modules of type `1`: with the module on which `k` acts as `-1`
there is no such R-matrix. -/
theorem not_isCommutativeRMatrix_sign :
    (∀ R, ¬ IsCommutativeRMatrix CartanDatum.slTwo two (V := RepModule signEnd) (W := One) hbar 2
      (fun _ _ => 1) R) ∧
    ∀ R, ¬ IsCommutativeRMatrix CartanDatum.slTwo two (V := One) (W := RepModule signEnd) hbar 2
      (fun _ _ => 1) R := by
  have hs : ¬ IsTypeOne CartanDatum.slTwo two (RepModule signEnd) := fun h => by
    have h1 : (1 : ℂ) ∈ (⊥ : Submodule ℂ (RepModule signEnd)) := by
      rw [← iSup_bot (ι := Fin 1 → ℤ), ← funext weightSpace_sign, h.2]
      trivial
    exact one_ne_zero (α := ℂ) h1
  exact ⟨fun R h => hs h.isTypeOne.1, fun R h => hs h.isTypeOne.2⟩

/-- Non-example. The expansion at `0` alone does not suffice: a function that jumps on the
circle of radius `2` is not meromorphic. -/
theorem not_isCommutativeRMatrix_trivial_jump :
    ¬ IsCommutativeRMatrix CartanDatum.slTwo two (V := One) (W := One) hbar 2 (fun _ _ => 1)
      (fun ζ => if 2 < ‖ζ‖ then 2 else 1) := by
  intro h
  have hm := h.meromorphic pairing (oneVector ⊗ₜ oneVector) 2 trivial
  refine not_meromorphicAt_jump ?_
  rwa [show (fun ζ : ℂ => pairing ((if 2 < ‖ζ‖ then 2 else 1 : Module.End ℂ (One ⊗[ℂ] One))
      (oneVector ⊗ₜ oneVector))) = fun ζ => if 2 < ‖ζ‖ then (2 : ℂ) else 1 by
    funext ζ
    split_ifs <;> simp [pairing_oneVector]] at hm

end Trivial

end QuantumGroup.QuantumAffine

end
