import Canon.Published.QuantumGroup.FreeOrthogonalCup
import Canon.QuantumGroup.Corepresentation
import Mathlib.LinearAlgebra.PiTensorProduct.Basis

/-!
# Tests for the cup of a free orthogonal quantum group

* The coordinates of `t_F` in the basis `e_a ⊗ e_b` are `F b a`; its norm squared is `Tr (F* F)`.
* `t_F` is fixed by `u ⊗ u`, for the fundamental corepresentation `u` of `O⁺(F)`.
* The conjugate equation `(t_F* ⊗ 1) (1 ⊗ t_F) = β` for a parameter with constant `β`.
* `1_r ⊗ t_F ⊗ 1_s` on pure tensors, its matrix entries, and the case `r = s = 0`.
* Normalised parameters: `n^(-1/2)` times the identity matrix, with constant `1 / n`; the parameter
  of `SU(2)`, with constant `-1 / 2`; every parameter can be normalised; the identity matrix is
  normalised for `n = 1` only.
-/

namespace Published.FreeOrthogonalSanity

open FreeOrthogonal Matrix Module PiTensorProduct TensorProduct

variable {n : ℕ}

/-! ### The vector -/

/-- The coordinate of `t_F` at `e_a ⊗ e_b` is `F b a`. -/
theorem cup_repr (F : Matrix (Fin n) (Fin n) ℂ) (p : Fin 2 → Fin n) :
    (Basis.piTensorProduct fun _ => Pi.basisFun ℂ (Fin n)).repr (cup F) p = F (p 1) (p 0) := by
  rw [cup, map_sum, Finsupp.finsetSum_apply]
  simp [Fin.prod_univ_two, Pi.single_apply]

/-- The square of the norm of `t_F` is `Tr (F* F)`. -/
theorem sum_star_repr_mul_repr_cup (F : Matrix (Fin n) (Fin n) ℂ) :
    ∑ a, ∑ b, star ((Basis.piTensorProduct fun _ => Pi.basisFun ℂ (Fin n)).repr (cup F) ![a, b]) *
        (Basis.piTensorProduct fun _ => Pi.basisFun ℂ (Fin n)).repr (cup F) ![a, b] =
      (F.conjTranspose * F).trace := by
  simp only [cup_repr, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply]
  rfl

/-- The conjugate equation `(t_F* ⊗ 1) (1 ⊗ t_F) = c`, in coordinates, for a parameter `F` with
constant `c`. -/
theorem sum_star_repr_cup_mul_repr_cup {F : GL (Fin n) ℂ} {c : ℝ} (hF : IsAdmissibleParameter F c)
    (a b : Fin n) :
    ∑ i, star ((Basis.piTensorProduct fun _ => Pi.basisFun ℂ (Fin n)).repr (cup F.1) ![a, i]) *
        (Basis.piTensorProduct fun _ => Pi.basisFun ℂ (Fin n)).repr (cup F.1) ![i, b] =
      if a = b then (c : ℂ) else 0 := by
  have h := congrFun (congrFun hF b) a
  rw [Matrix.mul_apply] at h
  simp only [cup_repr]
  refine (Finset.sum_congr rfl fun i _ => mul_comm _ _).trans (h.trans ?_)
  rw [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
  simp only [eq_comm]

/-- The vector `t_F` is fixed by `u ⊗ u`, where `u` is the fundamental corepresentation of
`O⁺(F)`: writing `t_F = ∑ j l, t j l • e_j ⊗ e_l`, one has `∑ j l, t j l • u i j * u k l = t i k`. -/
theorem sum_repr_cup_smul_fund_mul_fund (F : GL (Fin n) ℂ) (i k : Fin n) :
    ∑ j, ∑ l, (Basis.piTensorProduct fun _ => Pi.basisFun ℂ (Fin n)).repr (cup F.1) ![j, l] •
        ((CompactMatrixQuantumGroup.freeOrthogonal F).fund i j *
          (CompactMatrixQuantumGroup.freeOrthogonal F).fund k l) =
      (Basis.piTensorProduct fun _ => Pi.basisFun ℂ (Fin n)).repr (cup F.1) ![i, k] •
        (1 : (CompactMatrixQuantumGroup.freeOrthogonal F).carrier) := by
  have h := (CompactMatrixQuantumGroup.FreeOrthogonal.fundMatrix_spec F).2
  have hu := (Unitary.mem_iff.1 (CompactMatrixQuantumGroup.FreeOrthogonal.fundMatrix_spec F).1).2
  change ∑ j, ∑ l, _ • (CompactMatrixQuantumGroup.FreeOrthogonal.fundMatrix F i j *
    CompactMatrixQuantumGroup.FreeOrthogonal.fundMatrix F k l) = _
  generalize CompactMatrixQuantumGroup.FreeOrthogonal.fundMatrix F = u at h hu ⊢
  have h1 : ∀ j, ∑ l, F.1 l j • u k l = ∑ m, F.1 k m • star (u m j) := by
    intro j
    have := congrFun (congrFun h k) j
    simpa [Matrix.mul_apply, CompactMatrixQuantumGroup.FreeOrthogonal.scalar, Algebra.smul_def,
      Algebra.commutes] using this
  have h2 : ∀ m, ∑ j, u i j * star (u m j) = if i = m then 1 else 0 := by
    intro m
    have := congrFun (congrFun hu i) m
    simpa [Matrix.mul_apply, Matrix.one_apply, Matrix.star_apply] using this
  simp only [cup_repr]
  calc ∑ j, ∑ l, F.1 l j • (u i j * u k l)
      = ∑ j, u i j * ∑ l, F.1 l j • u k l := by
        simp only [Finset.mul_sum, mul_smul_comm]
    _ = ∑ m, F.1 k m • ∑ j, u i j * star (u m j) := by
        simp only [h1, Finset.mul_sum, Finset.smul_sum, mul_smul_comm]
        exact Finset.sum_comm
    _ = F.1 k i • 1 := by
        simp only [h2, smul_ite, smul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]

/-! ### The maps that insert the vector -/

/-- On a pure tensor, `1_r ⊗ t_F ⊗ 1_s` inserts the factors `e_i` and `F e_i` and sums over `i`. -/
theorem cupAt_tprod (F : Matrix (Fin n) (Fin n) ℂ) {r s : ℕ} (v : Fin r → Fin n → ℂ)
    (w : Fin s → Fin n → ℂ) :
    cupAt F r s (tprod ℂ (Fin.append v w)) =
      ∑ i, tprod ℂ (Fin.append (Fin.append v ![Pi.single i 1, F *ᵥ Pi.single i 1]) w) := by
  have h1 : ∀ {a b : ℕ} (x : Fin a → Fin n → ℂ) (y : Fin b → Fin n → ℂ),
      TensorPower.mulEquiv (tprod ℂ x ⊗ₜ[ℂ] tprod ℂ y) = tprod ℂ (Fin.append x y) :=
    fun x y => TensorPower.tprod_mul_tprod ℂ x y
  rw [cupAt, LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.coe_coe,
    ← h1, LinearEquiv.symm_apply_apply, LinearMap.rTensor_tmul, LinearMap.comp_apply,
    LinearMap.flip_apply, TensorProduct.mk_apply, cup, TensorProduct.tmul_sum, map_sum,
    TensorProduct.sum_tmul, map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [LinearEquiv.coe_coe, h1, h1]

/-- The matrix entries of `1_r ⊗ t_F ⊗ 1_s` in the bases of pure tensors of standard basis vectors:
a word `p q` goes to the words `p' a b q'` with `p' = p` and `q' = q`, with coefficient `F b a`. -/
theorem cupAt_repr (F : Matrix (Fin n) (Fin n) ℂ) {r s : ℕ} (p p' : Fin r → Fin n)
    (q q' : Fin s → Fin n) (a b : Fin n) :
    (Basis.piTensorProduct fun _ => Pi.basisFun ℂ (Fin n)).repr
        (cupAt F r s ((Basis.piTensorProduct fun _ => Pi.basisFun ℂ (Fin n)) (Fin.append p q)))
        (Fin.append (Fin.append p' ![a, b]) q') =
      if p' = p ∧ q' = q then F b a else 0 := by
  have h1 : (Basis.piTensorProduct fun _ => Pi.basisFun ℂ (Fin n)) (Fin.append p q) =
      tprod ℂ (Fin.append (fun i => Pi.single (p i) (1 : ℂ)) fun i => Pi.single (q i) (1 : ℂ)) := by
    rw [Basis.piTensorProduct_apply]
    congr 1
    funext i
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp
  have h2 : ∀ {k : ℕ} (x y : Fin k → Fin n),
      ∏ i, (Pi.single (x i) (1 : ℂ) : Fin n → ℂ) (y i) = if y = x then 1 else 0 := by
    intro k x y
    simp only [Pi.single_apply, funext_iff, Finset.prod_ite_zero, Finset.prod_const_one,
      Finset.mem_univ, true_imp_iff]
  rw [h1, cupAt_tprod, map_sum, Finsupp.finsetSum_apply]
  simp only [Basis.piTensorProduct_repr_tprod_apply, Fin.prod_univ_add, Fin.append_left,
    Fin.append_right, Pi.basisFun_repr, h2, Fin.prod_univ_two]
  by_cases hp : p' = p <;> by_cases hq : q' = q <;> simp [hp, hq, Pi.single_apply]

/-! ### Normalised parameters -/

/-- Every parameter `F` with `F F̄ = c` becomes a normalised one on division by the square root of
`t = Tr (F* F)`, with constant `c / t`. -/
theorem exists_isNormalizedParameter_smul [NeZero n] {F : GL (Fin n) ℂ} {c : ℝ}
    (hF : IsAdmissibleParameter F c) :
    ∃ t : ℝ, 0 < t ∧ (F.1.conjTranspose * F.1).trace = t ∧
      ∀ z : ℂˣ, (z : ℂ) = ((√t)⁻¹ : ℝ) → IsNormalizedParameter (z • F) (c / t) := by
  have h1 : (F.1.conjTranspose * F.1).trace = ((∑ i, ∑ j, ‖F.1 j i‖ ^ 2 : ℝ) : ℂ) := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Complex.ofReal_sum, Complex.ofReal_pow]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => Complex.conj_mul' _
  have h2 : 0 < ∑ i, ∑ j, ‖F.1 j i‖ ^ 2 := by
    refine lt_of_le_of_ne (by positivity) fun h0 => ?_
    have h3 : ∀ i j, F.1 j i = 0 := by
      intro i j
      have h4 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => by positivity).1 h0.symm i
        (Finset.mem_univ i)
      have h5 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => by positivity).1 h4 j
        (Finset.mem_univ j)
      simpa using h5
    have h6 : F.1 = 0 := Matrix.ext fun i j => h3 j i
    exact F.ne_zero h6
  refine ⟨_, h2, h1, fun z hz => ?_⟩
  generalize (∑ i, ∑ j, ‖F.1 j i‖ ^ 2 : ℝ) = t at h1 h2 hz ⊢
  have h3 : (z • F).1 = (z : ℂ) • F.1 := rfl
  have h4 : (z : ℂ) * star (z : ℂ) = (t : ℂ)⁻¹ := by
    rw [hz, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, ← mul_inv,
      Real.mul_self_sqrt h2.le, Complex.ofReal_inv]
  have h5 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 h2.ne'
  constructor
  · have h6 : ((z : ℂ) • F.1).map star = star (z : ℂ) • F.1.map star := by
      ext i j
      simp [Matrix.map_apply]
    rw [IsAdmissibleParameter, h3, h6, Matrix.smul_mul, Matrix.mul_smul, smul_smul, h4, hF,
      smul_smul, Complex.ofReal_div, div_eq_inv_mul]
  · rw [h3, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      mul_comm (star (z : ℂ)), h4, Matrix.trace_smul, h1, smul_eq_mul, inv_mul_cancel₀ h5]

/-- The parameter of `SU(2)`: the antisymmetric matrix with entries `±1/√2` is normalised, with
constant `-1 / 2`. -/
theorem exists_isNormalizedParameter_neg :
    ∃ F : GL (Fin 2) ℂ, F.1 = ((√2)⁻¹ : ℝ) • !![0, 1; -1, 0] ∧
      IsNormalizedParameter F (-1 / 2) := by
  have h2 : ((√2 : ℝ) : ℂ)⁻¹ * ((√2 : ℝ) : ℂ)⁻¹ = 2⁻¹ := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
    norm_num
  refine ⟨GeneralLinearGroup.mkOfDetNeZero (((√2)⁻¹ : ℝ) • !![0, 1; -1, 0]) ?_, rfl, ?_, ?_⟩
  · simp [Matrix.det_fin_two]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [GeneralLinearGroup.mkOfDetNeZero, Matrix.mul_apply, Fin.sum_univ_two, h2] <;> norm_num
  · simp [GeneralLinearGroup.mkOfDetNeZero, Matrix.trace_fin_two, Matrix.mul_apply,
      Fin.sum_univ_two, h2]
    norm_num

/-- The identity matrix is a normalised parameter for `n = 1` only. -/
theorem isNormalizedParameter_one_iff {β : ℝ} :
    IsNormalizedParameter (1 : GL (Fin n) ℂ) β ↔ n = 1 ∧ β = 1 := by
  have h1 : (((1 : GL (Fin n) ℂ).1.conjTranspose * (1 : GL (Fin n) ℂ).1).trace = 1) ↔ n = 1 := by
    simp
  rw [IsNormalizedParameter, h1, and_comm]
  refine and_congr_right fun hn => ?_
  subst hn
  constructor
  · intro h
    have := congrFun (congrFun h 0) 0
    simpa using this.symm
  · rintro rfl
    ext i j
    simp [Subsingleton.elim i j]

end Published.FreeOrthogonalSanity
