import Canon.Lemmas.Analysis.CStarAlgebra.MinTensorNorm
import Canon.QuantumGroup.CompactMatrix.Witnesses.FiniteGroups
import Canon.QuantumGroup.Corepresentation
import Canon.QuantumGroup.SUq.Sanity
import Canon.QuantumGroup.Woronowicz
import Canon.Lemmas.QuantumGroup.FinitePoints
import Canon.Lemmas.QuantumGroup.SUqGenerator
import Canon.QuantumGroup.Woronowicz.Witnesses.UnitaryEntries
import Mathlib.Data.Matrix.Reflection
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.RingTheory.Flat.Basic

/-!
# Tests of Woronowicz's conditions, Haar states and matrix coefficients
-/

noncomputable section

open scoped TensorProduct ComplexOrder CStarAlgebra

namespace WoronowiczSanity

open CompactMatrixQuantumGroup CompactMatrixQuantumGroup.Witnesses FinitePoints

/-! ## The conditions -/

/-- A quantum group with a unitary fundamental matrix satisfies the general conditions. -/
theorem of_compactMatrixQuantumGroup {n : ℕ} (hn : 0 < n) (G : CompactMatrixQuantumGroup.{0} n) :
    IsCompactMatrixQuantumGroup G.comul G.fund :=
  ⟨hn, inferInstance, G.dense_adjoin, G.comul_fund, Unitary.isUnit_coe (U := ⟨G.fund, G.fund_mem_unitary⟩),
    G.isUnit_transpose⟩

/-- With a unitary matrix the conditions give back a compact matrix quantum group with a unitary
fundamental matrix. -/
theorem exists_compactMatrixQuantumGroup {A : Type} [CStarAlgebra A] {n : ℕ}
    {Δ : A →⋆ₐ[ℂ] CStarMinTensor A A} {u : Matrix (Fin n) (Fin n) A}
    (h : IsCompactMatrixQuantumGroup Δ u) (hu : u ∈ unitary (Matrix (Fin n) (Fin n) A)) :
    ∃ (G : CompactMatrixQuantumGroup.{0} n) (φ : G.carrier ≃⋆ₐ[ℂ] A),
      ∀ i j, φ (G.fund i j) = u i j :=
  ⟨{ carrier := A, nontrivial := h.nontrivial, fund := u, fund_mem_unitary := hu, isUnit_transpose := h.isUnit_transpose,
     dense_adjoin := h.dense_adjoin, comul := Δ, comul_fund := h.comul_apply },
    StarAlgEquiv.refl ℂ A, fun _ _ => rfl⟩

/-- A unitary matrix with an antipode morphism `u_ij ↦ u_ji*` to the opposite algebra, as in
Banica's Woronowicz algebras, satisfies the conditions. -/
theorem of_antipode {A : Type} [CStarAlgebra A] [Nontrivial A] {n : ℕ} (hn : 0 < n)
    {Δ : A →⋆ₐ[ℂ] CStarMinTensor A A} {u : Matrix (Fin n) (Fin n) A}
    (hu : u ∈ unitary (Matrix (Fin n) (Fin n) A))
    (hd : Dense (StarAlgebra.adjoin ℂ (Set.range fun p : Fin n × Fin n => u p.1 p.2) : Set A))
    (hΔ : ∀ i j, Δ (u i j) = ∑ k, CStarMinTensor.tmul (u i k) (u k j))
    (S : A →⋆ₐ[ℂ] Aᵐᵒᵖ) (hS : ∀ i j, S (u i j) = MulOpposite.op (star (u j i))) :
    IsCompactMatrixQuantumGroup Δ u := by
  refine ⟨hn, inferInstance, hd, hΔ, Unitary.isUnit_coe (U := ⟨u, hu⟩),
    ⟨⟨u.transpose, u.map star, ?_, ?_⟩, rfl⟩⟩
  · ext j i
    have h := congrArg (fun x => MulOpposite.unop (S x)) (congrFun (congrFun hu.2 i) j)
    simpa [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply, apply_ite, hS, map_star,
      eq_comm (a := i) (b := j)] using h
  · ext j i
    have h := congrArg (fun x => MulOpposite.unop (S x)) (congrFun (congrFun hu.1 i) j)
    simpa [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply, apply_ite, hS, map_star,
      eq_comm (a := i) (b := j)] using h

/-- Invertibility of the transpose is invertibility of the matrix of adjoints. -/
theorem isUnit_transpose_iff {A : Type} [CStarAlgebra A] {n : ℕ}
    (u : Matrix (Fin n) (Fin n) A) : IsUnit u.transpose ↔ IsUnit (u.map star) := by
  have h : star u.transpose = u.map star := Matrix.ext fun _ _ => rfl
  rw [← h, isUnit_star]

/-- The matrix of adjoints, the conjugate corepresentation, is invertible. -/
theorem isUnit_map_star {A : Type} [CStarAlgebra A] {n : ℕ}
    {Δ : A →⋆ₐ[ℂ] CStarMinTensor A A} {u : Matrix (Fin n) (Fin n) A}
    (h : IsCompactMatrixQuantumGroup Δ u) : IsUnit (u.map star) :=
  (isUnit_transpose_iff u).1 h.isUnit_transpose

/-- The adjoint matrix is invertible. -/
theorem isUnit_conjTranspose {A : Type} [CStarAlgebra A] {n : ℕ}
    {Δ : A →⋆ₐ[ℂ] CStarMinTensor A A} {u : Matrix (Fin n) (Fin n) A}
    (h : IsCompactMatrixQuantumGroup Δ u) : IsUnit (star u) :=
  isUnit_star.2 h.isUnit

/-- The addition of the group with two elements. -/
abbrev addOp : Fin 2 → Fin 2 → Fin 2 := fun x y => x + y

/-- The operation `x y = x`. -/
abbrev leftOp : Fin 2 → Fin 2 → Fin 2 := fun x _ => x

/-- The operation `x y = y`. -/
abbrev rightOp : Fin 2 → Fin 2 → Fin 2 := fun _ y => y

/-- The comultiplication of the group with two elements at a function. -/
theorem comul_addOp (f : Fin 2 → ℂ) :
    comul addOp f = f 0 • CStarMinTensor.tmul (e 0) (e 0) + f 1 • CStarMinTensor.tmul (e 0) (e 1) +
      (f 1 • CStarMinTensor.tmul (e 1) (e 0) + f 0 • CStarMinTensor.tmul (e 1) (e 1)) := by
  rw [FinitePoints.comul, pointHom_apply, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
  rfl

/-- The nontrivial character of the group with two elements. -/
def character : Fin 2 → ℂ := ![1, -1]

theorem character_eq : character = e 0 - e 1 := by
  ext i
  fin_cases i <;> simp [character, e]

theorem comul_character : comul addOp character = CStarMinTensor.tmul character character := by
  rw [comul_addOp]
  simp only [character_eq, CStarMinTensor.tmul, TensorProduct.sub_tmul, TensorProduct.tmul_sub,
    map_sub]
  simp [e]
  abel

theorem character_mul_self : character * character = 1 := by
  ext i
  fin_cases i <;> simp [character]

/-- The matrix `!![1, s - 1; 0, s]` over the functions on the group with two elements. -/
def shearMatrix : Matrix (Fin 2) (Fin 2) (Fin 2 → ℂ) := !![1, character - 1; 0, character]

theorem shearMatrix_mul_self : shearMatrix * shearMatrix = 1 := by
  refine Matrix.ext fun i j => ?_
  fin_cases i <;> fin_cases j <;>
    simp [shearMatrix, Matrix.mul_apply, Fin.sum_univ_two, sub_mul, character_mul_self]

/-- The group with two elements is a compact matrix quantum group for a matrix that is not
unitary. -/
theorem exists_not_unitary :
    IsCompactMatrixQuantumGroup (comul addOp) shearMatrix ∧
      shearMatrix ∉ unitary (Matrix (Fin 2) (Fin 2) (Fin 2 → ℂ)) := by
  refine ⟨⟨two_pos, inferInstance, ?_, ?_, ⟨⟨shearMatrix, shearMatrix, shearMatrix_mul_self,
    shearMatrix_mul_self⟩, rfl⟩, ?_⟩, ?_⟩
  · refine Dense.mono (fun f _ => ?_) dense_univ
    have hs : character ∈ StarAlgebra.adjoin ℂ
        (Set.range fun p : Fin 2 × Fin 2 => shearMatrix p.1 p.2) :=
      StarAlgebra.subset_adjoin ℂ _ ⟨(1, 1), rfl⟩
    have hf : f = ((f 0 + f 1) / 2) • (1 : Fin 2 → ℂ) + ((f 0 - f 1) / 2) • character := by
      ext i
      fin_cases i <;> simp [character] <;> ring
    rw [hf]
    exact add_mem (SMulMemClass.smul_mem _ (one_mem _)) (SMulMemClass.smul_mem _ hs)
  · intro i j
    fin_cases i <;> fin_cases j <;>
      simp [shearMatrix, Fin.sum_univ_two, comul_character, CStarMinTensor.tmul,
        TensorProduct.sub_tmul, TensorProduct.tmul_sub, ← Algebra.TensorProduct.one_def]
  · have h : shearMatrix.transpose * shearMatrix.transpose = 1 := by
      rw [← Matrix.transpose_mul, shearMatrix_mul_self, Matrix.transpose_one]
    exact ⟨⟨_, _, h, h⟩, rfl⟩
  · intro h
    have h00 := congrFun (congrFun (congrFun (Unitary.mem_iff.1 h).2 0) 0) 1
    simp [shearMatrix, character, Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply,
      Matrix.vecHead, Matrix.vecTail] at h00
    norm_num at h00

/-- Brown's algebra of the entries of a unitary matrix fails only the invertibility of the
transpose. -/
theorem not_brown :
    (0 < 2 ∧ UnitaryEntries.u ∈ unitary _ ∧
      (∀ i j, UnitaryEntries.comul (UnitaryEntries.u i j) =
        ∑ k, CStarMinTensor.tmul (UnitaryEntries.u i k) (UnitaryEntries.u k j))) ∧
      ¬IsCompactMatrixQuantumGroup UnitaryEntries.comul UnitaryEntries.u :=
  ⟨⟨two_pos, UnitaryEntries.u_mem_unitary, UnitaryEntries.comul_u⟩,
    fun h => UnitaryEntries.not_isUnit_transpose h.isUnit_transpose⟩

/-- With the matrix of adjoints in its place only the invertibility of the matrix fails. -/
theorem not_brown_map_star :
    IsUnit (UnitaryEntries.u.map star).transpose ∧
      ¬IsCompactMatrixQuantumGroup UnitaryEntries.comul (UnitaryEntries.u.map star) := by
  have h : (UnitaryEntries.u.map star).transpose = star UnitaryEntries.u :=
    Matrix.ext fun _ _ => rfl
  refine ⟨h ▸ (Unitary.isUnit_coe (U := ⟨_, UnitaryEntries.u_mem_unitary⟩)).star, fun h' => ?_⟩
  exact UnitaryEntries.not_isUnit_transpose ((isUnit_transpose_iff _).2 h'.isUnit)

/-- The trivial character does not generate the functions on the group with two elements. -/
theorem not_one : ¬IsCompactMatrixQuantumGroup (comul addOp)
    (1 : Matrix (Fin 1) (Fin 1) (Fin 2 → ℂ)) := by
  intro h
  have hle : (StarAlgebra.adjoin ℂ (Set.range fun p : Fin 1 × Fin 1 =>
      (1 : Matrix (Fin 1) (Fin 1) (Fin 2 → ℂ)) p.1 p.2) : Set (Fin 2 → ℂ)) ⊆
        {z : Fin 2 → ℂ | z 0 = z 1} := by
    intro x hx
    induction hx using StarAlgebra.adjoin_induction with
    | mem y hy =>
      obtain ⟨⟨a, b⟩, rfl⟩ := hy
      obtain rfl : a = b := Subsingleton.elim a b
      simp
    | algebraMap r => simp
    | add y z _ _ hy hz => exact congrArg₂ (· + ·) hy hz
    | mul y z _ _ hy hz => exact congrArg₂ (· * ·) hy hz
    | star y _ hy => exact congrArg star hy
  have hc : IsClosed {z : Fin 2 → ℂ | z 0 = z 1} :=
    isClosed_eq (continuous_apply 0) (continuous_apply 1)
  have h' := hc.closure_subset (closure_mono hle (h.dense_adjoin character))
  norm_num [character] at h'

/-- The empty matrix is excluded, also over the scalars. -/
theorem not_empty {A : Type} [CStarAlgebra A] (Δ : A →⋆ₐ[ℂ] CStarMinTensor A A)
    (u : Matrix (Fin 0) (Fin 0) A) : ¬IsCompactMatrixQuantumGroup Δ u :=
  fun h => lt_irrefl 0 h.pos

/-- The zero algebra with its only matrix of size one is excluded: it has no counit and no Haar
state. -/
theorem not_zero_algebra :
    ¬IsCompactMatrixQuantumGroup (comul fun x _ : Fin 0 => x)
      (1 : Matrix (Fin 1) (Fin 1) (Fin 0 → ℂ)) := fun h =>
  @not_subsingleton _ h.nontrivial inferInstance

/-- The comultiplication is determined by the matrix. -/
theorem comul_unique {A : Type} [CStarAlgebra A] {n : ℕ} {Δ Δ' : A →⋆ₐ[ℂ] CStarMinTensor A A}
    {u : Matrix (Fin n) (Fin n) A} (h : IsCompactMatrixQuantumGroup Δ u)
    (h' : IsCompactMatrixQuantumGroup Δ' u) : Δ = Δ' := by
  refine DFunLike.ext' (Continuous.ext_on h.dense_adjoin (map_continuous Δ) (map_continuous Δ')
    fun x hx => ?_)
  induction hx using StarAlgebra.adjoin_induction with
  | mem y hy =>
    obtain ⟨⟨i, j⟩, rfl⟩ := hy
    rw [h.comul_apply, h'.comul_apply]
  | algebraMap r => rw [AlgHomClass.commutes, AlgHomClass.commutes]
  | add y z _ _ hy hz => rw [map_add, map_add, hy, hz]
  | mul y z _ _ hy hz => rw [map_mul, map_mul, hy, hz]
  | star y _ hy => rw [map_star, map_star, hy]

/-! ## `SU_q(2)`, the free orthogonal quantum groups and the quantum dimension -/

section SUq

variable (q : ℝ) (hq : q ≠ 0)

/-- `SU_q(2)` meets the conditions for every `q ≠ 0`. -/
theorem isCompactMatrixQuantumGroup_SUq :
    IsCompactMatrixQuantumGroup (SUq q hq).comul (SUq q hq).fund :=
  of_compactMatrixQuantumGroup two_pos _

/-- The free orthogonal quantum groups meet the conditions. -/
theorem isCompactMatrixQuantumGroup_freeOrthogonal {n : ℕ} (hn : 0 < n) (F : GL (Fin n) ℂ) :
    IsCompactMatrixQuantumGroup (freeOrthogonal F).comul (freeOrthogonal F).fund :=
  of_compactMatrixQuantumGroup hn _

/-- The product `uᵀ (Q ū Q')` for scalar matrices `Q`, `Q'` of size two, written out. -/
theorem transpose_mul_twisted_apply {A : Type} [Ring A] [Algebra ℂ A] [Star A]
    (u : Matrix (Fin 2) (Fin 2) A) (a b a' b' : ℂ) :
    u.transpose * ((!![a, 0; 0, b] : Matrix (Fin 2) (Fin 2) ℂ).map (algebraMap ℂ A) *
        u.map star * (!![a', 0; 0, b'] : Matrix (Fin 2) (Fin 2) ℂ).map (algebraMap ℂ A)) =
      !![(a * a') • (u 0 0 * star (u 0 0)) + (b * a') • (u 1 0 * star (u 1 0)),
        (a * b') • (u 0 0 * star (u 0 1)) + (b * b') • (u 1 0 * star (u 1 1));
        (a * a') • (u 0 1 * star (u 0 0)) + (b * a') • (u 1 1 * star (u 1 0)),
        (a * b') • (u 0 1 * star (u 0 1)) + (b * b') • (u 1 1 * star (u 1 1))] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Algebra.algebraMap_eq_smul_one, smul_smul, mul_comm]

/-- `SU_q(2)` is not of Kac type for `q² ≠ 1`: the inverse of `uᵀ` is not the transpose `ū` of
the inverse of `u`. -/
theorem not_kac_SUq (h2 : q ^ 2 ≠ 1) :
    (SUq q hq).fund.transpose * (SUq q hq).fund.map star ≠ 1 := by
  intro h
  obtain ⟨-, r2, r3⟩ := SUqSanity.relations_spec q hq
  have h00 : SUqSanity.alpha q hq * star (SUqSanity.alpha q hq) +
      SUqSanity.gamma q hq * star (SUqSanity.gamma q hq) = 1 := by
    have h' := congrFun (congrFun h 0) 0
    simpa [Matrix.mul_apply, Fin.sum_univ_two, SUqSanity.alpha, SUqSanity.gamma] using h'
  rw [← r3] at h00
  have h3 : ((q : ℂ) ^ 2 - 1) • (star (SUqSanity.gamma q hq) * SUqSanity.gamma q hq) = 0 := by
    rw [sub_smul, one_smul, sub_eq_zero]
    exact add_left_cancel (r2.trans h00.symm)
  rcases smul_eq_zero.1 h3 with h4 | h4
  · exact h2 (by exact_mod_cast sub_eq_zero.1 h4)
  · exact UnitaryCorep.fund_SUq_one_zero_ne_zero q hq (CStarRing.star_mul_self_eq_zero_iff _ |>.1 h4)

/-- The inverse of `uᵀ` in `SU_q(2)` is `Q ū Q⁻¹` with `Q = diag(|q|⁻¹, |q|)`. -/
theorem transpose_inverse_SUq :
    (SUq q hq).fund.transpose *
      ((!![(((|q| : ℝ) : ℂ)⁻¹), 0; 0, ((|q| : ℝ) : ℂ)] : Matrix (Fin 2) (Fin 2) ℂ).map (algebraMap ℂ _) *
        (SUq q hq).fund.map star *
        (!![((|q| : ℝ) : ℂ), 0; 0, (((|q| : ℝ) : ℂ)⁻¹)] : Matrix (Fin 2) (Fin 2) ℂ).map (algebraMap ℂ _)) =
      1 := by
  obtain ⟨r1, r2, r3⟩ := SUqSanity.relations_spec q hq
  obtain ⟨c1, c2⟩ := SUqSanity.commutation_spec q hq
  have hq' : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hq
  have ha : ((|q| : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (abs_ne_zero.2 hq)
  have hsq : ((|q| : ℝ) : ℂ) * ((|q| : ℝ) : ℂ) = (q : ℂ) ^ 2 := by
    rw [sq, ← Complex.ofReal_mul, ← Complex.ofReal_mul, abs_mul_abs_self]
  have hi : (((|q| : ℝ) : ℂ))⁻¹ * (((|q| : ℝ) : ℂ))⁻¹ = ((q : ℂ) ^ 2)⁻¹ := by rw [← mul_inv, hsq]
  have c2' : star (SUqSanity.gamma q hq) * star (SUqSanity.alpha q hq) =
      (q : ℂ) • (star (SUqSanity.alpha q hq) * star (SUqSanity.gamma q hq)) := by
    simpa [Complex.conj_ofReal, -Complex.coe_smul] using congrArg star c1
  rw [transpose_mul_twisted_apply, inv_mul_cancel₀ ha, mul_inv_cancel₀ ha, hsq, hi]
  have h00 : (SUq q hq).fund 0 0 = SUqSanity.alpha q hq := rfl
  have h10 : (SUq q hq).fund 1 0 = SUqSanity.gamma q hq := rfl
  rw [(SUqSanity.fund_shape q hq).1, (SUqSanity.fund_shape q hq).2, h00, h10]
  simp only [star_neg, star_smul, star_star, neg_mul, mul_neg, smul_mul_assoc, mul_smul_comm,
    Complex.star_def, Complex.conj_ofReal, smul_neg, neg_neg, smul_smul]
  rw [← r3, c1, c2', smul_smul, smul_smul]
  have e01 : ((q : ℂ) ^ 2)⁻¹ * (q : ℂ) * (q : ℂ) = 1 := by field_simp
  have e11 : ((q : ℂ) ^ 2)⁻¹ * ((q : ℂ) * (q : ℂ)) = 1 := by rw [← mul_assoc, e01]
  refine Matrix.ext fun i j => ?_
  fin_cases i <;> fin_cases j
  · simpa using r2
  · simp [e01, e11]
  · simp [sq]
  · simpa [e01, e11, add_comm] using r1

/-- **The quantum dimension.**  The positive `Q` with `(uᵀ)⁻¹ = Q ū Q⁻¹` and equal traces of `Q`
and `Q⁻¹` exists for `SU_q(2)`, and its trace is `|q + q⁻¹|`. -/
theorem quantumDimension_SUq :
    let ι := algebraMap ℂ (SUq q hq).carrier
    let u := (SUq q hq).fund
    (∃ Q : Matrix (Fin 2) (Fin 2) ℂ, Q.PosDef ∧ Q.trace = Q⁻¹.trace ∧
        u.transpose * (Q.map ι * u.map star * Q⁻¹.map ι) = 1) ∧
      ∀ Q : Matrix (Fin 2) (Fin 2) ℂ, Q.PosDef → Q.trace = Q⁻¹.trace →
        u.transpose * (Q.map ι * u.map star * Q⁻¹.map ι) = 1 →
          Q.trace = (|q + q⁻¹| : ℝ) := by
  intro ι u
  have hpos : 0 < |q| := abs_pos.2 hq
  constructor
  · have hinv : (!![(((|q| : ℝ) : ℂ)⁻¹), 0; 0, ((|q| : ℝ) : ℂ)] : Matrix (Fin 2) (Fin 2) ℂ)⁻¹ =
        !![((|q| : ℝ) : ℂ), 0; 0, (((|q| : ℝ) : ℂ)⁻¹)] := by
      refine Matrix.inv_eq_right_inv ?_
      ext i j
      fin_cases i <;> fin_cases j <;> simp [hpos.ne']
    refine ⟨!![(((|q| : ℝ) : ℂ)⁻¹), 0; 0, ((|q| : ℝ) : ℂ)], ?_, ?_, ?_⟩
    · have hd : (!![(((|q| : ℝ) : ℂ)⁻¹), 0; 0, ((|q| : ℝ) : ℂ)] : Matrix (Fin 2) (Fin 2) ℂ) =
          Matrix.diagonal fun i => (((![|q|⁻¹, |q|] : Fin 2 → ℝ) i : ℝ) : ℂ) := by
        ext i j
        fin_cases i <;> fin_cases j <;> simp
      rw [hd]
      refine Matrix.PosDef.diagonal fun i => ?_
      fin_cases i <;> simp [hpos]
    · simp [hinv, Matrix.trace, Fin.sum_univ_two, add_comm]
    · rw [hinv]
      exact transpose_inverse_SUq q hq
  intro Q hQ htr h
  have hQu : IsUnit Q := hQ.isUnit
  have hc : u.transpose * Q.map ι * u.map star = Q.map ι := by
    have hmul : Q⁻¹.map ι * Q.map ι = 1 := by
      rw [← Matrix.map_mul, Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).1 hQu),
        Matrix.map_one _ (map_zero _) (map_one _)]
    calc u.transpose * Q.map ι * u.map star
        = u.transpose * (Q.map ι * u.map star) * (Q⁻¹.map ι * Q.map ι) := by
          rw [hmul, Matrix.mul_one, Matrix.mul_assoc]
      _ = u.transpose * (Q.map ι * u.map star * Q⁻¹.map ι) * Q.map ι := by
          simp only [Matrix.mul_assoc]
      _ = Q.map ι := by rw [h, Matrix.one_mul]
  obtain ⟨χ, hχa, hχc⟩ := SUqSanity.exists_character q hq Complex.I (by simp)
  have hχι : ∀ z, χ (ι z) = z := fun z => by simp [ι, AlgHomClass.commutes]
  have e01 := congrArg χ (congrFun (congrFun hc 0) 1)
  have e10 := congrArg χ (congrFun (congrFun hc 1) 0)
  simp [Matrix.mul_apply, Fin.sum_univ_two, u, hχι, map_star, (SUqSanity.fund_shape q hq).1,
    (SUqSanity.fund_shape q hq).2, hχa, hχc, ← SUqSanity.alpha.eq_1, ← SUqSanity.gamma.eq_1,
    -Complex.coe_smul] at e01 e10
  have h01 : Q 0 1 = 0 := by linear_combination (-1 / 2 : ℂ) * e01 + (Q 0 1 / 2) * Complex.I_mul_I
  have h10 : Q 1 0 = 0 := by linear_combination (-1 / 2 : ℂ) * e10 + (Q 1 0 / 2) * Complex.I_mul_I
  obtain ⟨-, r2, r3⟩ := SUqSanity.relations_spec q hq
  have e00 := congrFun (congrFun hc 0) 0
  simp [Matrix.mul_apply, Fin.sum_univ_two, u, h01, h10, ι, Algebra.algebraMap_eq_smul_one,
    ← SUqSanity.alpha.eq_1, ← SUqSanity.gamma.eq_1] at e00
  have hratio : Q 1 1 = (q : ℂ) ^ 2 * Q 0 0 := by
    rw [r3] at r2
    have h3 : (Q 1 1 - (q : ℂ) ^ 2 * Q 0 0) •
        (SUqSanity.gamma q hq * star (SUqSanity.gamma q hq)) = 0 := by
      have h4 := congrArg (Q 0 0 • ·) r2
      simp only [smul_add, smul_smul] at h4
      rw [sub_smul, sub_eq_zero, mul_comm]
      exact add_left_cancel (e00.trans h4.symm)
    rcases smul_eq_zero.1 h3 with h4 | h4
    · exact sub_eq_zero.1 h4
    · exact absurd ((CStarRing.mul_star_self_eq_zero_iff _).1 h4)
        (UnitaryCorep.fund_SUq_one_zero_ne_zero q hq)
  have hp0 : 0 < Q 0 0 := hQ.diag_pos
  obtain ⟨r, hr, hr0⟩ : ∃ r : ℝ, 0 < r ∧ Q 0 0 = r := by
    refine ⟨(Q 0 0).re, (Complex.pos_iff.1 hp0).1, Complex.ext rfl ?_⟩
    simp [(Complex.pos_iff.1 hp0).2]
  have hQi : Q⁻¹ = !![(r : ℂ)⁻¹, 0; 0, ((q : ℂ) ^ 2 * r)⁻¹] := by
    refine Matrix.inv_eq_right_inv ?_
    ext i j
    fin_cases i <;> fin_cases j <;>
      (simp [Matrix.mul_apply, Fin.sum_univ_two, h01, h10, hratio, hr0, hr.ne']; try field_simp)
  rw [hQi] at htr
  simp [Matrix.trace, Fin.sum_univ_two, hratio, hr0] at htr ⊢
  have htr' : r + q ^ 2 * r = r⁻¹ + (q ^ 2 * r)⁻¹ := by
    rw [← _root_.mul_inv_rev] at htr
    exact_mod_cast (by simpa [mul_comm] using htr :
      (r : ℂ) + (q : ℂ) ^ 2 * r = (r : ℂ)⁻¹ + ((q : ℂ) ^ 2 * r)⁻¹)
  have hr2 : (r * |q|) ^ 2 = 1 := by
    field_simp at htr'
    have : (r ^ 2 * q ^ 2 - 1) * (1 + q ^ 2) = 0 := by linear_combination htr'
    rcases mul_eq_zero.1 this with h' | h'
    · rw [mul_pow, sq_abs]; linarith
    · nlinarith
  have hr1 : r * |q| = 1 := by nlinarith [mul_pos hr hpos]
  have hval : |q + q⁻¹| = r + q ^ 2 * r := by
    have : |q + q⁻¹| = (q ^ 2 + 1) / |q| := by
      rw [eq_div_iff hpos.ne', ← abs_mul, add_mul, inv_mul_cancel₀ hq, ← sq, abs_of_pos]
      positivity
    rw [this, div_eq_iff hpos.ne']
    linear_combination (-(1 + q ^ 2)) * hr1
  exact_mod_cast hval.symm

end SUq

/-! ## Haar states -/

/-- On finitely many points the algebraic tensor square is the whole minimal one. -/
theorem surjective_ofAlgTensor :
    Function.Surjective (CStarMinTensor.ofAlgTensor (Fin 2 → ℂ) (Fin 2 → ℂ)) := by
  let f : (Fin 2 → ℂ) ⊗[ℂ] (Fin 2 → ℂ) →ₗ[ℂ] CStarMinTensor (Fin 2 → ℂ) (Fin 2 → ℂ) :=
    (CStarMinTensor.ofAlgTensor (Fin 2 → ℂ) (Fin 2 → ℂ)).toAlgHom.toLinearMap
  have hc : IsClosed (LinearMap.range f : Set (CStarMinTensor (Fin 2 → ℂ) (Fin 2 → ℂ))) :=
    Submodule.closed_of_finiteDimensional _
  intro x
  exact hc.closure_subset (CStarMinTensor.denseRange_ofAlgTensor x)

/-- On finitely many points every functional has slice maps. -/
theorem exists_slices (h : (Fin 2 → ℂ) →ₗ[ℂ] ℂ) :
    ∃ L R : CStarMinTensor (Fin 2 → ℂ) (Fin 2 → ℂ) →L[ℂ] (Fin 2 → ℂ),
      (∀ a b, L (CStarMinTensor.tmul a b) = h b • a) ∧
        ∀ a b, R (CStarMinTensor.tmul a b) = h a • b := by
  let e' := LinearEquiv.ofBijective
    (CStarMinTensor.ofAlgTensor (Fin 2 → ℂ) (Fin 2 → ℂ)).toAlgHom.toLinearMap
    ⟨CStarMinTensor.ofAlgTensor_injective, surjective_ofAlgTensor⟩
  have : FiniteDimensional ℂ (CStarMinTensor (Fin 2 → ℂ) (Fin 2 → ℂ)) := e'.finiteDimensional
  let f : (Fin 2 → ℂ) ⊗[ℂ] (Fin 2 → ℂ) →ₗ[ℂ] (Fin 2 → ℂ) :=
    (TensorProduct.rid ℂ (Fin 2 → ℂ)).toLinearMap ∘ₗ h.lTensor (Fin 2 → ℂ)
  let g : (Fin 2 → ℂ) ⊗[ℂ] (Fin 2 → ℂ) →ₗ[ℂ] (Fin 2 → ℂ) :=
    (TensorProduct.lid ℂ (Fin 2 → ℂ)).toLinearMap ∘ₗ h.rTensor (Fin 2 → ℂ)
  have he : ∀ a b, e'.symm (CStarMinTensor.tmul a b) = a ⊗ₜ b := fun a b =>
    e'.symm_apply_apply (a ⊗ₜ b)
  refine ⟨LinearMap.toContinuousLinearMap (f ∘ₗ e'.symm.toLinearMap),
    LinearMap.toContinuousLinearMap (g ∘ₗ e'.symm.toLinearMap), fun a b => ?_, fun a b => ?_⟩
  · simp [f, he]
  · simp [g, he]

/-- The average over the group with two elements. -/
def average : (Fin 2 → ℂ) →ₗ[ℂ] ℂ :=
  (2⁻¹ : ℂ) • ((LinearMap.proj 0 : (Fin 2 → ℂ) →ₗ[ℂ] ℂ) + LinearMap.proj 1)

theorem average_apply (f : Fin 2 → ℂ) : average f = 2⁻¹ * (f 0 + f 1) := by simp [average, mul_add]

theorem isState_average : CStarAlgebra.IsState average := by
  refine ⟨fun a => ?_, by simp [average_apply]; norm_num⟩
  rw [average_apply]
  exact mul_nonneg (by norm_num [Complex.nonneg_iff])
    (add_nonneg (star_mul_self_nonneg (a 0)) (star_mul_self_nonneg (a 1)))

/-- Twice a state is no state. -/
theorem not_isState_two : ¬CStarAlgebra.IsState ((2 : ℂ) • average) := by
  intro h
  have := h.apply_one
  simp [average_apply] at this

/-- The average is the Haar state of the group with two elements. -/
theorem isHaarState_average : IsHaarState (comul addOp) average := by
  obtain ⟨L, R, hL, hR⟩ := exists_slices average
  refine ⟨isState_average, L, R, hL, hR, fun f => ?_⟩
  constructor
  · rw [comul_addOp]
    simp only [map_add, map_smul, hL, average_apply]
    ext i
    fin_cases i <;> simp [e] <;> ring
  · rw [comul_addOp]
    simp only [map_add, map_smul, hR, average_apply]
    ext i
    fin_cases i <;> simp [e] <;> ring

/-- The evaluation at the unit is not invariant. -/
theorem not_isHaarState_proj : ¬IsHaarState (comul addOp) (LinearMap.proj 0) := by
  rintro ⟨-, L, R, hL, hR, h⟩
  have h' := congrFun (h (e 1)).1 1
  rw [comul_addOp] at h'
  simp [hL, e] at h'

/-- The Haar state of the group with two elements is unique. -/
theorem isHaarState_unique (h : (Fin 2 → ℂ) →ₗ[ℂ] ℂ) (hh : IsHaarState (comul addOp) h) :
    h = average := by
  obtain ⟨hs, L, R, hL, hR, h'⟩ := hh
  have h1 := hs.apply_one
  have hsum : (1 : Fin 2 → ℂ) = e 0 + e 1 := by rw [← sum_e, Fin.sum_univ_two]
  rw [hsum, map_add] at h1
  have h3 := congrFun (h' (e 1)).1 1
  rw [comul_addOp] at h3
  simp [hL, e] at h3
  refine LinearMap.ext fun f => ?_
  conv_lhs => rw [eq_sum_smul_e f, Fin.sum_univ_two]
  rw [map_add, map_smul, map_smul, average_apply]
  change h (e 0) = h (e 1) at h3
  have h4 : h (e 0) = 2⁻¹ := by linear_combination (1 / 2 : ℂ) * h1 + (1 / 2 : ℂ) * h3
  have h5 : h (e 1) = 2⁻¹ := by rw [← h3, h4]
  rw [h4, h5]
  simp only [smul_eq_mul]
  ring

/-- For `Δ a = a ⊗ 1` the functions `(id ⊗ h) Δ` are not constant, so no state is invariant. -/
theorem not_isHaarState_left (h : (Fin 2 → ℂ) →ₗ[ℂ] ℂ) : ¬IsHaarState (comul leftOp) h := by
  rintro ⟨hs, L, R, hL, -, h'⟩
  have h1 := hs.apply_one
  have hsum : (1 : Fin 2 → ℂ) = e 0 + e 1 := by rw [← sum_e, Fin.sum_univ_two]
  rw [hsum, map_add] at h1
  have h0 := (h' (e 0)).1
  rw [FinitePoints.comul, pointHom_apply, Fin.sum_univ_two, Fin.sum_univ_two,
    Fin.sum_univ_two] at h0
  simp [pairTensor, hL, e] at h0
  have a := congrFun h0 0
  have b := congrFun h0 1
  simp at a b
  change h (e 1) = 0 at a
  change 0 = h (e 0) at b
  rw [a, ← b, add_zero] at h1
  exact zero_ne_one h1

/-- For `Δ a = 1 ⊗ a` the functions `(h ⊗ id) Δ` are not constant, so no state is invariant. -/
theorem not_isHaarState_right (h : (Fin 2 → ℂ) →ₗ[ℂ] ℂ) : ¬IsHaarState (comul rightOp) h := by
  rintro ⟨hs, L, R, -, hR, h'⟩
  have h1 := hs.apply_one
  have hsum : (1 : Fin 2 → ℂ) = e 0 + e 1 := by rw [← sum_e, Fin.sum_univ_two]
  rw [hsum, map_add] at h1
  have h0 := (h' (e 0)).2
  rw [FinitePoints.comul, pointHom_apply, Fin.sum_univ_two, Fin.sum_univ_two,
    Fin.sum_univ_two] at h0
  simp [pairTensor, hR, e] at h0
  have a := congrFun h0 0
  have b := congrFun h0 1
  simp at a b
  change h (e 1) = 0 at a
  change 0 = h (e 0) at b
  rw [a, ← b, add_zero] at h1
  exact zero_ne_one h1

/-- The zero functional is invariant but is no Haar state. -/
theorem not_isHaarState_zero : ¬IsHaarState (comul addOp) 0 :=
  fun h => one_ne_zero (α := ℂ) h.1.apply_one.symm

/-- The values on the entries matter: with the shear matrix `a ↦ a ⊗ 1` is no comultiplication. -/
theorem not_wrong_comul : ¬IsCompactMatrixQuantumGroup (comul leftOp) shearMatrix := by
  intro h
  exact not_isHaarState_left average
    (comul_unique exists_not_unitary.1 h ▸ isHaarState_average)

/-! ## Corepresentation matrices -/

/-- A unitary corepresentation of a quantum group with unitary fundamental matrix is a unitary
corepresentation matrix, and conversely. -/
theorem isUnitaryCorepMatrix_iff {n m : ℕ} (G : CompactMatrixQuantumGroup.{0} n)
    (v : Matrix (Fin m) (Fin m) G.carrier) :
    IsUnitaryCorepMatrix G.comul v ↔
      ∃ (V : UnitaryCorep G) (h : V.dim = m),
        v = V.mat.submatrix (Fin.cast h.symm) (Fin.cast h.symm) :=
  ⟨fun h => ⟨⟨m, v, h.mem_unitary, h.comul_apply⟩, rfl, rfl⟩, by
    rintro ⟨V, rfl, rfl⟩
    exact ⟨V.mat_mem_unitary, V.comul_mat⟩⟩

/-- The fundamental matrix is a corepresentation matrix, with the row index in the left leg. -/
theorem isUnitaryCorepMatrix_fund (G : CompactMatrixQuantumGroup.{0} 2) :
    IsUnitaryCorepMatrix G.comul G.fund :=
  ⟨G.fund_mem_unitary, G.comul_fund⟩

/-- Irreducibility agrees with that of unitary corepresentations. -/
theorem isIrreducible_iff {n : ℕ} {G : CompactMatrixQuantumGroup.{0} n} (V : UnitaryCorep G) :
    V.IsIrreducible ↔ IsIrreducibleMatrix V.mat := by
  refine ⟨fun h => ⟨Nat.pos_of_ne_zero h.1, fun T hT => ?_⟩, fun h => ⟨h.1.ne', fun f => ?_⟩⟩
  · obtain ⟨c, hc⟩ := h.2 (UnitaryCorep.homMk T hT)
    exact ⟨c, congrArg UnitaryCorep.Hom.matrix hc⟩
  · obtain ⟨c, hc⟩ := h.2 _ f.2
    exact ⟨c, UnitaryCorep.hom_ext hc⟩

/-- The character of the group with two elements is a unitary corepresentation matrix. -/
theorem isUnitaryCorepMatrix_character :
    IsUnitaryCorepMatrix (comul addOp) (Matrix.of fun _ _ : Fin 1 => character) := by
  have hs : star character = character := by
    ext i
    fin_cases i <;> simp [character]
  refine ⟨Unitary.mem_iff.2 ⟨?_, ?_⟩, fun i j => ?_⟩
  · exact Matrix.ext fun i j => by
      obtain rfl : i = j := Subsingleton.elim i j
      simp [Matrix.mul_apply, Matrix.star_apply, hs, character_mul_self]
  · exact Matrix.ext fun i j => by
      obtain rfl : i = j := Subsingleton.elim i j
      simp [Matrix.mul_apply, Matrix.star_apply, hs, character_mul_self]
  · rw [Fin.sum_univ_one]
    exact comul_character

/-- The zero matrix satisfies the comultiplication rule but is not unitary. -/
theorem not_isUnitaryCorepMatrix_zero :
    ¬IsUnitaryCorepMatrix (comul addOp) (0 : Matrix (Fin 1) (Fin 1) (Fin 2 → ℂ)) := by
  intro h
  have h' := congrFun (congrFun (congrFun (Unitary.mem_iff.1 h.mem_unitary).1 0) 0) 0
  simp at h'

/-- The scalar `-1` is unitary but is no corepresentation. -/
theorem not_isUnitaryCorepMatrix_neg_one :
    ¬IsUnitaryCorepMatrix (comul addOp) (-1 : Matrix (Fin 1) (Fin 1) (Fin 2 → ℂ)) := by
  intro h
  have h' := h.comul_apply 0 0
  rw [Fin.sum_univ_one, Matrix.neg_apply, Matrix.one_apply_eq, map_neg, map_one,
    CStarMinTensor.neg_tmul, CStarMinTensor.tmul_neg, neg_neg, CStarMinTensor.tmul_one_one] at h'
  have h2 : (1 : (Fin 2 → ℂ) ⊗[ℂ] (Fin 2 → ℂ)) + 1 = 0 :=
    CStarMinTensor.ofAlgTensor_injective (A := Fin 2 → ℂ) (B := Fin 2 → ℂ) (by
      rw [map_add, map_one, map_zero]
      nth_rw 1 [← h']
      exact neg_add_cancel _)
  have h3 := congrArg (Algebra.TensorProduct.lift (Pi.evalAlgHom ℂ (fun _ : Fin 2 => ℂ) 0)
    (Pi.evalAlgHom ℂ (fun _ : Fin 2 => ℂ) 0) fun _ _ => Commute.all _ _) h2
  rw [map_add, map_one, map_zero] at h3
  norm_num at h3

/-- Two anticommuting unitaries in different points: an irreducible matrix of size two. -/
def pauliMatrix : Matrix (Fin 2) (Fin 2) (Fin 2 → ℂ) := !![![1, 0], ![0, 1]; ![0, 1], ![-1, 0]]

/-- Irreducible matrices of size two exist. -/
theorem isIrreducibleMatrix_pauli : IsIrreducibleMatrix pauliMatrix := by
  refine ⟨two_pos, fun T hT => ⟨T 0 0, ?_⟩⟩
  have a := congrFun (congrFun (congrFun hT 0) 1) 0
  have b := congrFun (congrFun (congrFun hT 1) 0) 0
  have c := congrFun (congrFun (congrFun hT 0) 1) 1
  simp [pauliMatrix, Matrix.mul_apply, Fin.sum_univ_two] at a b c
  refine Matrix.ext fun i j => ?_
  fin_cases i <;> fin_cases j <;> simp
  · linear_combination (-1 / 2 : ℂ) * a
  · linear_combination (1 / 2 : ℂ) * b
  · linear_combination -c

/-- A sum of two trivial corepresentations is not irreducible. -/
theorem not_isIrreducibleMatrix_one :
    ¬IsIrreducibleMatrix (1 : Matrix (Fin 2) (Fin 2) (Fin 2 → ℂ)) := by
  intro h
  obtain ⟨c, hc⟩ := h.2 !![1, 0; 0, 0] (by rw [Matrix.mul_one, Matrix.one_mul])
  have a := congrFun (congrFun hc 0) 0
  have b := congrFun (congrFun hc 1) 1
  simp at a b
  rw [← a] at b
  norm_num at b

/-- The empty matrix is not irreducible. -/
theorem not_isIrreducibleMatrix_empty (v : Matrix (Fin 0) (Fin 0) (Fin 2 → ℂ)) :
    ¬IsIrreducibleMatrix v :=
  fun h => lt_irrefl 0 h.1

/-- One by one matrices over a nonzero algebra are irreducible. -/
theorem isIrreducibleMatrix_one_one (v : Matrix (Fin 1) (Fin 1) (Fin 2 → ℂ)) :
    IsIrreducibleMatrix v :=
  ⟨one_pos, fun T _ => ⟨T 0 0, Matrix.ext fun i j => by
    simp [Subsingleton.elim i 0, Subsingleton.elim j 0]⟩⟩

/-- The matrix coefficients of the group with two elements are all functions. -/
theorem matrixCoefficients_addOp : matrixCoefficients (comul addOp) = ⊤ := by
  refine eq_top_iff.2 fun f _ => ?_
  have hone : IsUnitaryCorepMatrix (comul addOp) (1 : Matrix (Fin 1) (Fin 1) (Fin 2 → ℂ)) :=
    ⟨one_mem _, fun i j => by
      rw [Subsingleton.elim i j, Matrix.one_apply_eq, map_one, Fin.sum_univ_one,
        Subsingleton.elim j 0, Matrix.one_apply_eq, CStarMinTensor.tmul_one_one]⟩
  have hf : f = ((f 0 + f 1) / 2) • (1 : Fin 2 → ℂ) + ((f 0 - f 1) / 2) • character := by
    ext i
    fin_cases i <;> simp [character] <;> ring
  rw [hf]
  exact add_mem
    (Submodule.smul_mem _ _ (Submodule.subset_span
      ⟨1, 1, hone, isIrreducibleMatrix_one_one _, 0, 0, rfl⟩))
    (Submodule.smul_mem _ _ (Submodule.subset_span
      ⟨1, _, isUnitaryCorepMatrix_character, isIrreducibleMatrix_one_one _, 0, 0, rfl⟩))

/-- The operation with constant value zero. -/
abbrev constOp : Fin 2 → Fin 2 → Fin 2 := fun _ _ => 0

/-- For the constant operation every corepresentation is trivial and the coefficients are
scalars. -/
theorem character_notMem_matrixCoefficients : character ∉ matrixCoefficients (comul constOp) := by
  intro hc
  have key : matrixCoefficients (comul constOp) ≤ Submodule.span ℂ {(1 : Fin 2 → ℂ)} := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨m, v, hv, -, i, j, rfl⟩
    let V : Fin 2 → Matrix (Fin m) (Fin m) ℂ :=
      fun a => v.map (Pi.evalAlgHom ℂ (fun _ : Fin 2 => ℂ) a)
    have hmul : ∀ a b, V 0 = V a * V b := by
      intro a b
      refine Matrix.ext fun i j => ?_
      have h0 : CStarMinTensor.ofAlgTensor (Fin 2 → ℂ) (Fin 2 → ℂ) (v i j 0 • 1) =
          CStarMinTensor.ofAlgTensor (Fin 2 → ℂ) (Fin 2 → ℂ) (∑ k, v i k ⊗ₜ v k j) := by
        rw [map_smul, map_one, map_sum]
        refine Eq.trans ?_ (hv.comul_apply i j)
        rw [FinitePoints.comul, pointHom_apply, ← (isPartition_pairTensor (M := Fin 2)).sum_eq]
        simp only [Finset.smul_sum]
      have h1 := congrArg (Algebra.TensorProduct.lift (Pi.evalAlgHom ℂ (fun _ : Fin 2 => ℂ) a)
        (Pi.evalAlgHom ℂ (fun _ : Fin 2 => ℂ) b) fun _ _ => Commute.all _ _)
        (CStarMinTensor.ofAlgTensor_injective h0)
      simpa [V, Matrix.mul_apply] using h1
    have hu : ∀ a, star (V a) * V a = 1 := by
      intro a
      refine Matrix.ext fun i j => ?_
      have h := congrFun (congrFun (congrFun (Unitary.mem_iff.1 hv.mem_unitary).1 i) j) a
      by_cases hij : i = j
      · subst hij
        simpa [V, Matrix.mul_apply, Matrix.star_apply, Finset.sum_apply] using h
      · simpa [V, Matrix.mul_apply, Matrix.star_apply, Finset.sum_apply, hij] using h
    have hone : ∀ a, V a = 1 := by
      intro a
      have h0 : V 0 = 1 := by
        calc V 0 = star (V 0) * V 0 * V 0 := by rw [hu 0, Matrix.one_mul]
          _ = star (V 0) * V 0 := by rw [Matrix.mul_assoc, ← hmul 0 0]
          _ = 1 := hu 0
      calc V a = V a * V 0 := by rw [h0, Matrix.mul_one]
        _ = V 0 := (hmul a 0).symm
        _ = 1 := h0
    refine Submodule.mem_span_singleton.2 ⟨(1 : Matrix (Fin m) (Fin m) ℂ) i j, funext fun a => ?_⟩
    have ha : v i j a = (1 : Matrix (Fin m) (Fin m) ℂ) i j := congrFun (congrFun (hone a) i) j
    simp [ha]
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 (key hc)
  have a := congrFun hc 0
  have b := congrFun hc 1
  simp [character] at a b
  rw [a] at b
  norm_num at b

/-- The unit is a matrix coefficient, that of the trivial corepresentation. -/
theorem one_mem_matrixCoefficients {A : Type} [CStarAlgebra A]
    (Δ : A →⋆ₐ[ℂ] CStarMinTensor A A) : (1 : A) ∈ matrixCoefficients Δ :=
  Submodule.subset_span ⟨1, 1, ⟨one_mem _, fun i j => by
      rw [Subsingleton.elim i j, Matrix.one_apply_eq, map_one, Fin.sum_univ_one,
        Subsingleton.elim j 0, Matrix.one_apply_eq, CStarMinTensor.tmul_one_one]⟩,
    ⟨one_pos, fun T _ => ⟨T 0 0, Matrix.ext fun i j => by
      simp [Subsingleton.elim i 0, Subsingleton.elim j 0]⟩⟩, 0, 0, rfl⟩

/-- The symmetries of the square: `k < 4` is a rotation, `4 + k` the same after a reflection. -/
def dihedralOp : Fin 8 → Fin 8 → Fin 8 := fun a b =>
  ![![0, 1, 2, 3, 4, 5, 6, 7], ![1, 2, 3, 0, 5, 6, 7, 4], ![2, 3, 0, 1, 6, 7, 4, 5],
    ![3, 0, 1, 2, 7, 4, 5, 6], ![4, 7, 6, 5, 0, 3, 2, 1], ![5, 4, 7, 6, 1, 0, 3, 2],
    ![6, 5, 4, 7, 2, 1, 0, 3], ![7, 6, 5, 4, 3, 2, 1, 0]] a b

/-- The symmetries of the square as integer matrices. -/
def dihedralRep : Fin 8 → Matrix (Fin 2) (Fin 2) ℤ :=
  ![!![1, 0; 0, 1], !![0, -1; 1, 0], !![-1, 0; 0, -1], !![0, 1; -1, 0],
    !![1, 0; 0, -1], !![0, 1; 1, 0], !![-1, 0; 0, 1], !![0, -1; -1, 0]]

/-- The two-dimensional corepresentation of the functions on the symmetries of the square. -/
def dihedralMatrix : Matrix (Fin 2) (Fin 2) (Fin 8 → ℂ) :=
  Matrix.of fun i j g => (dihedralRep g i j : ℂ)

theorem isUnitaryCorepMatrix_dihedral : IsUnitaryCorepMatrix (comul dihedralOp) dihedralMatrix := by
  have hu : ∀ g i j, ∑ k, dihedralRep g i k * dihedralRep g j k = if i = j then 1 else 0 := by
    decide
  have hu' : ∀ g i j, ∑ k, dihedralRep g k i * dihedralRep g k j = if i = j then 1 else 0 := by
    decide
  have hmul : ∀ a b, dihedralRep (dihedralOp a b) = dihedralRep a * dihedralRep b := by decide
  refine ⟨Unitary.mem_iff.2 ⟨?_, ?_⟩, fun i j => ?_⟩
  · refine Matrix.ext fun i j => funext fun g => ?_
    have h := congrArg (fun z : ℤ => (z : ℂ)) (hu' g i j)
    by_cases hij : i = j <;>
      simpa [dihedralMatrix, Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply, hij,
        Finset.sum_apply] using h
  · refine Matrix.ext fun i j => funext fun g => ?_
    have h := congrArg (fun z : ℤ => (z : ℂ)) (hu g i j)
    by_cases hij : i = j <;>
      simpa [dihedralMatrix, Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply, hij,
        Finset.sum_apply] using h
  · have htmul : ∀ f g : Fin 8 → ℂ,
        CStarMinTensor.tmul f g = ∑ x, ∑ y, (f x * g y) • pairTensor x y := by
      intro f g
      conv_lhs => rw [eq_sum_smul_e f, eq_sum_smul_e g]
      simp only [CStarMinTensor.tmul, TensorProduct.sum_tmul, TensorProduct.tmul_sum, map_sum,
        ← TensorProduct.smul_tmul', TensorProduct.tmul_smul, map_smul, Finset.smul_sum, smul_smul,
        pairTensor]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by rw [mul_comm (f x)]
    rw [FinitePoints.comul, pointHom_apply]
    simp only [htmul]
    rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin 2)))]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin 2)))]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [← Finset.sum_smul]
    congr 1
    simp [dihedralMatrix, hmul x y, Matrix.mul_apply]

theorem isIrreducibleMatrix_dihedral : IsIrreducibleMatrix dihedralMatrix := by
  refine ⟨two_pos, fun T hT => ⟨T 0 0, ?_⟩⟩
  have a := congrFun (congrFun (congrFun hT 0) 1) 4
  have b := congrFun (congrFun (congrFun hT 1) 0) 4
  have c := congrFun (congrFun (congrFun hT 1) 0) 1
  simp [dihedralMatrix, dihedralRep, Matrix.mul_apply, Fin.sum_univ_two] at a b c
  refine Matrix.ext fun i j => ?_
  fin_cases i <;> fin_cases j <;> simp
  · linear_combination (-1 / 2 : ℂ) * a
  · linear_combination (1 / 2 : ℂ) * b
  · linear_combination c

/-- For the symmetries of the square there is a coefficient that is no class function, so the
one-dimensional corepresentations, or the characters alone, would not give all coefficients. -/
theorem exists_mem_matrixCoefficients_not_class :
    ∃ f ∈ matrixCoefficients (comul dihedralOp), f (dihedralOp 1 4) ≠ f (dihedralOp 4 1) := by
  refine ⟨dihedralMatrix 0 1, Submodule.subset_span ⟨2, _, isUnitaryCorepMatrix_dihedral,
    isIrreducibleMatrix_dihedral, 0, 1, rfl⟩, ?_⟩
  simp [dihedralMatrix, dihedralRep, dihedralOp]
  norm_num

/-! ## Hopf `*`-subalgebras -/

/-- A function in the whole algebra is the combination of the two indicator functions. -/
theorem eq_add_eTop (f : (⊤ : StarSubalgebra ℂ (Fin 2 → ℂ))) :
    f = (f : Fin 2 → ℂ) 0 • eTop 0 + (f : Fin 2 → ℂ) 1 • eTop 1 :=
  Subtype.ext (funext fun i => by fin_cases i <;> simp [eTop, e])

theorem algComul_addOp_zero :
    algComul addOp (eTop 0) = eTop 0 ⊗ₜ[ℂ] eTop 0 + eTop 1 ⊗ₜ[ℂ] eTop 1 := by
  simp [algComul_eTop, Fin.sum_univ_two, show (1 + 1 : Fin 2) = 0 from rfl]

theorem algComul_addOp_one :
    algComul addOp (eTop 1) = eTop 0 ⊗ₜ[ℂ] eTop 1 + eTop 1 ⊗ₜ[ℂ] eTop 0 := by
  simp [algComul_eTop, Fin.sum_univ_two]

theorem eTop_add : eTop (0 : Fin 2) + eTop 1 = 1 :=
  Subtype.ext (funext fun i => by fin_cases i <;> simp [eTop, e])

/-- The group with two elements gives a Hopf `*`-algebra. -/
theorem isHopfStarSubalgebra_addOp :
    IsHopfStarSubalgebra (comul addOp) (⊤ : StarSubalgebra ℂ (Fin 2 → ℂ)) := by
  refine ⟨?_, algComul addOp, evalTop 0, LinearMap.id, ofAlgTensor_algComul addOp,
    ?_, ?_, ?_, ?_, ?_⟩
  · refine CStarMinTensor.ofAlgTensor_injective.comp
      (TensorProduct.map_injective_of_flat_flat _ _ ?_ ?_) <;>
    exact Subtype.val_injective
  all_goals
    refine LinearMap.ext fun f => ?_
    rw [eq_add_eTop f]
    simp only [map_add, map_smul, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
      StarAlgHom.coe_toAlgHom, algComul_addOp_zero, algComul_addOp_one]
  · simp [algComul_addOp_zero, algComul_addOp_one, TensorProduct.add_tmul, TensorProduct.tmul_add]
    module
  all_goals simp [evalTop, eTop, e]
  all_goals exact Subtype.ext (funext fun i => by fin_cases i <;> simp)

/-- For `Δ a = a ⊗ 1` there is no counit. -/
theorem not_isHopfStarSubalgebra_leftOp :
    ¬IsHopfStarSubalgebra (comul leftOp) (⊤ : StarSubalgebra ℂ (Fin 2 → ℂ)) := by
  rintro ⟨hinj, δ, ε, σ, hδ, -, hε, -, -, -⟩
  have hd : δ (eTop 0) = algComul leftOp (eTop 0) :=
    hinj ((hδ _).trans (ofAlgTensor_algComul leftOp _).symm)
  have h := LinearMap.congr_fun hε (eTop 0)
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, StarAlgHom.coe_toAlgHom, hd] at h
  simp [algComul_eTop, Fin.sum_univ_two, ← TensorProduct.tmul_add, eTop_add] at h
  have h' := congrArg (fun x => ((TensorProduct.lid ℂ _ x :
    (⊤ : StarSubalgebra ℂ (Fin 2 → ℂ))) : Fin 2 → ℂ)) h
  have a := congrFun h' 0
  have b := congrFun h' 1
  simp [eTop, e] at a b
  rw [a] at b
  exact one_ne_zero b

/-- The two-element monoid that is no group has no antipode. -/
theorem not_isHopfStarSubalgebra_mul :
    ¬IsHopfStarSubalgebra (comul fun x y : Fin 2 => x * y)
      (⊤ : StarSubalgebra ℂ (Fin 2 → ℂ)) := by
  rintro ⟨hinj, δ, ε, σ, hδ, -, hε, -, hσ, -⟩
  have hd : δ (eTop 1) = algComul (fun x y : Fin 2 => x * y) (eTop 1) :=
    hinj ((hδ _).trans (ofAlgTensor_algComul _ _).symm)
  have h := LinearMap.congr_fun hε (eTop 1)
  have h2 := LinearMap.congr_fun hσ (eTop 1)
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, StarAlgHom.coe_toAlgHom, hd] at h h2
  simp [algComul_eTop, Fin.sum_univ_two] at h h2
  have hε1 := congrFun (congrArg (fun x => ((TensorProduct.lid ℂ _ x :
    (⊤ : StarSubalgebra ℂ (Fin 2 → ℂ))) : Fin 2 → ℂ)) h) 1
  have h2' := congrFun (congrArg Subtype.val h2) 0
  simp [eTop, e] at hε1 h2'
  simp [hε1] at h2'

/-- A commutative operation on three points with unit `0` and inverses that is not associative. -/
abbrev loopOp : Fin 3 → Fin 3 → Fin 3 := fun x y => ![![0, 1, 2], ![1, 1, 0], ![2, 0, 1]] x y

/-- The values of a tensor at two points. -/
def pairEval (a b : Fin 3) :
    (⊤ : StarSubalgebra ℂ (Fin 3 → ℂ)) ⊗[ℂ] (⊤ : StarSubalgebra ℂ (Fin 3 → ℂ)) →ₗ[ℂ] ℂ :=
  (TensorProduct.lid ℂ ℂ).toLinearMap ∘ₗ
    TensorProduct.map (evalTop a).toLinearMap (evalTop b).toLinearMap

theorem pairEval_tmul (a b : Fin 3) (x y : (⊤ : StarSubalgebra ℂ (Fin 3 → ℂ))) :
    pairEval a b (x ⊗ₜ y) = (x : Fin 3 → ℂ) a * (y : Fin 3 → ℂ) b := by
  simp [pairEval, evalTop]

theorem pairEval_algComul (a b : Fin 3) (f : (⊤ : StarSubalgebra ℂ (Fin 3 → ℂ))) :
    pairEval a b (algComul loopOp f) = (f : Fin 3 → ℂ) (loopOp a b) := by
  simp [algComul_apply, map_sum, pairEval_tmul, eTop, e, Pi.single_apply]

/-- The value of a tensor of three functions at `1`, `1`, `2`. -/
def tripleEval :
    (⊤ : StarSubalgebra ℂ (Fin 3 → ℂ)) ⊗[ℂ] ((⊤ : StarSubalgebra ℂ (Fin 3 → ℂ)) ⊗[ℂ]
      (⊤ : StarSubalgebra ℂ (Fin 3 → ℂ))) →ₗ[ℂ] ℂ :=
  (TensorProduct.lid ℂ ℂ).toLinearMap ∘ₗ
    TensorProduct.map (evalTop 1).toLinearMap (pairEval 1 2)

theorem tripleEval_tmul (x : (⊤ : StarSubalgebra ℂ (Fin 3 → ℂ)))
    (t : (⊤ : StarSubalgebra ℂ (Fin 3 → ℂ)) ⊗[ℂ] (⊤ : StarSubalgebra ℂ (Fin 3 → ℂ))) :
    tripleEval (x ⊗ₜ t) = (x : Fin 3 → ℂ) 1 * pairEval 1 2 t := by
  simp [tripleEval, evalTop]

theorem tripleEval_assoc
    (z : (⊤ : StarSubalgebra ℂ (Fin 3 → ℂ)) ⊗[ℂ] (⊤ : StarSubalgebra ℂ (Fin 3 → ℂ)))
    (y : (⊤ : StarSubalgebra ℂ (Fin 3 → ℂ))) :
    tripleEval (TensorProduct.assoc ℂ _ _ _ (z ⊗ₜ y)) =
      pairEval 1 1 z * (y : Fin 3 → ℂ) 2 := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul x w =>
    rw [TensorProduct.assoc_tmul, tripleEval_tmul, pairEval_tmul, pairEval_tmul, mul_assoc]
  | add z z' hz hz' => simp only [TensorProduct.add_tmul, map_add, hz, hz', add_mul]

/-- The left side of coassociativity for the operation, at the three points. -/
theorem tripleEval_rTensor
    (t : (⊤ : StarSubalgebra ℂ (Fin 3 → ℂ)) ⊗[ℂ] (⊤ : StarSubalgebra ℂ (Fin 3 → ℂ))) :
    tripleEval (TensorProduct.assoc ℂ _ _ _
      ((algComul loopOp).toAlgHom.toLinearMap.rTensor _ t)) = pairEval (loopOp 1 1) 2 t := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul x y =>
    rw [LinearMap.rTensor_tmul, tripleEval_assoc, pairEval_tmul]
    exact congrArg (· * (y : Fin 3 → ℂ) 2) (pairEval_algComul 1 1 x)
  | add t t' ht ht' => simp only [map_add, ht, ht']

/-- The right side of coassociativity for the operation, at the three points. -/
theorem tripleEval_lTensor
    (t : (⊤ : StarSubalgebra ℂ (Fin 3 → ℂ)) ⊗[ℂ] (⊤ : StarSubalgebra ℂ (Fin 3 → ℂ))) :
    tripleEval ((algComul loopOp).toAlgHom.toLinearMap.lTensor _ t) =
      pairEval 1 (loopOp 1 2) t := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul x y =>
    rw [LinearMap.lTensor_tmul, tripleEval_tmul, pairEval_tmul]
    exact congrArg ((x : Fin 3 → ℂ) 1 * ·) (pairEval_algComul 1 2 y)
  | add t t' ht ht' => simp only [map_add, ht, ht']

/-- The operation is not coassociative. -/
theorem not_coassociative_loopOp :
    TensorProduct.assoc ℂ _ _ _ ((algComul loopOp).toAlgHom.toLinearMap.rTensor _
        (algComul loopOp (eTop 0))) ≠
      (algComul loopOp).toAlgHom.toLinearMap.lTensor _ (algComul loopOp (eTop 0)) := by
  intro h
  have h1 : pairEval (loopOp 1 1) 2 (algComul loopOp (eTop 0)) =
      pairEval 1 (loopOp 1 2) (algComul loopOp (eTop 0)) :=
    (tripleEval_rTensor _).symm.trans ((congrArg _ h).trans (tripleEval_lTensor _))
  rw [pairEval_algComul, pairEval_algComul] at h1
  simp [eTop, e, loopOp] at h1

/-- Coassociativity is asked: the operation without associativity gives no Hopf algebra. -/
theorem not_isHopfStarSubalgebra_loopOp :
    ¬IsHopfStarSubalgebra (comul loopOp) (⊤ : StarSubalgebra ℂ (Fin 3 → ℂ)) := by
  rintro ⟨hinj, δ, ε, σ, hδ, hcoassoc, -⟩
  obtain rfl : δ = algComul loopOp := DFunLike.ext _ _ fun x =>
    hinj ((hδ x).trans (ofAlgTensor_algComul loopOp x).symm)
  exact not_coassociative_loopOp (LinearMap.congr_fun hcoassoc (eTop 0))

/-- The functions on three points that do not tell the last two apart. -/
def foldSubalgebra : StarSubalgebra ℂ (Fin 3 → ℂ) where
  carrier := {f | f 1 = f 2}
  mul_mem' {f g} (hf : f 1 = f 2) (hg : g 1 = g 2) := by simp [hf, hg]
  add_mem' {f g} (hf : f 1 = f 2) (hg : g 1 = g 2) := by simp [hf, hg]
  algebraMap_mem' _ := rfl
  star_mem' {f} (hf : f 1 = f 2) := by simp [hf]

/-- A subalgebra that the comultiplication of the cyclic group of order three does not keep is no
Hopf `*`-subalgebra. -/
theorem not_isHopfStarSubalgebra_fold :
    ¬IsHopfStarSubalgebra (comul fun x y : Fin 3 => x + y) foldSubalgebra := by
  rintro ⟨-, δ, ε, σ, hδ, -⟩
  let f : Fin 3 → ℂ := e 0
  have hf : f ∈ foldSubalgebra := (by simp [f, e] : f 1 = f 2)
  let ev : Fin 3 → Fin 3 → (Fin 3 → ℂ) ⊗[ℂ] (Fin 3 → ℂ) →ₐ[ℂ] ℂ := fun a b =>
    Algebra.TensorProduct.lift (Pi.evalAlgHom ℂ (fun _ : Fin 3 => ℂ) a)
      (Pi.evalAlgHom ℂ (fun _ : Fin 3 => ℂ) b) fun _ _ => Commute.all _ _
  let incl := TensorProduct.map foldSubalgebra.subtype.toAlgHom.toLinearMap
    foldSubalgebra.subtype.toAlgHom.toLinearMap
  have hfold : ∀ t, ev 1 1 (incl t) = ev 1 2 (incl t) := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul x y => simp [ev, incl, show (y : Fin 3 → ℂ) 1 = (y : Fin 3 → ℂ) 2 from y.2]
    | add t t' ht ht' => simp only [map_add, ht, ht']
  have h0 : incl (δ ⟨f, hf⟩) = ∑ x, ∑ y, f (x + y) • (e x ⊗ₜ[ℂ] e y) :=
    CStarMinTensor.ofAlgTensor_injective ((hδ ⟨f, hf⟩).trans (by
      rw [FinitePoints.comul, pointHom_apply]
      simp only [map_sum, map_smul]
      rfl))
  have h := hfold (δ ⟨f, hf⟩)
  rw [h0] at h
  simp [ev, f, e, Pi.single_apply, Fin.sum_univ_three] at h

/-- The tensor square of a `*`-subalgebra always embeds into the minimal tensor product. -/
theorem injective_tensor_square {A : Type} [CStarAlgebra A] (S : StarSubalgebra ℂ A) :
    Function.Injective (fun x : S ⊗[ℂ] S => CStarMinTensor.ofAlgTensor A A
      (TensorProduct.map S.subtype.toAlgHom.toLinearMap S.subtype.toAlgHom.toLinearMap x)) :=
  CStarMinTensor.ofAlgTensor_injective.comp
    (TensorProduct.map_injective_of_flat_flat _ _ Subtype.val_injective Subtype.val_injective)

end WoronowiczSanity

end
