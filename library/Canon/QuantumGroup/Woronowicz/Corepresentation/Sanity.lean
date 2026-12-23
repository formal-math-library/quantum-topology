import Canon.Lemmas.Analysis.CStarAlgebra.CompactTensorMatrices
import Canon.Lemmas.QuantumGroup.Corep.Coefficient
import Canon.QuantumGroup.FreeOrthogonal.Sanity
import Canon.QuantumGroup.Woronowicz
import Canon.QuantumGroup.Woronowicz.Corepresentation

/-!
# Tests of unitary corepresentations on Hilbert spaces

On `ℂ^m` they are the unitary corepresentation matrices, their intertwiners are the complex matrices
`T` with `T v = w T`, and their coefficients are the entries.
-/

noncomputable section

open InnerProductSpace MultiplierAlgebra CStarMinTensor CompactTensorWitnesses
open scoped CStarAlgebra

namespace CorepresentationSanity

open CompactMatrixQuantumGroup

variable {A : Type} [CStarAlgebra A] {m : ℕ}

/-- A unitary corepresentation on `ℂ^m` is a unitary corepresentation matrix. -/
theorem isUnitaryCorepresentation_iff (Δ : A →⋆ₐ[ℂ] CStarMinTensor A A)
    (v : Matrix (Fin m) (Fin m) A) :
    IsUnitaryCorepresentation Δ (matrixMultiplier v) ↔ IsUnitaryCorepMatrix Δ v := by
  have hmat : ∀ i j, (v.map (inl A A) * v.map (inr A A)) i j =
      ∑ k, CStarMinTensor.tmul (v i k) (v k j) := fun i j => by
    simp [Matrix.mul_apply, inl_mul_inr]
  constructor
  · rintro ⟨hu, v₁, v₂, h₁, h₂, h₃⟩
    refine ⟨(matrixMultiplier_mem_unitary_iff v).1 hu, fun i j => ?_⟩
    obtain ⟨w₁, rfl⟩ := ofElem_surjective v₁
    obtain ⟨w₂, rfl⟩ := ofElem_surjective v₂
    rw [matrixMultiplier, isMultiplierExtension_ofElem_iff, mapRight_elem] at h₁ h₂
    rw [h₁, h₂, ← ofElem_mul, elem_mul, matrixMultiplier, isMultiplierExtension_ofElem_iff,
      mapRight_elem] at h₃
    rw [← hmat i j, elem_injective h₃]
    rfl
  · intro h
    refine ⟨(matrixMultiplier_mem_unitary_iff v).2 h.mem_unitary,
      matrixMultiplier (v.map (inl A A)), matrixMultiplier (v.map (inr A A)), ?_, ?_, ?_⟩
    · rw [matrixMultiplier, matrixMultiplier, isMultiplierExtension_ofElem_iff, mapRight_elem]
    · rw [matrixMultiplier, matrixMultiplier, isMultiplierExtension_ofElem_iff, mapRight_elem]
    · rw [matrixMultiplier, matrixMultiplier, matrixMultiplier, ← ofElem_mul, elem_mul,
        isMultiplierExtension_ofElem_iff, mapRight_elem]
      exact congrArg elem (Matrix.ext fun i j => (hmat i j).trans (h.comul_apply i j).symm)

/-- The fundamental matrix is a corepresentation: the first leg carries the row index. -/
theorem isUnitaryCorepresentation_fund {n : ℕ} (G : CompactMatrixQuantumGroup.{0} n) :
    IsUnitaryCorepresentation G.comul (matrixMultiplier G.fund) :=
  (isUnitaryCorepresentation_iff _ _).2 ⟨G.fund_mem_unitary, G.comul_fund⟩

/-- The trivial corepresentation. -/
theorem isUnitaryCorepresentation_one (Δ : A →⋆ₐ[ℂ] CStarMinTensor A A) :
    IsUnitaryCorepresentation Δ (matrixMultiplier (1 : Matrix (Fin m) (Fin m) A)) := by
  refine (isUnitaryCorepresentation_iff _ _).2 ⟨one_mem _, fun i j => ?_⟩
  rw [Finset.sum_eq_single i]
  · rcases eq_or_ne i j with rfl | h
    · rw [Matrix.one_apply_eq, map_one, tmul_one_one]
    · simp [Matrix.one_apply_ne h, CStarMinTensor.tmul]
  · intro k _ hk
    simp [Matrix.one_apply_ne (Ne.symm hk), CStarMinTensor.tmul]
  · simp

/-- With the legs in the other order the fundamental matrix of `O⁺(2)` would fail: its transpose
is no corepresentation. -/
theorem not_isUnitaryCorepresentation_transpose :
    ¬IsUnitaryCorepresentation (freeOrthogonal (1 : GL (Fin 2) ℂ)).comul
      (matrixMultiplier (freeOrthogonal (1 : GL (Fin 2) ℂ)).fund.transpose) := by
  intro h
  exact FreeOrthogonalSanity.comul_ne_opposite
    (((isUnitaryCorepresentation_iff _ _).1 h).comul_apply 1 0)

/-- The transpose of that matrix is unitary, so only the comultiplication fails. -/
theorem transpose_mem_unitary :
    matrixMultiplier (freeOrthogonal (1 : GL (Fin 2) ℂ)).fund.transpose ∈
      unitary (𝓜(ℂ, compactTensor (Vec 2) (freeOrthogonal (1 : GL (Fin 2) ℂ)).carrier)) := by
  refine (matrixMultiplier_mem_unitary_iff _).2 ?_
  have h := FreeOrthogonalSanity.fund_mul_F (1 : GL (Fin 2) ℂ)
  rw [Units.val_one, Matrix.map_one _ (map_zero _) (map_one _), mul_one, one_mul] at h
  have h' : (freeOrthogonal (1 : GL (Fin 2) ℂ)).fund.transpose =
      star (freeOrthogonal (1 : GL (Fin 2) ℂ)).fund :=
    (congrArg Matrix.transpose h).trans (Matrix.ext fun _ _ => rfl)
  rw [h']
  exact Unitary.star_mem (freeOrthogonal (1 : GL (Fin 2) ℂ)).fund_mem_unitary

/-- The zero multiplier satisfies the comultiplication rule but is not unitary. -/
theorem not_isUnitaryCorepresentation_zero :
    ¬IsUnitaryCorepresentation (inl ℂ ℂ) (matrixMultiplier (0 : Matrix (Fin 1) (Fin 1) ℂ)) := by
  intro h
  have h' := congrFun (congrFun (Unitary.mem_iff.1 ((matrixMultiplier_mem_unitary_iff _).1 h.1)).1
    0) 0
  simp at h'

/-- The coefficient of the multiplier of a matrix at two vectors. -/
theorem isMatrixCoefficient_matrix (v : Matrix (Fin m) (Fin m) A) (ξ η : Vec m) :
    IsMatrixCoefficient (matrixMultiplier v) ξ η
      (∑ i, ∑ j, ((starRingEnd ℂ) (ξ i) * η j) • v i j) := by
  refine ⟨fun e => ?_, fun hξ => by simp [hξ]⟩
  refine Subtype.ext ?_
  change CStarMinTensor.tmul (rankOne ℂ e ξ) 1 *
      (elem v * CStarMinTensor.tmul (rankOne ℂ η e) (1 : A)) =
    CStarMinTensor.tmul (rankOne ℂ e e) (∑ i, ∑ j, ((starRingEnd ℂ) (ξ i) * η j) • v i j)
  simp only [elem, Finset.sum_mul, Finset.mul_sum, tmul_sum, tmul_mul_tmul, one_mul, mul_one]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [tmul_smul, ← smul_tmul]
  congr 1
  ext z
  simp [unit, EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_right, smul_smul]
  exact Or.inl (by ring)

/-- A coefficient of the multiplier of a matrix has no other value. -/
theorem eq_of_isMatrixCoefficient_matrix (v : Matrix (Fin m) (Fin m) A) {ξ η : Vec m} {c : A}
    (h : IsMatrixCoefficient (matrixMultiplier v) ξ η c) :
    c = ∑ i, ∑ j, ((starRingEnd ℂ) (ξ i) * η j) • v i j := by
  rcases subsingleton_or_nontrivial (Vec m) with hH | hH
  · rw [h.2 (Subsingleton.elim _ _),
      (isMatrixCoefficient_matrix v ξ η).2 (Subsingleton.elim _ _)]
  obtain ⟨e, he⟩ := exists_norm_eq (Vec m) zero_le_one
  rw [QuantumCorep.eq_coeff_of_isMatrixCoefficient he h,
    QuantumCorep.eq_coeff_of_isMatrixCoefficient he (isMatrixCoefficient_matrix v ξ η)]

/-- The operator from `ℂ^m` to `ℂ^k` of a `k × m` matrix. -/
def rectOp {k : ℕ} (T : Matrix (Fin k) (Fin m) ℂ) : Vec m →L[ℂ] Vec k :=
  LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin T)

/-- For matrices of any two sizes the intertwiners are the complex matrices `T` with
`T v = w T`, the first corepresentation standing on the right. -/
theorem isIntertwiner_iff {k : ℕ} (v : Matrix (Fin m) (Fin m) A) (w : Matrix (Fin k) (Fin k) A)
    (T : Matrix (Fin k) (Fin m) ℂ) :
    IsIntertwiner (matrixMultiplier v) (matrixMultiplier w) (rectOp T) ↔
      T.map (algebraMap ℂ A) * v = w * T.map (algebraMap ℂ A) := by
  have happ : ∀ η : Vec m, ∀ i, rectOp T η i = ∑ j, T i j * η j := fun η i => by
    simp [rectOp, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
  have hadj : ∀ ξ : Vec k, ∀ j,
      (starRingEnd ℂ) (ContinuousLinearMap.adjoint (rectOp T) ξ j) =
        ∑ i, (starRingEnd ℂ) (ξ i) * T i j := fun ξ j => by
    have h := ContinuousLinearMap.adjoint_inner_left (rectOp T) (EuclideanSpace.single j 1) ξ
    rw [EuclideanSpace.inner_single_right, one_mul] at h
    rw [h, PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [RCLike.inner_apply, happ, Finset.sum_eq_single j]
    · simp [mul_comm]
    · intro l _ hl
      simp [hl]
    · simp
  have hl : ∀ (ξ : Vec k) (η : Vec m),
      ∑ i, ∑ j, ((starRingEnd ℂ) (ContinuousLinearMap.adjoint (rectOp T) ξ i) * η j) • v i j =
        ∑ p, ∑ j, ((starRingEnd ℂ) (ξ p) * η j) • (T.map (algebraMap ℂ A) * v) p j := fun ξ η => by
    simp only [hadj, Matrix.mul_apply, Matrix.map_apply, Algebra.algebraMap_eq_smul_one,
      smul_mul_assoc, one_mul, Finset.smul_sum, Finset.sum_mul, Finset.sum_smul, smul_smul]
    rw [Finset.sum_comm_cycle]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring_nf
  have hr : ∀ (ξ : Vec k) (η : Vec m),
      ∑ p, ∑ q, ((starRingEnd ℂ) (ξ p) * rectOp T η q) • w p q =
        ∑ p, ∑ j, ((starRingEnd ℂ) (ξ p) * η j) • (w * T.map (algebraMap ℂ A)) p j := fun ξ η => by
    simp only [happ, Matrix.mul_apply, Matrix.map_apply, Algebra.algebraMap_eq_smul_one,
      mul_smul_comm, mul_one, Finset.smul_sum, Finset.mul_sum, Finset.sum_smul, smul_smul]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring_nf
  constructor
  · intro h
    refine Matrix.ext fun p j => ?_
    have h' := eq_of_isMatrixCoefficient_matrix w
      ((h (EuclideanSpace.single p 1) (EuclideanSpace.single j 1) _).1
        (isMatrixCoefficient_matrix v _ _))
    rw [hl, hr] at h'
    simpa [Pi.single_apply] using h'
  · intro h ξ η c
    constructor <;> intro hc
    · rw [eq_of_isMatrixCoefficient_matrix v hc, hl, h, ← hr]
      exact isMatrixCoefficient_matrix w _ _
    · rw [eq_of_isMatrixCoefficient_matrix w hc, hr, ← h, ← hl]
      exact isMatrixCoefficient_matrix v _ _

/-- The inclusion of the first axis intertwines the phase `i` with `diag(i, 1)`, and neither the
trivial corepresentation with it nor it, read backwards, `diag(1, i)`. -/
theorem isIntertwiner_inclusion :
    IsIntertwiner (matrixMultiplier (!![Complex.I] : Matrix (Fin 1) (Fin 1) ℂ))
        (matrixMultiplier (!![Complex.I, 0; 0, 1] : Matrix (Fin 2) (Fin 2) ℂ))
        (rectOp !![1; 0]) ∧
      ¬IsIntertwiner (matrixMultiplier (1 : Matrix (Fin 1) (Fin 1) ℂ))
        (matrixMultiplier (!![Complex.I, 0; 0, 1] : Matrix (Fin 2) (Fin 2) ℂ))
        (rectOp !![1; 0]) ∧
      ¬IsIntertwiner (matrixMultiplier (!![1, 0; 0, Complex.I] : Matrix (Fin 2) (Fin 2) ℂ))
        (matrixMultiplier (!![Complex.I] : Matrix (Fin 1) (Fin 1) ℂ))
        (rectOp !![1, 0]) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [isIntertwiner_iff]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]
  · rw [isIntertwiner_iff]
    intro h
    have h' := congrFun (congrFun h 0) 0
    simp [Matrix.mul_apply, Complex.ext_iff] at h'
  · rw [isIntertwiner_iff]
    intro h
    have h' := congrFun (congrFun h 0) 0
    simp [Matrix.mul_apply, Complex.ext_iff] at h'

/-- An irreducible matrix has only scalar self-intertwiners. -/
theorem isIntertwiner_irreducible (v : Matrix (Fin m) (Fin m) A)
    (hv : IsIrreducibleMatrix v) (T : Matrix (Fin m) (Fin m) ℂ)
    (hT : IsIntertwiner (matrixMultiplier v) (matrixMultiplier v) (rectOp T)) :
    ∃ c : ℂ, T = c • 1 :=
  hv.2 T ((isIntertwiner_iff v v T).1 hT)

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- From a space to itself the intertwiners are the operators `S` for which `S ⊗ 1` commutes with the
multiplier. -/
theorem isIntertwiner_self_iff (v : 𝓜(ℂ, compactTensor H A)) (S : H →L[ℂ] H) :
    IsIntertwiner v v S ↔ opMultiplier A S * v = v * opMultiplier A S := by
  rcases subsingleton_or_nontrivial H with hH | hH
  · have hS : S = 1 := Subsingleton.elim _ _
    subst hS
    refine ⟨fun _ => ?_, fun _ ξ η c => by simp [ContinuousLinearMap.one_def]⟩
    have h1 : opMultiplier A (1 : H →L[ℂ] H) = 1 := DoubleCentralizer.ext_fst fun x =>
      Subtype.ext (by
        change CStarMinTensor.tmul (1 : H →L[ℂ] H) (1 : A) *
          (x : CStarMinTensor (H →L[ℂ] H) A) = x
        rw [tmul_one_one, one_mul])
    rw [h1, one_mul, mul_one]
  obtain ⟨e, he⟩ := exists_norm_eq H zero_le_one
  constructor
  · intro h
    refine QuantumCorep.opMultiplier_mul_comm_of_coeff he fun ξ η => ?_
    exact (QuantumCorep.eq_coeff_of_isMatrixCoefficient he ((h ξ η _).1
      (QuantumCorep.isMatrixCoefficient_coeff he _ _))).symm
  · intro h
    refine QuantumCorep.isIntertwiner_self_of_coeff he fun ξ η => ?_
    have h' := congrArg (fun M : 𝓜(ℂ, compactTensor H A) => CStarMinTensor.entry e ξ e
      (M.fst (rankOneTmul η e 1) : CStarMinTensor (H →L[ℂ] H) A)) h
    simp only [DoubleCentralizer.mul_fst] at h'
    change CStarMinTensor.entry e ξ e (CStarMinTensor.tmul S (1 : A) *
      (v.fst (rankOneTmul η e 1) : CStarMinTensor (H →L[ℂ] H) A)) = _ at h'
    rw [CStarMinTensor.entry_op_mul _ _ he, ← QuantumCorep.coeff_apply] at h'
    rw [h', QuantumCorep.coeff_apply]
    refine congrArg (fun x : compactTensor H A => CStarMinTensor.entry e ξ e
      (v.fst x : CStarMinTensor (H →L[ℂ] H) A)) ?_
    refine Subtype.ext ?_
    change CStarMinTensor.tmul (rankOne ℂ (S η) e) (1 : A) =
      CStarMinTensor.tmul S 1 * CStarMinTensor.tmul (rankOne ℂ η e) (1 : A)
    rw [tmul_mul_rankOne, one_mul]

/-- The coefficient of `S ⊗ 1` is `⟪ξ, S η⟫`: conjugate linear in `ξ`, linear in `η`. -/
theorem isMatrixCoefficient_opMultiplier (S : H →L[ℂ] H) (ξ η : H) :
    IsMatrixCoefficient (opMultiplier A S) ξ η (⟪ξ, S η⟫_ℂ • (1 : A)) := by
  refine ⟨fun e => ?_, fun hξ => by simp [hξ]⟩
  refine Subtype.ext ?_
  change CStarMinTensor.tmul (rankOne ℂ e ξ) 1 *
      (CStarMinTensor.tmul S 1 * CStarMinTensor.tmul (rankOne ℂ η e) (1 : A)) =
    CStarMinTensor.tmul (rankOne ℂ e e) (⟪ξ, S η⟫_ℂ • 1)
  rw [tmul_mul_tmul, tmul_mul_tmul, mul_one, mul_one, ContinuousLinearMap.mul_def S, comp_rankOne,
    ContinuousLinearMap.mul_def, rankOne_comp_rankOne, smul_tmul, tmul_smul]

/-- A coefficient is determined by the multiplier and the two vectors. -/
theorem isMatrixCoefficient_unique (v : 𝓜(ℂ, compactTensor H A)) (ξ η : H)
    {c c' : A} (h : IsMatrixCoefficient v ξ η c) (h' : IsMatrixCoefficient v ξ η c') : c = c' := by
  rcases subsingleton_or_nontrivial H with hH | hH
  · rw [h.2 (Subsingleton.elim _ _), h'.2 (Subsingleton.elim _ _)]
  obtain ⟨e, he⟩ := exists_ne (0 : H)
  have h'' := congrArg Subtype.val ((h.1 e).symm.trans (h'.1 e))
  change CStarMinTensor.tmul (rankOne ℂ e e) c = CStarMinTensor.tmul (rankOne ℂ e e) c' at h''
  have h3 : ‖CStarMinTensor.tmul (rankOne ℂ e e) (c - c')‖ = 0 := by
    rw [norm_eq_zero]
    simpa [CStarMinTensor.tmul, TensorProduct.tmul_sub, sub_eq_zero] using h''
  rw [norm_tmul, norm_rankOne] at h3
  rcases mul_eq_zero.1 h3 with h3 | h3
  · simp [he] at h3
  · exact sub_eq_zero.1 (norm_eq_zero.1 h3)

/-- The scalar in the first vector is conjugated. -/
theorem not_isMatrixCoefficient_I :
    ¬IsMatrixCoefficient (opMultiplier ℂ (1 : Vec 1 →L[ℂ] Vec 1))
      (Complex.I • EuclideanSpace.single 0 1) (EuclideanSpace.single 0 1) Complex.I := by
  intro h
  have h' := isMatrixCoefficient_unique _ _ _ h
    (isMatrixCoefficient_opMultiplier (A := ℂ) (1 : Vec 1 →L[ℂ] Vec 1) _ _)
  simp [Complex.ext_iff] at h'
  norm_num at h'

/-- The coefficients of a matrix on the standard basis are its entries. -/
theorem isMatrixCoefficient_matrixMultiplier (v : Matrix (Fin m) (Fin m) A) (k l : Fin m) :
    IsMatrixCoefficient (matrixMultiplier v) (EuclideanSpace.single k 1)
      (EuclideanSpace.single l 1) (v k l) := by
  refine ⟨fun e => ?_, fun hk => absurd hk (by simp)⟩
  refine Subtype.ext ?_
  change CStarMinTensor.tmul (rankOne ℂ e (EuclideanSpace.single k (1 : ℂ))) 1 *
      (elem v * CStarMinTensor.tmul (rankOne ℂ (EuclideanSpace.single l (1 : ℂ)) e) (1 : A)) =
    CStarMinTensor.tmul (rankOne ℂ e e) (v k l)
  simp only [elem, Finset.sum_mul, Finset.mul_sum, tmul_mul_tmul, one_mul, mul_one,
    ContinuousLinearMap.mul_def, comp_rankOne, unit]
  rw [Finset.sum_eq_single k, Finset.sum_eq_single l]
  · simp
  · intro j _ hj
    simp [hj, EuclideanSpace.inner_single_left, CStarMinTensor.tmul]
  · simp
  · intro i _ hi
    refine Finset.sum_eq_zero fun j _ => ?_
    rcases eq_or_ne j l with rfl | hjl <;>
      simp [*, Ne.symm hi, EuclideanSpace.inner_single_left, CStarMinTensor.tmul]
  · simp

end CorepresentationSanity

end
