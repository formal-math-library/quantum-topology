import Canon.Lemmas.Analysis.CStarAlgebra.MinTensorNorm
import Canon.Lemmas.QuantumGroup.FreeOrthogonal.QParameter
import Canon.QuantumGroup.FreeOrthogonal
import Canon.QuantumGroup.SUq
import Mathlib.Analysis.CStarAlgebra.CStarMatrix
import Mathlib.Data.Matrix.Reflection
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Tests of the free orthogonal quantum groups and their parameters
-/

noncomputable section

namespace FreeOrthogonalSanity

open Matrix CompactMatrixQuantumGroup CompactMatrixQuantumGroup.FreeOrthogonal
open scoped TensorProduct ComplexOrder

variable {n : ℕ} (F : GL (Fin n) ℂ)

/-- The fundamental matrix satisfies `u F = F ū`. -/
theorem fund_mul_F :
    (freeOrthogonal F).fund * (F : Matrix (Fin n) (Fin n) ℂ).map (algebraMap ℂ _) =
      (F : Matrix (Fin n) (Fin n) ℂ).map (algebraMap ℂ _) * (freeOrthogonal F).fund.map star :=
  (fundMatrix_spec F).2

/-- The universal property of `A_o(F)`. -/
theorem existsUnique_hom {B : Type} [CStarAlgebra B] (v : Matrix (Fin n) (Fin n) B)
    (hv : v ∈ unitary (Matrix (Fin n) (Fin n) B))
    (hF : v * (F : Matrix (Fin n) (Fin n) ℂ).map (algebraMap ℂ B) =
      (F : Matrix (Fin n) (Fin n) ℂ).map (algebraMap ℂ B) * v.map star) :
    ∃! φ : (freeOrthogonal F).carrier →⋆ₐ[ℂ] B, ∀ i j, φ ((freeOrthogonal F).fund i j) = v i j := by
  have h := (eval_relations_iff F fun p : Fin n × Fin n => v p.1 p.2).2 ⟨hv, hF⟩
  exact ⟨UniversalCStarAlgebra.lift _ _ h, fun i j => UniversalCStarAlgebra.lift_gen _ _ h (i, j),
    fun φ hφ => UniversalCStarAlgebra.hom_ext _ fun x =>
      (hφ x.1 x.2).trans (UniversalCStarAlgebra.lift_gen _ _ h x).symm⟩

/-- The comultiplication on the generators. -/
theorem comul_fund' (i j : Fin n) : (freeOrthogonal F).comul ((freeOrthogonal F).fund i j) =
    ∑ k, CStarMinTensor.tmul ((freeOrthogonal F).fund i k) ((freeOrthogonal F).fund k j) :=
  (freeOrthogonal F).comul_fund i j

/-- A real orthogonal matrix gives a character of `O⁺(1)`, so `A_o(1)` contains the functions on
the orthogonal group. -/
theorem exists_character (a : Matrix (Fin n) (Fin n) ℂ)
    (ha : a ∈ unitary (Matrix (Fin n) (Fin n) ℂ)) (hreal : a.map star = a) :
    ∃ χ : (freeOrthogonal (1 : GL (Fin n) ℂ)).carrier →⋆ₐ[ℂ] ℂ,
      ∀ i j, χ ((freeOrthogonal (1 : GL (Fin n) ℂ)).fund i j) = a i j := by
  refine (existsUnique_hom (1 : GL (Fin n) ℂ) a ha ?_).exists
  rw [hreal, Units.val_one, Matrix.map_one _ (map_zero _) (map_one _), one_mul, mul_one]

/-- The reflection exchanging the two coordinates. -/
def swapMat : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]

/-- The reflection in the first axis. -/
def flipMat : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]

theorem swapMat_spec : swapMat ∈ unitary (Matrix (Fin 2) (Fin 2) ℂ) ∧ swapMat.map star = swapMat := by
  refine ⟨Unitary.mem_iff.2 ⟨?_, ?_⟩, ?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [swapMat, Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply]

theorem flipMat_spec : flipMat ∈ unitary (Matrix (Fin 2) (Fin 2) ℂ) ∧ flipMat.map star = flipMat := by
  refine ⟨Unitary.mem_iff.2 ⟨?_, ?_⟩, ?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [flipMat, Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply]

/-- `O⁺(1)` in two dimensions is not cocommutative: the two orders of the legs differ. -/
theorem comul_ne_opposite :
    (freeOrthogonal (1 : GL (Fin 2) ℂ)).comul ((freeOrthogonal (1 : GL (Fin 2) ℂ)).fund 0 1) ≠
      ∑ k, CStarMinTensor.tmul ((freeOrthogonal (1 : GL (Fin 2) ℂ)).fund k 1)
        ((freeOrthogonal (1 : GL (Fin 2) ℂ)).fund 0 k) := by
  intro h
  obtain ⟨χ, hχ⟩ := exists_character swapMat swapMat_spec.1 swapMat_spec.2
  obtain ⟨ψ, hψ⟩ := exists_character flipMat flipMat_spec.1 flipMat_spec.2
  rw [(freeOrthogonal (1 : GL (Fin 2) ℂ)).comul_fund] at h
  simp only [CStarMinTensor.tmul, ← map_sum] at h
  have h' := congrArg (fun x => TensorProduct.lid ℂ ℂ
    (TensorProduct.map χ.toAlgHom.toLinearMap ψ.toAlgHom.toLinearMap x))
    (CStarMinTensor.ofAlgTensor_injective h)
  simp [Fin.sum_univ_two, hχ, hψ, swapMat, flipMat] at h'
  norm_num at h'

/-- `A_o(1)` in two dimensions is not commutative: the free product of two groups of order two
is a quotient. -/
theorem not_commutative :
    (freeOrthogonal (1 : GL (Fin 2) ℂ)).fund 0 0 * (freeOrthogonal (1 : GL (Fin 2) ℂ)).fund 1 1 ≠
      (freeOrthogonal (1 : GL (Fin 2) ℂ)).fund 1 1 *
        (freeOrthogonal (1 : GL (Fin 2) ℂ)).fund 0 0 := by
  set a : CStarMatrix (Fin 2) (Fin 2) ℂ := CStarMatrix.ofMatrix swapMat
  set b : CStarMatrix (Fin 2) (Fin 2) ℂ := CStarMatrix.ofMatrix flipMat
  have ha : star a = a := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [a, swapMat, CStarMatrix.star_apply]
  have hb : star b = b := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [b, flipMat, CStarMatrix.star_apply]
  have haa : a * a = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [a, swapMat, CStarMatrix.mul_apply, Fin.sum_univ_two]
  have hbb : b * b = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [b, flipMat, CStarMatrix.mul_apply, Fin.sum_univ_two]
  set v : Matrix (Fin 2) (Fin 2) (CStarMatrix (Fin 2) (Fin 2) ℂ) := Matrix.diagonal ![a, b]
  have hstar : v.map star = v := by
    rw [Matrix.diagonal_map (star_zero _)]
    congr 1
    funext i
    fin_cases i <;> simp [ha, hb]
  have hvv : v * v = 1 := by
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    funext i
    fin_cases i <;> simp [haa, hbb]
  have hv : star v = v := by
    rw [Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose]
    congr 1
    funext i
    fin_cases i <;> simp [ha, hb]
  intro h
  obtain ⟨φ, hφ⟩ := (existsUnique_hom (1 : GL (Fin 2) ℂ) v
    (Unitary.mem_iff.2 ⟨by rw [hv, hvv], by rw [hv, hvv]⟩)
    (by rw [hstar, Units.val_one, Matrix.map_one _ (map_zero _) (map_one _), one_mul, mul_one])).exists
  have h' := congrArg φ h
  rw [map_mul, map_mul, hφ, hφ] at h'
  have h01 := congrFun (congrFun h' 0) 1
  simp [v, a, b, swapMat, flipMat, CStarMatrix.mul_apply, Fin.sum_univ_two] at h01
  norm_num at h01

/-- The matrix `!![0, 1; -2, 0]`. -/
def example₂ : GL (Fin 2) ℂ where
  val := !![0, 1; -2, 0]
  inv := !![0, -1/2; 1, 0]
  val_inv := by ext i j; fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two]
  inv_val := by ext i j; fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two]

/-- `!![0, 1; -2, 0]` is admissible with `c = -2`. -/
theorem isAdmissible_example₂ : IsAdmissibleParameter example₂ (-2) := by
  unfold IsAdmissibleParameter
  ext i j
  fin_cases i <;> fin_cases j <;> simp [example₂, Matrix.mul_apply, Fin.sum_univ_two, Complex.conj_ofNat]

/-- Its deformation parameter is `1/2`, as `Tr(F* F) = 5`. -/
theorem isDeformation_example₂ : IsDeformationParameter example₂ (-2) (1 / 2) := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  have h : (((example₂ : Matrix (Fin 2) (Fin 2) ℂ)).conjTranspose *
      (example₂ : Matrix (Fin 2) (Fin 2) ℂ)).trace.re = 5 := by
    simp [example₂, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two]
    norm_num
  rw [h]
  norm_num

/-- The parameter lies in `[-1,1]`: `2`, the other root, is none. -/
theorem not_isDeformation_two : ¬IsDeformationParameter example₂ (-2) 2 := fun h => by
  have := h.1.2
  norm_num at this

/-- For `0 < |q| ≤ 1` the matrix `!![0, 1; -q⁻¹, 0]` of `SU_q(2)` is admissible with `c = -q⁻¹`
and has the parameter `q`. -/
theorem parameters_SUq (q : ℝ) (hq : q ∈ Set.Icc (-1) 1) (hq0 : q ≠ 0) (F : GL (Fin 2) ℂ)
    (hF : (F : Matrix (Fin 2) (Fin 2) ℂ) = !![0, 1; -(q : ℂ)⁻¹, 0]) :
    IsAdmissibleParameter F (-q⁻¹) ∧ IsDeformationParameter F (-q⁻¹) q := by
  refine ⟨?_, hq, hq0, ?_⟩
  · unfold IsAdmissibleParameter
    rw [hF]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, Complex.conj_ofReal]
  · have h : ((F : Matrix (Fin 2) (Fin 2) ℂ).conjTranspose *
        (F : Matrix (Fin 2) (Fin 2) ℂ)).trace.re = 1 + q⁻¹ * q⁻¹ := by
      rw [hF, ← Complex.ofReal_inv]
      simp [Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two]
      ring
    rw [h]
    field_simp

/-- The identity has `c = 1` and parameter `-1`. -/
theorem parameters_one :
    IsAdmissibleParameter (1 : GL (Fin 2) ℂ) 1 ∧
      IsDeformationParameter (1 : GL (Fin 2) ℂ) 1 (-1) := by
  refine ⟨?_, by norm_num, by norm_num, ?_⟩
  · unfold IsAdmissibleParameter
    simp [Matrix.map_one]
  · norm_num [Matrix.trace_one]

/-- The adjoint in `Tr(F* F)`: a phase on the diagonal leaves the parameter `-1` unchanged, which
a transpose in place of the adjoint would not. -/
theorem isDeformation_phase (D : GL (Fin 2) ℂ)
    (hD : (D : Matrix (Fin 2) (Fin 2) ℂ) = !![Complex.I, 0; 0, 1]) :
    IsDeformationParameter D 1 (-1) := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  rw [hD]
  simp [Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two]

/-- `c` is the constant of `F F̄`, with its sign. -/
theorem not_isAdmissible_example₂ : ¬IsAdmissibleParameter example₂ 2 := fun h => by
  have h00 := congrFun (congrFun h 0) 0
  simp [example₂, Matrix.mul_apply, Fin.sum_univ_two, Complex.conj_ofNat] at h00
  norm_num at h00

/-- A diagonal matrix with two moduli is not admissible. -/
theorem not_isAdmissible_diagonal (D : GL (Fin 2) ℂ)
    (hD : (D : Matrix (Fin 2) (Fin 2) ℂ) = !![1, 0; 0, 2]) (c : ℝ) :
    ¬IsAdmissibleParameter D c := fun h => by
  unfold IsAdmissibleParameter at h
  rw [hD] at h
  have h00 := congrFun (congrFun h 0) 0
  have h11 := congrFun (congrFun h 1) 1
  simp [Matrix.mul_apply, Fin.sum_univ_two, Complex.conj_ofNat] at h00 h11
  rw [← h00] at h11
  norm_num at h11

/-- The conjugation in `F F̄`: phases on the diagonal are admissible, with constant `1`. -/
theorem isAdmissible_phase (D : GL (Fin 2) ℂ)
    (hD : (D : Matrix (Fin 2) (Fin 2) ℂ) = !![Complex.I, 0; 0, 1]) : IsAdmissibleParameter D 1 := by
  unfold IsAdmissibleParameter
  rw [hD]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- The constant of an admissible matrix is not zero. -/
theorem ne_zero_of_isAdmissible [NeZero n] (c : ℝ) (h : IsAdmissibleParameter F c) : c ≠ 0 := by
  rintro rfl
  unfold IsAdmissibleParameter at h
  rw [Complex.ofReal_zero, zero_smul] at h
  have h' : (F : Matrix (Fin n) (Fin n) ℂ).map star = 0 :=
    F.isUnit.mul_left_cancel (by rw [h, mul_zero])
  have hF : (F : Matrix (Fin n) (Fin n) ℂ) = 0 :=
    Matrix.map_injective star_injective (h'.trans (Matrix.map_zero _ (star_zero ℂ)).symm)
  exact F.ne_zero hF

/-- With `0` for the constant there is no parameter, not even the junk value `0`. -/
theorem not_isDeformation_zero (q : ℝ) : ¬IsDeformationParameter F 0 q := by
  rintro ⟨-, hq, h⟩
  rw [div_zero] at h
  have h1 := congrArg (· * q) h
  simp only [add_mul, inv_mul_cancel₀ hq, zero_mul] at h1
  nlinarith [mul_self_nonneg q]

/-- An admissible matrix of size at least two has exactly one deformation parameter. -/
theorem existsUnique_isDeformation (hn : 2 ≤ n) (c : ℝ) (h : IsAdmissibleParameter F c) :
    ∃! q : ℝ, IsDeformationParameter F c q := by
  have : NeZero n := ⟨by omega⟩
  obtain ⟨q, hq, hu⟩ := FreeOrth.existsUnique_qParameter hn (ne_zero_of_isAdmissible F c h) h
  exact ⟨q, ⟨hq.1, hq.2.1, hq.2.2⟩, fun p hp => hu p ⟨hp.1, hp.2.1, hp.2.2⟩⟩

/-- For `F = !![0, 1; -2, 0]` the fundamental matrix has the shape `!![α, -q γ*; γ, α*]` of
`SU_q(2)` at the deformation parameter `q = 1/2` of `F`. -/
theorem fund_relations_example₂ :
    (freeOrthogonal example₂).fund 1 1 = star ((freeOrthogonal example₂).fund 0 0) ∧
      (freeOrthogonal example₂).fund 0 1 =
        -((1 / 2 : ℂ) • star ((freeOrthogonal example₂).fund 1 0)) := by
  have hF : (example₂ : Matrix (Fin 2) (Fin 2) ℂ) = !![0, 1; -2, 0] := rfl
  have h00 := congrFun (congrFun (fund_mul_F example₂) 0) 0
  have h01 := congrFun (congrFun (fund_mul_F example₂) 0) 1
  simp [hF, Matrix.mul_apply, Fin.sum_univ_two, Algebra.algebraMap_eq_smul_one] at h00 h01
  refine ⟨by rw [h01, star_star], ?_⟩
  rw [← h00, smul_neg, neg_neg, smul_smul]
  norm_num

/-- An `F` that is not the identity: for `F = diag(1, ā²)` with `|a| = 1` the matrix
`!![0, a; ā, 0]` is a character of `O⁺(F)`. -/
theorem exists_character_diag (a : ℂ) (ha : a * star a = 1) (D : GL (Fin 2) ℂ)
    (hD : (D : Matrix (Fin 2) (Fin 2) ℂ) = !![1, 0; 0, star a * star a]) :
    ∃ χ : (freeOrthogonal D).carrier →⋆ₐ[ℂ] ℂ,
      χ ((freeOrthogonal D).fund 0 0) = 0 ∧ χ ((freeOrthogonal D).fund 0 1) = a := by
  have ha' : (starRingEnd ℂ) a * a = 1 := by rw [mul_comm]; exact ha
  have ha'' : a * (starRingEnd ℂ) a = 1 := ha
  obtain ⟨χ, hχ⟩ := (existsUnique_hom D (!![0, a; star a, 0] : Matrix (Fin 2) (Fin 2) ℂ)
    (Unitary.mem_iff.2 ⟨by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply, ha', ha''], by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply, ha', ha'']⟩)
    (by
      rw [hD]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two] <;>
        first
          | linear_combination ((starRingEnd ℂ) a) * ha''
          | linear_combination (-(starRingEnd ℂ) a) * ha'')).exists
  exact ⟨χ, hχ 0 0, hχ 0 1⟩

/-- Scaling `F` by `z` multiplies the constant by `|z|²`. -/
theorem isAdmissible_smul (G : GL (Fin n) ℂ) (z : ℂ) (c : ℝ) (h : IsAdmissibleParameter F c)
    (hG : (G : Matrix (Fin n) (Fin n) ℂ) = z • (F : Matrix (Fin n) (Fin n) ℂ)) :
    IsAdmissibleParameter G (Complex.normSq z * c) := by
  unfold IsAdmissibleParameter at h ⊢
  have hs : ((z • (F : Matrix (Fin n) (Fin n) ℂ))).map star =
      star z • (F : Matrix (Fin n) (Fin n) ℂ).map star :=
    Matrix.ext fun i j => by simp
  rw [hG, hs, Matrix.smul_mul, Matrix.mul_smul, h, smul_smul, smul_smul, Complex.ofReal_mul,
    Complex.star_def, Complex.mul_conj]

/-- The constant is unchanged when `F` becomes `v F vᵀ` for a unitary `v`. -/
theorem isAdmissible_congr (G : GL (Fin n) ℂ) (v : Matrix (Fin n) (Fin n) ℂ)
    (hv : v ∈ unitary (Matrix (Fin n) (Fin n) ℂ)) (c : ℝ) (h : IsAdmissibleParameter F c)
    (hG : (G : Matrix (Fin n) (Fin n) ℂ) = v * (F : Matrix (Fin n) (Fin n) ℂ) * v.transpose) :
    IsAdmissibleParameter G c := by
  unfold IsAdmissibleParameter at h ⊢
  obtain ⟨hv₁, hv₂⟩ := Unitary.mem_iff.1 hv
  have hconj : v.transpose * v.map star = 1 := by
    have h' := congrArg Matrix.transpose hv₁
    rw [Matrix.transpose_mul, Matrix.transpose_one, Matrix.star_eq_conjTranspose] at h'
    exact h'
  have hmap : (v * (F : Matrix (Fin n) (Fin n) ℂ) * v.transpose).map star =
      v.map star * (F : Matrix (Fin n) (Fin n) ℂ).map star * star v := by
    change (v * (F : Matrix (Fin n) (Fin n) ℂ) * v.transpose).map (starRingEnd ℂ) = _
    rw [Matrix.map_mul, Matrix.map_mul]
    rfl
  rw [hG, hmap]
  calc v * (F : Matrix (Fin n) (Fin n) ℂ) * v.transpose *
        (v.map star * (F : Matrix (Fin n) (Fin n) ℂ).map star * star v)
      = v * ((F : Matrix (Fin n) (Fin n) ℂ) * ((v.transpose * v.map star) *
          (F : Matrix (Fin n) (Fin n) ℂ).map star)) * star v := by
        simp only [Matrix.mul_assoc]
    _ = _ := by rw [hconj, Matrix.one_mul, h, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hv₂]

/-- The invariant vector `t_F = ∑ i, e_i ⊗ F e_i`: it is fixed by `u ⊗ u`. -/
theorem fund_tensor_invariant (i j : Fin n) :
    ∑ k, (freeOrthogonal F).fund i k *
        ∑ l, (freeOrthogonal F).fund j l *
          algebraMap ℂ (freeOrthogonal F).carrier ((F : Matrix (Fin n) (Fin n) ℂ) l k) =
      algebraMap ℂ (freeOrthogonal F).carrier ((F : Matrix (Fin n) (Fin n) ℂ) j i) := by
  have h : ∀ k, ∑ l, (freeOrthogonal F).fund j l *
      algebraMap ℂ (freeOrthogonal F).carrier ((F : Matrix (Fin n) (Fin n) ℂ) l k) =
      ∑ m, algebraMap ℂ (freeOrthogonal F).carrier ((F : Matrix (Fin n) (Fin n) ℂ) j m) *
        star ((freeOrthogonal F).fund m k) := fun k => by
    simpa [Matrix.mul_apply] using congrFun (congrFun (fund_mul_F F) j) k
  have hu : ∀ m, ∑ k, (freeOrthogonal F).fund i k * star ((freeOrthogonal F).fund m k) =
      (1 : Matrix (Fin n) (Fin n) (freeOrthogonal F).carrier) i m := fun m => by
    rw [← (Unitary.mem_iff.1 (freeOrthogonal F).fund_mem_unitary).2, Matrix.mul_apply]
    rfl
  simp only [h, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [Algebra.left_comm, ← Finset.mul_sum, hu]
  simp [Matrix.one_apply]

/-- For real `q ≠ 0` and `F = !![0, 1; -q⁻¹, 0]` the quantum group `O⁺(F)` is `SU_q(2)`: the
algebras are isomorphic by the fundamental matrices. -/
theorem exists_starAlgEquiv_SUq (q : ℝ) (hq : q ≠ 0) (G : GL (Fin 2) ℂ)
    (hG : (G : Matrix (Fin 2) (Fin 2) ℂ) = !![0, 1; -(q : ℂ)⁻¹, 0]) :
    ∃ e : (freeOrthogonal G).carrier ≃⋆ₐ[ℂ] (SUq q hq).carrier,
      ∀ i j, e ((freeOrthogonal G).fund i j) = (SUq q hq).fund i j := by
  have hq' : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hq
  have hS : (SUq q hq).fund = SUq.twoByTwo q ((SUq q hq).fund 0 0) ((SUq q hq).fund 1 0) := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  obtain ⟨φ, hφ⟩ := (existsUnique_hom G (SUq q hq).fund (SUq q hq).fund_mem_unitary (by
    rw [hG, hS]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [SUq.twoByTwo, Matrix.mul_apply, Fin.sum_univ_two, Algebra.algebraMap_eq_smul_one,
        smul_smul, hq', Complex.conj_ofReal, -Complex.coe_smul])).exists
  have h00 := congrFun (congrFun (fund_mul_F G) 0) 0
  have h01 := congrFun (congrFun (fund_mul_F G) 0) 1
  simp [hG, Matrix.mul_apply, Fin.sum_univ_two, Algebra.algebraMap_eq_smul_one] at h00 h01
  have hA : SUq.twoByTwo q ((freeOrthogonal G).fund 0 0) ((freeOrthogonal G).fund 1 0) =
      (freeOrthogonal G).fund := by
    ext i j
    fin_cases i <;> fin_cases j
    · rfl
    · simp [SUq.twoByTwo, ← h00, smul_smul, hq', -Complex.coe_smul]
    · rfl
    · simp [SUq.twoByTwo, h01]
  have hb : ∀ r ∈ SUq.relations q, FreeStarAlgebra.eval
      ![(freeOrthogonal G).fund 0 0, (freeOrthogonal G).fund 1 0] r = 0 :=
    (SUq.eval_relations_iff q _).2 (hA.symm ▸ (freeOrthogonal G).fund_mem_unitary)
  set ψ : (SUq q hq).carrier →⋆ₐ[ℂ] (freeOrthogonal G).carrier :=
    UniversalCStarAlgebra.lift (SUq.isBoundedRelations q) _ hb
  have hψ : ∀ i j, ψ ((SUq q hq).fund i j) = (freeOrthogonal G).fund i j := fun i j => by
    have h := SUq.map_twoByTwo q ψ ((SUq q hq).fund 0 0) ((SUq q hq).fund 1 0)
    rw [← hS, show ψ ((SUq q hq).fund 0 0) = (freeOrthogonal G).fund 0 0 from
        UniversalCStarAlgebra.lift_gen _ _ hb 0,
      show ψ ((SUq q hq).fund 1 0) = (freeOrthogonal G).fund 1 0 from
        UniversalCStarAlgebra.lift_gen _ _ hb 1, hA] at h
    exact congrFun (congrFun h i) j
  have h₁ : ψ.comp φ = StarAlgHom.id ℂ _ :=
    UniversalCStarAlgebra.hom_ext _ fun x =>
      (congrArg ψ (hφ x.1 x.2)).trans (hψ x.1 x.2)
  have h₂ : φ.comp ψ = StarAlgHom.id ℂ _ :=
    UniversalCStarAlgebra.hom_ext _ (Fin.forall_fin_two.2
      ⟨(congrArg φ (hψ 0 0)).trans (hφ 0 0), (congrArg φ (hψ 1 0)).trans (hφ 1 0)⟩)
  exact ⟨StarAlgEquiv.ofStarAlgHom φ ψ h₁ h₂, hφ⟩

end FreeOrthogonalSanity

end
