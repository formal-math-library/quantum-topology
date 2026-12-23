import Canon.Lemmas.Analysis.CStarAlgebra.MinTensorNorm
import Canon.QuantumGroup.FreeOrthogonal
import Canon.QuantumGroup.SUq
import Mathlib.Analysis.CStarAlgebra.CStarMatrix
import Mathlib.Data.Matrix.Reflection

/-!
# Tests of `SU_q(2)`
-/

noncomputable section

namespace SUqSanity

open Matrix CompactMatrixQuantumGroup CompactMatrixQuantumGroup.SUq
open scoped ComplexOrder

variable (q : ℝ) (hq : q ≠ 0)

/-- The generator `α`. -/
def alpha : (SUq q hq).carrier := (SUq q hq).fund 0 0

/-- The generator `γ`. -/
def gamma : (SUq q hq).carrier := (SUq q hq).fund 1 0

/-- The shape of the fundamental matrix: `u = !![α, -q γ*; γ, α*]`. -/
theorem fund_shape :
    (SUq q hq).fund 0 1 = -((q : ℂ) • star (gamma q hq)) ∧
      (SUq q hq).fund 1 1 = star (alpha q hq) :=
  ⟨rfl, rfl⟩

/-- Woronowicz's relations `α*α + γ*γ = 1`, `αα* + q²γγ* = 1`, `γ*γ = γγ*`. -/
theorem relations_spec :
    star (alpha q hq) * alpha q hq + star (gamma q hq) * gamma q hq = 1 ∧
      alpha q hq * star (alpha q hq) +
        (q : ℂ) ^ 2 • (star (gamma q hq) * gamma q hq) = 1 ∧
      star (gamma q hq) * gamma q hq = gamma q hq * star (gamma q hq) := by
  obtain ⟨h1, h2⟩ := Unitary.mem_iff.1 (SUq q hq).fund_mem_unitary
  have e00 := congrFun (congrFun h1 0) 0
  have f00 := congrFun (congrFun h2 0) 0
  have f11 := congrFun (congrFun h2 1) 1
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply, Matrix.one_apply_eq]
    at e00 f00 f11
  rw [(fund_shape q hq).1] at f00
  rw [(fund_shape q hq).2] at f11
  refine ⟨e00, ?_, ?_⟩
  · rw [← f00]
    congr 1
    simp [smul_smul, sq, Complex.conj_ofReal, -Complex.coe_smul, gamma]
  · rw [star_star] at f11
    refine add_left_cancel (a := star (alpha q hq) * alpha q hq) (e00.trans ?_)
    rw [add_comm]
    exact f11.symm

/-- Woronowicz's commutation rules `α γ = q γ α` and `α γ* = q γ* α`. -/
theorem commutation_spec :
    alpha q hq * gamma q hq = (q : ℂ) • (gamma q hq * alpha q hq) ∧
      alpha q hq * star (gamma q hq) = (q : ℂ) • (star (gamma q hq) * alpha q hq) := by
  obtain ⟨h1, h2⟩ := Unitary.mem_iff.1 (SUq q hq).fund_mem_unitary
  have e10 := congrFun (congrFun h1 1) 0
  have f01 := congrFun (congrFun h2 0) 1
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply] at e10 f01
  rw [(fund_shape q hq).1, (fund_shape q hq).2, Matrix.one_apply_ne (by decide)] at e10 f01
  constructor
  · simp [Complex.conj_ofReal, -Complex.coe_smul] at e10
    exact (neg_add_eq_zero.1 e10).symm
  · simp [-Complex.coe_smul] at f01
    exact eq_of_sub_eq_zero ((sub_eq_add_neg _ _).trans f01)

/-- The comultiplication: `Δ α = α ⊗ α - q γ* ⊗ γ` and `Δ γ = γ ⊗ α + α* ⊗ γ`. -/
theorem comul_alpha_gamma :
    (SUq q hq).comul (alpha q hq) = CStarMinTensor.tmul (alpha q hq) (alpha q hq) -
        (q : ℂ) • CStarMinTensor.tmul (star (gamma q hq)) (gamma q hq) ∧
      (SUq q hq).comul (gamma q hq) = CStarMinTensor.tmul (gamma q hq) (alpha q hq) +
        CStarMinTensor.tmul (star (alpha q hq)) (gamma q hq) := by
  constructor
  · refine ((SUq q hq).comul_fund 0 0).trans ?_
    rw [Fin.sum_univ_two, (fund_shape q hq).1, CStarMinTensor.neg_tmul, CStarMinTensor.smul_tmul,
      ← sub_eq_add_neg]
    rfl
  · refine ((SUq q hq).comul_fund 1 0).trans ?_
    rw [Fin.sum_univ_two, (fund_shape q hq).2]
    rfl

/-- The universal property: a pair whose matrix is unitary gives a homomorphism, and only one. -/
theorem existsUnique_hom {B : Type} [CStarAlgebra B] (a c : B)
    (h : !![a, -((q : ℂ) • star c); c, star a] ∈ unitary (Matrix (Fin 2) (Fin 2) B)) :
    ∃! φ : (SUq q hq).carrier →⋆ₐ[ℂ] B, φ (alpha q hq) = a ∧ φ (gamma q hq) = c := by
  have h' := (eval_relations_iff q ![a, c]).2 h
  refine ⟨UniversalCStarAlgebra.lift _ _ h',
    ⟨UniversalCStarAlgebra.lift_gen _ _ h' 0, UniversalCStarAlgebra.lift_gen _ _ h' 1⟩,
    fun φ hφ => UniversalCStarAlgebra.hom_ext _ fun x => ?_⟩
  refine Eq.trans ?_ (UniversalCStarAlgebra.lift_gen _ _ h' x).symm
  fin_cases x
  exacts [hφ.1, hφ.2]

/-- `SU_q(2)` is `A_o(F_q)` for `F_q = !![0, 1; -q⁻¹, 0]`, with the fundamental matrices
corresponding. -/
theorem exists_iso_freeOrthogonal (F : GL (Fin 2) ℂ)
    (hF : (F : Matrix (Fin 2) (Fin 2) ℂ) = !![0, 1; -(q : ℂ)⁻¹, 0]) :
    ∃ (φ : (SUq q hq).carrier →⋆ₐ[ℂ] (freeOrthogonal F).carrier)
      (ψ : (freeOrthogonal F).carrier →⋆ₐ[ℂ] (SUq q hq).carrier),
      (∀ x, ψ (φ x) = x) ∧ (∀ y, φ (ψ y) = y) ∧
        ∀ i j, φ ((SUq q hq).fund i j) = (freeOrthogonal F).fund i j := by
  have hq' : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hq
  obtain ⟨hu, hrel⟩ := FreeOrthogonal.fundMatrix_spec F
  set w := FreeOrthogonal.fundMatrix F
  have h00 := congrFun (congrFun hrel 0) 0
  have h01 := congrFun (congrFun hrel 0) 1
  simp [FreeOrthogonal.scalar, hF, Matrix.mul_apply, Fin.sum_univ_two,
    Algebra.algebraMap_eq_smul_one, -Complex.coe_smul] at h00 h01
  have hw : w = SUq.twoByTwo q (w 0 0) (w 1 0) := by
    ext i j
    fin_cases i <;> fin_cases j
    · rfl
    · change w 0 1 = -((q : ℂ) • star (w 1 0))
      rw [← h00, smul_neg, neg_neg, smul_smul, mul_inv_cancel₀ hq', one_smul]
    · rfl
    · change w 1 1 = star (w 0 0)
      rw [h01, star_star]
  have hs : ∀ r ∈ FreeOrthogonal.relations F, FreeStarAlgebra.eval
      (fun p : Fin 2 × Fin 2 => (SUq q hq).fund p.1 p.2) r = 0 := by
    refine (FreeOrthogonal.eval_relations_iff F _).2 ⟨(SUq q hq).fund_mem_unitary, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [FreeOrthogonal.scalar, hF, Matrix.mul_apply, Fin.sum_univ_two, hq', smul_smul,
        Algebra.algebraMap_eq_smul_one, Complex.conj_ofReal, (fund_shape q hq).1,
        (fund_shape q hq).2, gamma, alpha, -Complex.coe_smul]
  obtain ⟨φ, hφ, -⟩ := existsUnique_hom q hq (w 0 0) (w 1 0) (hw ▸ hu)
  have hφu : ∀ i j, φ ((SUq q hq).fund i j) = w i j := by
    intro i j
    have h := congrFun (congrFun (map_twoByTwo q φ (alpha q hq) (gamma q hq)) i) j
    rw [hφ.1, hφ.2, ← hw] at h
    exact h
  set ψ : (freeOrthogonal F).carrier →⋆ₐ[ℂ] (SUq q hq).carrier :=
    UniversalCStarAlgebra.lift _ _ hs
  have hψ : ∀ i j, ψ (w i j) = (SUq q hq).fund i j := fun i j =>
    UniversalCStarAlgebra.lift_gen _ _ hs (i, j)
  have hleft : ψ.comp φ = StarAlgHom.id ℂ _ :=
    (existsUnique_hom q hq (alpha q hq) (gamma q hq) (SUq q hq).fund_mem_unitary).unique
      ⟨(congrArg ψ hφ.1).trans (hψ 0 0), (congrArg ψ hφ.2).trans (hψ 1 0)⟩ ⟨rfl, rfl⟩
  have hright : φ.comp ψ = StarAlgHom.id ℂ _ := UniversalCStarAlgebra.hom_ext _ fun p =>
    (congrArg φ (hψ p.1 p.2)).trans (hφu p.1 p.2)
  exact ⟨φ, ψ, fun x => DFunLike.congr_fun hleft x, fun y => DFunLike.congr_fun hright y, hφu⟩

/-- **The quantum dimension.**  For `|q| ≤ 1` the deformation parameter of
`F = !![0, 1; -q⁻¹, 0]`, with `F F̄ = -q⁻¹`, is `q`: the fundamental corepresentation of `SU_q(2)`
has the quantum dimension `|q + q⁻¹|`. -/
theorem isDeformationParameter_self (hq1 : q ∈ Set.Icc (-1 : ℝ) 1) (hq0 : q ≠ 0) (F : GL (Fin 2) ℂ)
    (hF : (F : Matrix (Fin 2) (Fin 2) ℂ) = !![0, 1; -(q : ℂ)⁻¹, 0]) :
    IsAdmissibleParameter F (-q⁻¹) ∧ IsDeformationParameter F (-q⁻¹) q ∧
      |((F : Matrix (Fin 2) (Fin 2) ℂ).conjTranspose * (F : Matrix (Fin 2) (Fin 2) ℂ)).trace.re /
        (-q⁻¹)| = |q + q⁻¹| := by
  have ht : ((F : Matrix (Fin 2) (Fin 2) ℂ).conjTranspose *
      (F : Matrix (Fin 2) (Fin 2) ℂ)).trace.re = q⁻¹ * q⁻¹ + 1 := by
    simp [hF, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two, Complex.conj_ofReal]
  have hsum : -(q⁻¹ * q⁻¹ + 1) / (-q⁻¹) = q + q⁻¹ := by field_simp; ring
  refine ⟨?_, ⟨hq1, hq0, by rw [ht]; exact hsum.symm⟩, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [hF, Matrix.mul_apply, Fin.sum_univ_two, Complex.conj_ofReal]
  · rw [ht, ← hsum, neg_div, abs_neg]

/-- The circle of characters: a unit scalar gives a homomorphism with `α ↦ z`, `γ ↦ 0`. -/
theorem exists_character (z : ℂ) (hz : ‖z‖ = 1) :
    ∃ χ : (SUq q hq).carrier →⋆ₐ[ℂ] ℂ, χ (alpha q hq) = z ∧ χ (gamma q hq) = 0 := by
  refine (existsUnique_hom q hq z 0 ?_).exists
  have h1 : (starRingEnd ℂ) z * z = 1 := by rw [Complex.conj_mul', hz]; simp
  have h2 : z * (starRingEnd ℂ) z = 1 := by rw [mul_comm, h1]
  refine Unitary.mem_iff.2 ⟨?_, ?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply, h1, h2]

/-- `γ` is not zero and `SU_q(2)` is not commutative at `q = -1`: there `α` and `γ` can
anticommute. -/
theorem alpha_gamma_anticommute :
    alpha (-1) (neg_ne_zero.2 one_ne_zero) * gamma (-1) (neg_ne_zero.2 one_ne_zero) ≠
      gamma (-1) (neg_ne_zero.2 one_ne_zero) * alpha (-1) (neg_ne_zero.2 one_ne_zero) := by
  set a : CStarMatrix (Fin 2) (Fin 2) ℂ := CStarMatrix.ofMatrix !![(3 / 5 : ℂ), 0; 0, -(3 / 5)]
  set c : CStarMatrix (Fin 2) (Fin 2) ℂ := CStarMatrix.ofMatrix !![0, (4 / 5 : ℂ); 4 / 5, 0]
  have ha : star a = a := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [a, CStarMatrix.star_apply]
  have hc : star c = c := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [c, CStarMatrix.star_apply]
  have h1 : a * a + c * c = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [a, c, CStarMatrix.mul_apply, CStarMatrix.add_apply, Fin.sum_univ_two] <;> norm_num
  have h2 : a * c + c * a = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [a, c, CStarMatrix.mul_apply, CStarMatrix.add_apply, Fin.sum_univ_two] <;> ring
  have h1' : c * c + a * a = 1 := by rw [add_comm, h1]
  have h2' : c * a + a * c = 0 := by rw [add_comm, h2]
  intro h
  obtain ⟨φ, hφa, hφc⟩ := (existsUnique_hom (-1) (neg_ne_zero.2 one_ne_zero) a c (by
    refine Unitary.mem_iff.2 ⟨?_, ?_⟩ <;> ext1 i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply, ha, hc, h1, h2, h1', h2'])).exists
  have h' := congrArg φ h
  rw [map_mul, map_mul, hφa, hφc] at h'
  have h01 := congrFun (congrFun h' 0) 1
  simp [a, c, CStarMatrix.mul_apply, Fin.sum_univ_two] at h01
  norm_num at h01

/-- Only the circle gives characters when `q² ≠ 1`. -/
theorem character_gamma_eq_zero (h2 : q ^ 2 ≠ 1) (χ : (SUq q hq).carrier →⋆ₐ[ℂ] ℂ) :
    χ (gamma q hq) = 0 := by
  obtain ⟨r1, r2, -⟩ := relations_spec q hq
  have hc := congrArg χ (commutation_spec q hq).1
  have e1 := congrArg χ r1
  have e2 := congrArg χ r2
  simp only [map_add, map_mul, map_smul, map_one, map_star, smul_eq_mul] at hc e1 e2
  by_contra hg
  have hq1 : (q : ℂ) ≠ 1 := fun h => h2 (by rw [Complex.ofReal_eq_one.1 h]; norm_num)
  have ha : χ (alpha q hq) = 0 := by
    have : ((q : ℂ) - 1) * (χ (gamma q hq) * χ (alpha q hq)) = 0 := by
      linear_combination -hc
    rcases mul_eq_zero.1 this with h | h
    · exact absurd (sub_eq_zero.1 h) hq1
    · exact (mul_eq_zero.1 h).resolve_left hg
  rw [ha] at e1 e2
  simp only [star_zero, mul_zero, zero_add] at e1 e2
  rw [e1, mul_one] at e2
  exact h2 (by exact_mod_cast e2)

end SUqSanity

end
