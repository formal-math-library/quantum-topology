import Canon.Lemmas.QuantumGroup.SUqGenerator
import Canon.Lemmas.QuantumGroup.SUqRelations
import Canon.QuantumGroup.SUq.Algebra
import Canon.QuantumGroup.SUq.Sanity

/-!
# Tests of the C*-algebra of `SU_q(2)`
-/

noncomputable section

namespace SUqAlgebraSanity

open CompactMatrixQuantumGroup
open scoped TensorProduct CStarAlgebra

variable (q : ℝ)

/-- For `q ≠ 0` it is the algebra of the quantum group `SU_q(2)`. -/
theorem carrier_SUq (hq : q ≠ 0) : (SUq q hq).carrier = SUqAlgebra q := rfl

/-- The matrices agree. -/
theorem fund_SUq (hq : q ≠ 0) (i j : Fin 2) : (SUq q hq).fund i j = SUqAlgebra.fund q i j := rfl

/-- The shape of the matrix: `!![α, -q γ*; γ, α*]`. -/
theorem fund_shape :
    SUqAlgebra.fund q = !![SUqAlgebra.fund q 0 0, -((q : ℂ) • star (SUqAlgebra.fund q 1 0));
      SUqAlgebra.fund q 1 0, star (SUqAlgebra.fund q 0 0)] :=
  Matrix.ext fun i j => by fin_cases i <;> fin_cases j <;> rfl

/-- The matrix is unitary. -/
theorem fund_mem_unitary :
    SUqAlgebra.fund q ∈ unitary (Matrix (Fin 2) (Fin 2) (SUqAlgebra q)) :=
  SUq.fundMatrix_mem_unitary q

/-- The universal property, for every real `q`. -/
theorem existsUnique_hom {B : Type} [CStarAlgebra B] (a c : B)
    (h : !![a, -((q : ℂ) • star c); c, star a] ∈ unitary (Matrix (Fin 2) (Fin 2) B)) :
    ∃! φ : SUqAlgebra q →⋆ₐ[ℂ] B,
      φ (SUqAlgebra.fund q 0 0) = a ∧ φ (SUqAlgebra.fund q 1 0) = c := by
  have h' := (SUq.eval_relations_iff q ![a, c]).2 h
  refine ⟨UniversalCStarAlgebra.lift _ _ h',
    ⟨UniversalCStarAlgebra.lift_gen _ _ h' 0, UniversalCStarAlgebra.lift_gen _ _ h' 1⟩,
    fun φ hφ => UniversalCStarAlgebra.hom_ext _ fun x => ?_⟩
  refine Eq.trans ?_ (UniversalCStarAlgebra.lift_gen _ _ h' x).symm
  fin_cases x
  exacts [hφ.1, hφ.2]

/-- The algebra is not zero: the characters with `γ = 0` give the circle. -/
theorem exists_character (z : ℂ) (hz : ‖z‖ = 1) :
    ∃ χ : SUqAlgebra q →⋆ₐ[ℂ] ℂ,
      χ (SUqAlgebra.fund q 0 0) = z ∧ χ (SUqAlgebra.fund q 1 0) = 0 := by
  refine (existsUnique_hom q z 0 ?_).exists
  refine Unitary.mem_iff.2 ⟨?_, ?_⟩ <;>
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply, Complex.mul_conj',
        Complex.conj_mul', hz]

/-- At `q = 1` the matrix `!![0, -1; 1, 0]` of `SU(2)` is a character. -/
theorem exists_character_one :
    ∃ χ : SUqAlgebra 1 →⋆ₐ[ℂ] ℂ,
      χ (SUqAlgebra.fund 1 0 0) = 0 ∧ χ (SUqAlgebra.fund 1 1 0) = 1 := by
  refine (existsUnique_hom 1 0 1 ?_).exists
  refine Unitary.mem_iff.2 ⟨?_, ?_⟩ <;>
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply]

/-- The comultiplication of `SU_q(2)` takes the standard values. -/
theorem hasComulFormulas_comul (hq : q ≠ 0) :
    SUqAlgebra.HasComulFormulas q (SUq q hq).comul :=
  SUqSanity.comul_alpha_gamma q hq

/-- The formulas determine the homomorphism. -/
theorem hasComulFormulas_unique
    {Δ Δ' : SUqAlgebra q →⋆ₐ[ℂ] CStarMinTensor (SUqAlgebra q) (SUqAlgebra q)}
    (h : SUqAlgebra.HasComulFormulas q Δ) (h' : SUqAlgebra.HasComulFormulas q Δ') : Δ = Δ' :=
  UniversalCStarAlgebra.hom_ext _
    (Fin.forall_fin_two.2 ⟨h.1.trans h'.1.symm, h.2.trans h'.2.symm⟩)

/-- `a ↦ a ⊗ 1` does not take these values. -/
theorem not_hasComulFormulas_inl :
    ¬SUqAlgebra.HasComulFormulas q (CStarMinTensor.inl (SUqAlgebra q) (SUqAlgebra q)) := by
  rintro ⟨h, -⟩
  obtain ⟨χ, hχ, hχ'⟩ := exists_character q 1 (by simp)
  obtain ⟨ψ, hψ, hψ'⟩ := exists_character q Complex.I (by simp)
  simp only [CStarMinTensor.inl_apply, CStarMinTensor.tmul, ← map_smul, ← map_sub] at h
  have h' := congrArg (fun x => TensorProduct.lid ℂ ℂ
    (TensorProduct.map χ.toAlgHom.toLinearMap ψ.toAlgHom.toLinearMap x))
    (CStarMinTensor.ofAlgTensor_injective h)
  simp [hχ, hψ, hψ'] at h'
  simp [Complex.ext_iff] at h'

/-- The legs cannot be exchanged. -/
theorem comul_ne_opposite :
    (SUq 1 one_ne_zero).comul (SUqAlgebra.fund 1 1 0) ≠
      CStarMinTensor.tmul (SUqAlgebra.fund 1 0 0) (SUqAlgebra.fund 1 1 0) +
        CStarMinTensor.tmul (SUqAlgebra.fund 1 1 0) (star (SUqAlgebra.fund 1 0 0)) := by
  intro h
  have h0 := (hasComulFormulas_comul 1 one_ne_zero).2.symm.trans h
  obtain ⟨χ, hχ, hχ'⟩ := exists_character_one
  obtain ⟨ψ, hψ, hψ'⟩ := exists_character 1 Complex.I (by simp)
  simp only [CStarMinTensor.tmul, ← map_add] at h0
  have h' := congrArg (fun x => TensorProduct.lid ℂ ℂ
    (TensorProduct.map χ.toAlgHom.toLinearMap ψ.toAlgHom.toLinearMap x))
    (CStarMinTensor.ofAlgTensor_injective h0)
  simp [hχ, hχ', hψ, hψ', map_star] at h'
  simp [Complex.ext_iff] at h'
  norm_num at h'

/-- Woronowicz's relations hold between `α = U 0 0` and `γ = U 1 0`. -/
theorem relations_fund :
    let α := SUqAlgebra.fund q 0 0
    let γ := SUqAlgebra.fund q 1 0
    star α * α + star γ * γ = 1 ∧ α * star α + (q : ℂ) ^ 2 • (γ * star γ) = 1 ∧
      star γ * γ = γ * star γ ∧ α * γ = (q : ℂ) • (γ * α) ∧
      α * star γ = (q : ℂ) • (star γ * α) :=
  (SUq.mem_unitary_iff_relations q _ _).1 (fund_shape q ▸ fund_mem_unitary q)

/-- The generator `γ` is not zero at any `q ≠ 0`, so the algebra is more than its circle of
characters. -/
theorem gamma_ne_zero (hq : q ≠ 0) : SUqAlgebra.fund q 1 0 ≠ 0 :=
  UnitaryCorep.fund_SUq_one_zero_ne_zero q hq

/-- Away from `q = ±1` a character vanishes on `γ`. -/
theorem character_gamma_eq_zero (hq : q ≠ 0) (h2 : q ^ 2 ≠ 1) (χ : SUqAlgebra q →⋆ₐ[ℂ] ℂ) :
    χ (SUqAlgebra.fund q 1 0) = 0 :=
  SUqSanity.character_gamma_eq_zero q hq h2 χ

/-- At `q = 1` every matrix of `SU(2)` is a character. -/
theorem exists_character_SU2 (a c : ℂ) (h : star a * a + star c * c = 1) :
    ∃ χ : SUqAlgebra 1 →⋆ₐ[ℂ] ℂ,
      χ (SUqAlgebra.fund 1 0 0) = a ∧ χ (SUqAlgebra.fund 1 1 0) = c := by
  refine (existsUnique_hom 1 a c ((SUq.mem_unitary_iff_relations 1 a c).2
    ⟨h, ?_, mul_comm _ _, ?_, ?_⟩)).exists
  · simpa [mul_comm] using h
  · simp [mul_comm]
  · simp [mul_comm]

/-- At `q = 1` the algebra is commutative: it is that of functions on `SU(2)`. -/
theorem commute_one (x y : SUqAlgebra 1) : x * y = y * x := by
  obtain ⟨h1, h2, hn, hc, hc'⟩ := relations_fund 1
  simp only [Complex.ofReal_one, one_pow, one_smul] at h2 hc hc'
  have hα : ∀ g ∈ ({SUqAlgebra.fund 1 0 0, SUqAlgebra.fund 1 1 0} : Set (SUqAlgebra 1)),
      Commute g (SUqAlgebra.fund 1 0 0) ∧ Commute g (SUqAlgebra.fund 1 1 0) ∧
      Commute (star g) (SUqAlgebra.fund 1 0 0) ∧ Commute (star g) (SUqAlgebra.fund 1 1 0) := by
    have ha : star (SUqAlgebra.fund 1 0 0) * SUqAlgebra.fund 1 0 0 =
        SUqAlgebra.fund 1 0 0 * star (SUqAlgebra.fund 1 0 0) := by
      rw [← hn] at h2
      exact add_right_cancel (h1.trans h2.symm)
    have hc2 := congrArg star hc'
    simp only [star_mul, star_star] at hc2
    rintro g (rfl | rfl)
    · exact ⟨rfl, hc, ha, hc2.symm⟩
    · exact ⟨hc.symm, rfl, hc'.symm, hn⟩
  let S : StarSubalgebra ℂ (SUqAlgebra 1) :=
    StarSubalgebra.centralizer ℂ {SUqAlgebra.fund 1 0 0, SUqAlgebra.fund 1 1 0}
  have hdense : ∀ R : StarSubalgebra ℂ (SUqAlgebra 1), SUqAlgebra.fund 1 0 0 ∈ R →
      SUqAlgebra.fund 1 1 0 ∈ R → Dense (R : Set (SUqAlgebra 1)) := by
    intro R h00 h10
    have hmem : ∀ i j, SUqAlgebra.fund 1 i j ∈ R := by
      rw [fund_shape 1]
      intro i j
      fin_cases i <;> fin_cases j
      exacts [h00, neg_mem (SMulMemClass.smul_mem _ (star_mem h10)), h10, star_mem h00]
    have hle : StarAlgebra.adjoin ℂ
        (Set.range fun p : Fin 2 × Fin 2 => SUqAlgebra.fund 1 p.1 p.2) ≤ R :=
      StarAlgebra.adjoin_le (Set.range_subset_iff.2 fun p => hmem p.1 p.2)
    exact Dense.mono hle (SUq 1 one_ne_zero).dense_adjoin
  have hclosed : ∀ z : SUqAlgebra 1, IsClosed {w : SUqAlgebra 1 | z * w = w * z} := fun z =>
    isClosed_eq (continuous_const_mul z) (continuous_mul_const z)
  have hgen : ∀ g ∈ ({SUqAlgebra.fund 1 0 0, SUqAlgebra.fund 1 1 0} : Set (SUqAlgebra 1)),
      ∀ w, g * w = w * g := by
    intro g hg w
    have hd : Dense (S : Set (SUqAlgebra 1)) := hdense S
      ((StarSubalgebra.mem_centralizer_iff ℂ).2 fun g hg => ⟨(hα g hg).1, (hα g hg).2.2.1⟩)
      ((StarSubalgebra.mem_centralizer_iff ℂ).2 fun g hg => ⟨(hα g hg).2.1, (hα g hg).2.2.2⟩)
    exact (hclosed g).closure_subset_iff.2
      (fun z hz => ((StarSubalgebra.mem_centralizer_iff ℂ).1 hz g hg).1) (hd w)
  let T : StarSubalgebra ℂ (SUqAlgebra 1) := StarSubalgebra.centralizer ℂ Set.univ
  have hd : Dense (T : Set (SUqAlgebra 1)) := hdense T
    ((StarSubalgebra.mem_centralizer_iff ℂ).2 fun g _ =>
      ⟨(hgen _ (Set.mem_insert _ _) g).symm, (hgen _ (Set.mem_insert _ _) (star g)).symm⟩)
    ((StarSubalgebra.mem_centralizer_iff ℂ).2 fun g _ =>
      ⟨(hgen _ (Set.mem_insert_of_mem _ rfl) g).symm,
        (hgen _ (Set.mem_insert_of_mem _ rfl) (star g)).symm⟩)
  exact (hclosed x).closure_subset_iff.2
    (fun z hz => ((StarSubalgebra.mem_centralizer_iff ℂ).1 hz x (Set.mem_univ x)).1) (hd y)

/-- At `q = -1` the algebra is not commutative. -/
theorem not_commute_neg_one :
    SUqAlgebra.fund (-1) 0 0 * SUqAlgebra.fund (-1) 1 0 ≠
      SUqAlgebra.fund (-1) 1 0 * SUqAlgebra.fund (-1) 0 0 :=
  SUqSanity.alpha_gamma_anticommute

/-- It is `A_o(F)` for `F = !![0, 1; -q⁻¹, 0]`, the matrices corresponding. -/
theorem exists_iso_freeOrthogonal (hq : q ≠ 0) (F : GL (Fin 2) ℂ)
    (hF : (F : Matrix (Fin 2) (Fin 2) ℂ) = !![0, 1; -(q : ℂ)⁻¹, 0]) :
    ∃ (φ : SUqAlgebra q →⋆ₐ[ℂ] (freeOrthogonal F).carrier)
      (ψ : (freeOrthogonal F).carrier →⋆ₐ[ℂ] SUqAlgebra q),
      (∀ x, ψ (φ x) = x) ∧ (∀ y, φ (ψ y) = y) ∧
        ∀ i j, φ (SUqAlgebra.fund q i j) = (freeOrthogonal F).fund i j :=
  SUqSanity.exists_iso_freeOrthogonal q hq F hF

/-- For `0 < |q| ≤ 1` it is an `A_o(F)` with `F F̄ = c` and `|Tr(F* F) / c| = |q + q⁻¹|`, the
quantum dimension of `U`. -/
theorem exists_freeOrthogonal_dim (hq1 : q ∈ Set.Icc (-1 : ℝ) 1) (hq : q ≠ 0) :
    ∃ (F : GL (Fin 2) ℂ) (c : ℝ) (φ : SUqAlgebra q →⋆ₐ[ℂ] (freeOrthogonal F).carrier),
      Function.Bijective φ ∧
      (∀ i j, φ (SUqAlgebra.fund q i j) = (freeOrthogonal F).fund i j) ∧
      Matrix.IsAdmissibleParameter F c ∧
      |((F : Matrix (Fin 2) (Fin 2) ℂ).conjTranspose * (F : Matrix (Fin 2) (Fin 2) ℂ)).trace.re /
        c| = |q + q⁻¹| := by
  obtain ⟨h1, -, h3⟩ := SUqSanity.isDeformationParameter_self q hq1 hq
    (Matrix.GeneralLinearGroup.mkOfDetNeZero !![0, 1; -(q : ℂ)⁻¹, 0] (by simp [hq])) rfl
  obtain ⟨φ, ψ, h, h', hu⟩ := exists_iso_freeOrthogonal q hq
    (Matrix.GeneralLinearGroup.mkOfDetNeZero !![0, 1; -(q : ℂ)⁻¹, 0] (by simp [hq])) rfl
  exact ⟨_, _, φ, Function.bijective_iff_has_inverse.2 ⟨ψ, h, h'⟩, hu, h1, h3⟩

end SUqAlgebraSanity

end
