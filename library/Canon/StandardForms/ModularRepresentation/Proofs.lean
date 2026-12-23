import Canon.StandardForms.ModularRepresentation.Statements
import Canon.Lemmas.StandardForms.ModularRepresentation.Conjugate

/-!
# The modular representation: proof of unitarity and of the conjugate form
-/

universe v u

namespace StandardForms.ModularRepresentation

open CategoryTheory MonoidalCategory Matrix MatrixGroups TensorCat

/-- The modular representation of a modular category over `ℂ` is unitary and is the entrywise
complex conjugate of the representation of the pair `(s_{a, b})`, `diag (θ_a⁻¹)`.

Route: the proof of ENO Proposition 2.12 says that `diag (θ_a)` is unitary by Vafa's theorem
(`IsModular.exists_twistScalar_pow_eq_one`) and that `(s_{a, b})` is, up to its normalisation,
unitary because it is symmetric (`sMatrix_symm`), its square is the charge conjugation
(`ModularData.S_mul_S_apply`) and conjugation dualises one label
(`map_starRingEnd_sMatrix`, from `ModularData.conj_S_apply`); these give
`IsModular.inv_smul_dualSMatrix_mem_unitaryGroup`.  That the global dimension is a positive real
is obtained from the reality of the dimensions (`exists_pos_globalDim_eq`) in place of the
positivity theorem for arbitrary fusion categories.  Every element then acts by the class of a
unitary matrix since `S` and `T` generate (`exists_unitary_modularRep`).  The page does not treat
the conjugate representation: the pair `(s_{a, b})`, `diag (θ_a⁻¹)` defines exactly one
homomorphism (`IsModular.existsUnique_projRep_sMatrix_tMatrix`), and its composite with entrywise
conjugation agrees with the modular representation on the generators, twists being roots of
unity (`modularRep_eq_mk_map`). -/
theorem modularRep_unitary_and_eq_conj_proved {C : Type u} [Category.{v} C] [Preadditive C]
    [Linear ℂ C] [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C]
    [Fintype (SimpleClass C)] [DecidableEq (SimpleClass C)] (θ : 𝟭 C ≅ 𝟭 C)
    (hC : IsModular ℂ θ) (D : ℂ) (hD : D ^ 2 = globalDim ℂ C) :
    (∃ d : ℝ, 0 < d ∧ globalDim ℂ C = d ∧ ‖D‖ ^ 2 = d) ∧
    (∃ A B : GL (SimpleClass C) ℂ,
      (A : Matrix (SimpleClass C) (SimpleClass C) ℂ) = dualSMatrix ℂ θ ∧
      (B : Matrix (SimpleClass C) (SimpleClass C) ℂ) = twistMatrix ℂ θ ∧
      modularRep ℂ θ ModularGroup.S = ProjGenLinGroup.mk A ∧
      modularRep ℂ θ ModularGroup.T = ProjGenLinGroup.mk B) ∧
    D⁻¹ • dualSMatrix ℂ θ ∈ unitaryGroup (SimpleClass C) ℂ ∧
    twistMatrix ℂ θ ∈ unitaryGroup (SimpleClass C) ℂ ∧
    (∀ g : SL(2, ℤ), ∃ M : GL (SimpleClass C) ℂ,
      (M : Matrix (SimpleClass C) (SimpleClass C) ℂ) ∈ unitaryGroup (SimpleClass C) ℂ ∧
      modularRep ℂ θ g = ProjGenLinGroup.mk M) ∧
    ∃ A B : GL (SimpleClass C) ℂ,
      (A : Matrix (SimpleClass C) (SimpleClass C) ℂ) = sMatrix ℂ θ ∧
      (B : Matrix (SimpleClass C) (SimpleClass C) ℂ) = tMatrix ℂ θ ∧
      ∃ ρ : SL(2, ℤ) →* ProjGenLinGroup (SimpleClass C) ℂ,
        (∀ ρ' : SL(2, ℤ) →* ProjGenLinGroup (SimpleClass C) ℂ,
          ρ' ModularGroup.S = ProjGenLinGroup.mk A ∧ ρ' ModularGroup.T = ProjGenLinGroup.mk B ↔
            ρ' = ρ) ∧
        ∀ (g : SL(2, ℤ)) (M : GL (SimpleClass C) ℂ), ρ g = ProjGenLinGroup.mk M →
          modularRep ℂ θ g =
            ProjGenLinGroup.mk (GeneralLinearGroup.map (starRingEnd ℂ) M) := by
  obtain ⟨r, hr, hdim⟩ := exists_pos_globalDim_eq hC
  have hnorm := norm_sq_eq_globalDim hC hD
  rw [hdim] at hnorm
  have := hC.1.1
  have hD' : D ^ 2 = ∑ x : SimpleClass C, ribbonScalarDim ℂ θ x.out ^ 2 :=
    hD.trans (hC.1.2.globalDim_eq_sum ℂ)
  obtain ⟨ρ, ⟨A, B, hA, hB, hS, hT⟩, huniq⟩ := hC.existsUnique_projRep_sMatrix_tMatrix ℂ
  refine ⟨⟨r, hr, hdim, Complex.ofReal_injective hnorm⟩, hC.exists_modularRep ℂ,
    hC.inv_smul_dualSMatrix_mem_unitaryGroup hD', hC.twistMatrix_mem_unitaryGroup,
    exists_unitary_modularRep hC, A, B, hA, hB, ρ, fun ρ' => ⟨fun h => ?_, ?_⟩,
    fun g M hM => modularRep_eq_mk_map hC hA hB hS hT hM⟩
  · exact huniq ρ' ⟨A, B, hA, hB, h.1, h.2⟩
  · rintro rfl
    exact ⟨hS, hT⟩

end StandardForms.ModularRepresentation
