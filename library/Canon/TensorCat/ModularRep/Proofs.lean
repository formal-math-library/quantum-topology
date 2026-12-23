import Canon.TensorCat.ModularRep.Statements
import Canon.Lemmas.TensorCat.CongruenceKernel
import Canon.Lemmas.TensorCat.ModularCongruence
import Canon.Lemmas.ModularGroup.Level

/-!
# The congruence subgroup theorem for modular categories: proofs

The kernel of the projective modular representation of a modular category over an
algebraically closed field of characteristic zero contains the principal congruence subgroup
whose level is the order of the T-matrix, and no principal congruence subgroup of smaller
level.
-/

universe w v u

namespace TensorCat

open CategoryTheory MonoidalCategory Matrix MatrixGroups

/-- The congruence subgroup theorem of Ng and Schauenburg with the level, over `ℂ`.

Route: the representation exists and is determined by its values on `S` and `T`,
`TensorCat.IsModular.existsUnique_projRep_dualSMatrix_twistMatrix` (the relations
`(S T)^3 = p⁺ S^2` and `S^4 = (dim C)^2` of the two matrices,
`TensorCat.IsModular.dualSMatrix_mul_twistMatrix_pow_three` and
`TensorCat.IsModular.dualSMatrix_pow_four`); the T-matrix has finite order by Vafa's theorem,
`TensorCat.IsModular.isOfFinOrder_diagonal_twistScalar`; the inclusion `Γ(N) ≤ ker ρ` is
`TensorCat.IsModular.Gamma_le_ker_modularRep` and the
minimality of `N` is `TensorCat.IsModular.not_Gamma_le_ker_modularRep_of_lt` (the image of `T`
has order `N`, `TensorCat.IsModular.orderOf_modularRep_T`, and `T ^ n ∈ Γ(n)`). The published
proof (Ng-Schauenburg, Congruence subgroups and generalized Frobenius-Schur indicators,
Theorems 5.4, 5.5 and 6.8) goes through the generalised indicators of the Drinfeld centre;
departure: the same argument is run inside the modular category, with traces of rotation
operators on `Hom(X_c, X_b ⊗ V^m)` and `Hom(X_c, V^l ⊗ X_i)` in place of the indicators of the
centre. Their equivariance under `T` is the full turn (`Pivotal.leftAxisLoop_id`,
`Pivotal.rightAxisLoop_id`), under `S` it is
`TensorCat.IsRibbon.ribbonTrace_leftAxisLoop_comp_encircle` with
`TensorCat.IsPremodular.sum_sMatrix_mul_trace_leftAxisLoop`; the arithmetic of the second
columns is `ModularGroup.smul_eq_of_mem_Gamma`; the Galois symmetry of the traces (their
Proposition 5.7) is `Module.End.trace_pow_mul_eq_of_modEq_one`; the cyclotomic integrality of
the S-matrix, the Verlinde formula `ModularData.S_mul_fusionMatrix` and the final scalar
argument are in `ModularData.Gamma_le_ker_of_trace_families`; Vafa's theorem rests on
`TensorCat.IsModular.exists_twistScalar_pow_eq_one`. -/
theorem gamma_le_ker_modularRep_and_level_proved {C : Type u} [Category.{v} C] [Preadditive C]
    [Linear ℂ C] [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C]
    [Fintype (SimpleClass C)] [DecidableEq (SimpleClass C)] (θ : 𝟭 C ≅ 𝟭 C)
    (hC : IsModular ℂ θ) :
    IsOfFinOrder (twistMatrix ℂ θ) ∧
      CongruenceSubgroup.Gamma (orderOf (twistMatrix ℂ θ)) ≤ (modularRep ℂ θ).ker ∧
      ∀ n : ℕ, 0 < n → n < orderOf (twistMatrix ℂ θ) →
        ¬ CongruenceSubgroup.Gamma n ≤ (modularRep ℂ θ).ker :=
  ⟨hC.isOfFinOrder_diagonal_twistScalar ℂ, hC.Gamma_le_ker_modularRep ℂ,
    fun _ hn hlt => hC.not_Gamma_le_ker_modularRep_of_lt ℂ hn hlt⟩

/-- The congruence subgroup property over an algebraically closed field of characteristic
zero.

Route: `TensorCat.IsModular.Gamma_le_ker_modularRep` gives `Γ(N) ≤ ker ρ` for `N` the order of
the T-matrix, which is positive by Vafa's theorem
(`TensorCat.IsModular.isOfFinOrder_diagonal_twistScalar`). The published proof (cited by EGNO
to Ng-Schauenburg) goes through the indicators of the Drinfeld centre; departure: neither
Müger's theorem that this centre is modular nor the comparison of the order of its twist with
the Frobenius-Schur exponent is used. The argument is run inside the modular category, by the
route of the theorem with the level above (`ModularGroup.smul_eq_of_mem_Gamma`,
`Module.End.trace_pow_mul_eq_of_modEq_one`,
`TensorCat.IsRibbon.ribbonTrace_leftAxisLoop_comp_encircle`,
`ModularData.Gamma_le_ker_of_trace_families`). The image is finite because the kernel has
finite index (`ModularGroup.finite_range_of_Gamma_le_ker`). -/
theorem isCongruenceSubgroup_ker_modularRep_proved {k : Type w} [Field k] [IsAlgClosed k]
    [CharZero k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
    [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C]
    [Fintype (SimpleClass C)] [DecidableEq (SimpleClass C)] (θ : 𝟭 C ≅ 𝟭 C)
    (hC : IsModular k θ) :
    CongruenceSubgroup.IsCongruenceSubgroup (modularRep k θ).ker ∧
      Finite (modularRep k θ).range := by
  obtain ⟨N, hN, hle⟩ :=
    hC.isCongruenceSubgroup_ker_modularRep_of_Gamma_le k (hC.Gamma_le_ker_modularRep k)
  exact ⟨⟨N, hN, hle⟩, ModularGroup.finite_range_of_Gamma_le_ker (modularRep k θ) hN hle⟩

end TensorCat
