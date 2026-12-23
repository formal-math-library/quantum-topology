import Canon.TensorCat.ModularUnitary.Statements
import Canon.Lemmas.TensorCat.GlobalDimRibbon
import Canon.Lemmas.TensorCat.ModularRepUnitary
import Canon.Lemmas.TensorCat.TwistFiniteOrder

/-!
# Unitarity of the S-matrix and the T-matrix of a modular category: proof
-/

universe v u

namespace TensorCat

open CategoryTheory MonoidalCategory Matrix MatrixGroups

/-- For a modular category over `ℂ` and a square root `D` of its global dimension, the
projective modular representation sends `S` and `T` to the classes of the matrices
`D⁻¹ • (s_{a^*, b})` and `diag (θ_a)`; these are unitary and their entries are algebraic numbers.

Route: `modularRep` sends `S` and `T` to the classes of `(s_{a^*, b})` and `diag (θ_a)`, by the
relations of the modular group, and the class does not see the factor `D⁻¹`
(`IsModular.exists_modularRep_smul`).  As in the published proof, the T-matrix is unitary
because it is diagonal and the twists are roots of unity, which is Vafa's theorem
(`IsModular.exists_twistScalar_pow_eq_one`, from the Anderson–Moore–Vafa equations
`amv_equation` and `ModularData.orderOf_pos_and_isIntegral_pow_five_div_of_amv`).  For the
S-matrix the published proof uses that `(s_{a, b})` is symmetric (`sMatrix_symm`), that its
square is the charge conjugation matrix up to normalisation (`ModularData.S_mul_S_apply`, from
the Verlinde identity `sMatrix_mul_sMatrix` and the invertibility of `S`), and that the complex
conjugate of `s_{ij}` is `s_{ij^*}` (`ModularData.conj_S_apply`); together they give
`S Sᴴ = (∑ d²) • 1` (`IsModular.inv_smul_sMatrix_mem_unitaryGroup`), and `(s_{a^*, b})` is the
product of the permutation matrix of duality with it
(`IsModular.inv_smul_dualSMatrix_mem_unitaryGroup`).  Departures: the square root `D` is real
because the dimensions of the simple objects are real and `∑ d²` is a positive real number
(`ModularData.exists_pos_eq_sum_dim_sq`), in place of the positivity of the global dimension
of an arbitrary fusion category; and the global dimension, defined through squared norms, is
identified with `∑ d²` by `IsRibbon.globalDim_eq_sum`, using that a ribbon structure is
spherical.  The entries are algebraic because the entries of `S` and the dimensions are
algebraic integers, so that `D` is one too, and the twists are roots of unity
(`IsModular.isAlgebraic_dualSMatrix_twistMatrix`). -/
theorem sMatrix_tMatrix_unitary_proved {C : Type u} [Category.{v} C] [Preadditive C]
    [Linear ℂ C] [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C]
    [Fintype (SimpleClass C)] [DecidableEq (SimpleClass C)] (θ : 𝟭 C ≅ 𝟭 C)
    (hC : IsModular ℂ θ) (D : ℂ) (hD : D ^ 2 = globalDim ℂ C) :
    (∃ A B : GL (SimpleClass C) ℂ,
        (A : Matrix (SimpleClass C) (SimpleClass C) ℂ) = D⁻¹ • dualSMatrix ℂ θ ∧
        (B : Matrix (SimpleClass C) (SimpleClass C) ℂ) = twistMatrix ℂ θ ∧
        modularRep ℂ θ ModularGroup.S = ProjGenLinGroup.mk A ∧
        modularRep ℂ θ ModularGroup.T = ProjGenLinGroup.mk B) ∧
      ((D⁻¹ • dualSMatrix ℂ θ) * (D⁻¹ • dualSMatrix ℂ θ)ᴴ = 1 ∧
        twistMatrix ℂ θ * (twistMatrix ℂ θ)ᴴ = 1) ∧
      ∀ a b : SimpleClass C,
        IsAlgebraic ℚ ((D⁻¹ • dualSMatrix ℂ θ) a b) ∧ IsAlgebraic ℚ (twistMatrix ℂ θ a b) := by
  have := hC.1.1
  rw [hC.1.2.globalDim_eq_sum ℂ] at hD
  have hDint : IsIntegral ℤ D := by
    refine IsIntegral.of_pow (n := 2) (by norm_num) ?_
    rw [hD]
    exact IsIntegral.sum _ fun a _ => (hC.1.isIntegral_ribbonScalarDim ℂ a).pow 2
  have hDalg : IsAlgebraic ℚ D := (hDint.tower_top (A := ℚ)).isAlgebraic
  have hU := Matrix.mem_unitaryGroup_iff.mp (hC.inv_smul_dualSMatrix_mem_unitaryGroup hD)
  have hD0 : D ≠ 0 := by
    rintro rfl
    have : Nonempty (SimpleClass C) := ⟨SimpleClass.unit ℂ C⟩
    simp at hU
  exact ⟨hC.exists_modularRep_smul ℂ (inv_ne_zero hD0),
    ⟨hU, Matrix.mem_unitaryGroup_iff.mp hC.twistMatrix_mem_unitaryGroup⟩,
    fun a b => hC.isAlgebraic_dualSMatrix_twistMatrix hDalg a b⟩

end TensorCat
