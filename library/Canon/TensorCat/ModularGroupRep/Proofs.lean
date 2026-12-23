import Canon.TensorCat.ModularGroupRep.Statements
import Canon.Lemmas.ModularData.ComplexEmbedding
import Canon.Lemmas.TensorCat.Cyclotomic
import Canon.Lemmas.TensorCat.ModularRelations
import Canon.Lemmas.TensorCat.TwistFiniteOrder

/-!
# The projective representation of the modular group: proof

Proof of `TensorCat.modular_projective_representation`.  The two matrix relations are those
of `Canon.Lemmas.TensorCat.ModularRelations`; the homomorphism from `SL(2, ℤ)` is obtained from
the presentation of `SL(2, ℤ)` by the numerical lemma
`ModularData.exists_projLift_of_ringHom`, applied to the fusion multiplicities, the
S-matrix, the dimensions and the twists of the classes of simple objects, over the maximal
cyclotomic subfield of the ground field: the entries of the S-matrix lie in it
(`Canon.Lemmas.TensorCat.Cyclotomic`) and the twists are roots of unity
(`Canon.Lemmas.TensorCat.TwistFiniteOrder`).
-/

universe w v u

namespace TensorCat

open CategoryTheory MonoidalCategory Matrix MatrixGroups

/-- The modular group acts projectively on the classes of simple objects of a modular
category.

Route: the presentation (8.63) of `SL(2, ℤ)`, quoted without proof in the source, is proved in
`ModularGroup.presentationEquiv` and used through `ModularGroup.exists_projLift_of_matrix`; the
uniqueness of the homomorphism, not stated in the source, holds because `S` and `T` generate
`SL(2, ℤ)` (`ModularGroup.monoidHom_ext`, `ModularGroup.existsUnique_projLift`). EGNO Proposition
8.14.2 is `ModularData.S_mul_S_apply`, which gives `ModularData.S_pow_four`. Formula (8.49) is
`TensorCat.sMatrix_mul_sMatrix`. EGNO Corollary 8.15.5 is `ModularData.sum_inv_theta_dim_S`, from
EGNO Lemma 8.15.3 (`ModularData.theta_mul_sum_theta_dim_S`) and EGNO Proposition 8.15.4
(`ModularData.gaussSum_mul_gaussSum`). Formula (8.48), used in the last step of the computation of
`S T S`, is `TensorCat.IsTwist.twistScalar_mul_twistScalar_mul_sMatrix`; the computation itself is
`ModularData.S_mul_T_mul_S_apply` and `ModularData.S_mul_T_pow_three`.

Departure: the source does not say why the entries of the two matrices are cyclotomic numbers. The
twists are roots of unity by Vafa's theorem, EGNO Corollary 8.18.2 (i), from the Anderson–Moore–Vafa
equation of EGNO Theorem 8.18.1 (`TensorCat.amv_equation`,
`TensorCat.IsPremodular.isOfFinOrder_twistScalar`), so they lie in the maximal cyclotomic subfield
(`maxCyclotomic.mem_of_isOfFinOrder`); the entries of `S` lie in it by
`TensorCat.IsModular.sMatrix_mem_maxCyclotomic`, which follows the first half of the argument of Ng
and Schauenburg for the congruence subgroup theorem: each quotient `s_{ba} / s_{b1}` is the trace of
an endomorphism of finite order (`TensorCat.IsModular.exists_trace_families`,
`ModularGroup.thetaL_eq_smul`). Departure: the source takes the positive square root of `dim(C)`,
positive by EGNO Theorem 7.21.12; here the identities are transported along `ι` by
`ModularData.exists_projLift_of_ringHom`, and the positivity of `ι(dim C)` is proved in
`ModularData.exists_pos_eq_sum_dim_sq`. -/
theorem modular_projective_representation_proved
    {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
    [Linear k C] [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C]
    [Fintype (SimpleClass C)] [DecidableEq (SimpleClass C)]
    (θ : 𝟭 C ≅ 𝟭 C) (hθ : IsModular k θ) :
    (sMatrix k θ * tMatrix k θ) ^ 3 = gaussSum k θ (-1) • sMatrix k θ ^ 2 ∧
    sMatrix k θ ^ 4 = premodularDim k θ ^ 2 • (1 : Matrix (SimpleClass C) (SimpleClass C) k) ∧
    ∀ [CharZero k] (ι : maxCyclotomic k →+* ℂ),
      ∃ (S₀ T₀ : Matrix (SimpleClass C) (SimpleClass C) (maxCyclotomic k))
        (D₀ : maxCyclotomic k) (r : ℝ),
        S₀.map (maxCyclotomic k).subtype = sMatrix k θ ∧
        T₀.map (maxCyclotomic k).subtype = tMatrix k θ ∧
        (D₀ : k) = premodularDim k θ ∧
        0 < r ∧ (r : ℂ) ^ 2 = ι D₀ ∧
        ∃ A B : GL (SimpleClass C) ℂ,
          (A : Matrix (SimpleClass C) (SimpleClass C) ℂ) = (r : ℂ)⁻¹ • S₀.map ι ∧
          (B : Matrix (SimpleClass C) (SimpleClass C) ℂ) = T₀.map ι ∧
          ∃! ρ : SL(2, ℤ) →* ProjGenLinGroup (SimpleClass C) ℂ,
            ρ ModularGroup.S = ProjGenLinGroup.mk A ∧ ρ ModularGroup.T = ProjGenLinGroup.mk B := by
  have hF := hθ.1.1
  have hR := hθ.1.2
  refine ⟨hθ.sMatrix_mul_tMatrix_pow_three k, hθ.sMatrix_pow_four k, ?_⟩
  intro _ ι
  have hTmem : ∀ a : SimpleClass C, (twistScalar k θ a.out)⁻¹ ∈ maxCyclotomic k := fun a =>
    (maxCyclotomic k).inv_mem
      (maxCyclotomic.mem_of_isOfFinOrder (hθ.1.isOfFinOrder_twistScalar k a))
  let S₀ : Matrix (SimpleClass C) (SimpleClass C) (maxCyclotomic k) :=
    fun a b => ⟨sMatrix k θ a b, hθ.sMatrix_mem_maxCyclotomic k a b⟩
  let T₀ : Matrix (SimpleClass C) (SimpleClass C) (maxCyclotomic k) :=
    Matrix.diagonal fun a => ⟨(twistScalar k θ a.out)⁻¹, hTmem a⟩
  have hS₀ : S₀.map (maxCyclotomic k).subtype = sMatrix k θ := by
    ext a b
    rfl
  have hT₀ : T₀.map (maxCyclotomic k).subtype = tMatrix k θ := by
    ext a b
    by_cases hab : a = b
    · subst hab
      simp [T₀, tMatrix]
    · simp [T₀, tMatrix, Matrix.diagonal_apply_ne _ hab]
  obtain ⟨D₀, r, hD₀, hr, hr2, hrest⟩ := ModularData.exists_projLift_of_ringHom
    (N := fun x y z : SimpleClass C => fusionCoeff k x.out y.out z.out)
    (dual := SimpleClass.dual k) (one := SimpleClass.unit k C)
    (d := fun x => ribbonScalarDim k θ x.out) (θ := fun x => twistScalar k θ x.out)
    (hθ.isUnit_det_sMatrix k) (SimpleClass.dual_involutive k)
    (SimpleClass.fusionCoeff_dual_unit k) (SimpleClass.fusionCoeff_dual_frobenius k)
    (fun x y z => fusionCoeff_comm k x.out y.out z.out) (sMatrix_mul_sMatrix k θ hR.1)
    (sMatrix_symm k θ) (sMatrix_unit_right k θ) (fun x => ribbonScalarDim_ne_zero k θ x.out)
    (hR.ribbonScalarDim_dual_out k) (ribbonScalarDim_unit_out k θ hR.1)
    (hR.1.twistScalar_mul_twistScalar_mul_sMatrix k) (hR.twistScalar_dual_out k)
    (hR.1.twistScalar_unit_out k) (twistScalar_out_ne_zero k θ) rfl
    (maxCyclotomic k).subtype ι S₀ T₀ hS₀ hT₀
  refine ⟨S₀, T₀, D₀, r, hS₀, hT₀, ?_, hr, hr2, hrest⟩
  rw [hθ.1.premodularDim_eq_sum k]
  exact hD₀

end TensorCat
