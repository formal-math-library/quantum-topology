import Canon.FrobeniusSchur.Indicator.Proofs
import Canon.Lemmas.StandardForms.CentralCharge.Formula
import Canon.StandardForms.CentralCharge.Statements

/-!
# Higher central charges of a modular category: proof

The higher central charges of a modular category with any spherical structure are given by the
first one and the signature of the global dimension.
-/

universe v u

namespace StandardForms.CentralCharge

open CategoryTheory hiding SimpleClass
open MonoidalCategory TensorCat

-- the field of algebraic numbers gets the `CharZero` instance with which the statements are read
attribute [local instance 1100] SubsemiringClass.instCharZero

/-- The higher central charges of a modular category with any spherical structure.

Route: as in the published proof (Ng, Rowell, Wang, Zhang, Higher central charges and Witt
groups, Theorem 4.1).  The formula of Ng, Schopieray and Wang for `τ_n` and the Galois symmetry
`θ_k = γ / σ² γ` of Dong, Lin and Ng are `TensorCat.IsModular.exists_galois_gaussSum`, in the
form `StandardForms.CentralCharge.higherGaussSum_and_centralCharge` after extending `σ` to `ℂ`;
the permutation of the labels is `StandardForms.CentralCharge.existsUnique_galois_perm` and its
value at the unit is identified by `StandardForms.CentralCharge.eq_apply_unit_iff`.  The total
positivity of the dimension is `TensorCat.isTotallyPositive_globalDim`, and the equality of the
Frobenius–Schur exponent with the order of the T-matrix is
`FrobeniusSchur.exponent_eq_orderOf_twists_proved`. -/
theorem higherCentralCharge_formula_proved {C : Type u} [Category.{v} C] [Preadditive C]
    [Linear ℂ C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear ℂ C]
    [BraidedCategory C] [RightRigidCategory C]
    [Fintype (SimpleClass C)] [DecidableEq (SimpleClass C)] (θ : 𝟭 C ≅ 𝟭 C)
    (hC : IsModular ℂ θ)
    (N : ℕ) (hN : letI : PivotalCategoryB C := twistPivotal θ hC.1.2.1
      N = FrobeniusSchur.exponent ℂ C)
    (ζ : ℂ) (hζ : ζ = Complex.exp (2 * Real.pi * Complex.I / N)) :
    letI : IsFusion ℂ C := hC.1.1
    0 < N ∧ N = orderOf (twistMatrix ℂ θ) ∧
    dualSMatrix ℂ θ (SimpleClass.unit ℂ C) (SimpleClass.unit ℂ C) = 1 ∧
    (∀ i : SimpleClass C,
      dualSMatrix ℂ θ i (SimpleClass.unit ℂ C) = ribbonScalarDim ℂ θ i.out ∧
      dualSMatrix ℂ θ (SimpleClass.unit ℂ C) i = ribbonScalarDim ℂ θ i.out) ∧
    IsTotallyPositiveB (premodularDim ℂ θ) ∧
    globalDim ℂ C = premodularDim ℂ θ ∧
    ∃ (hd : ∀ i : SimpleClass C, ribbonScalarDim ℂ θ i.out ∈ algebraicClosure ℚ ℂ)
      (hD : premodularDim ℂ θ ∈ algebraicClosure ℚ ℂ)
      (hroot : ((Real.sqrt (premodularDim ℂ θ).re : ℝ) : ℂ) ∈ algebraicClosure ℚ ℂ)
      (hτ : higherGaussSum ℂ θ 1 ∈ algebraicClosure ℚ ℂ)
      (hξ : higherCentralCharge θ 1 ∈ algebraicClosure ℚ ℂ)
      (hζ' : ζ ∈ algebraicClosure ℚ ℂ),
      ∀ σ : Gal(algebraicClosure ℚ ℂ/ℚ),
        ((σ ⟨_, hroot⟩ : algebraicClosure ℚ ℂ) : ℂ).im = 0 ∧
        0 < ((dimensionSignature σ C : ℤ) : ℝ) *
          ((σ ⟨_, hroot⟩ : algebraicClosure ℚ ℂ) : ℂ).re ∧
        (∃! π : Equiv.Perm (SimpleClass C), IsGaloisPermutation θ σ π) ∧
        ∀ π : Equiv.Perm (SimpleClass C), IsGaloisPermutation θ σ π →
          (∀ k : SimpleClass C, (∀ i, ((σ ⟨_, hd i⟩ : algebraicClosure ℚ ℂ) : ℂ) =
              dualSMatrix ℂ θ i k / dualSMatrix ℂ θ (SimpleClass.unit ℂ C) k) ↔
            k = π (SimpleClass.unit ℂ C)) ∧
          ∀ n m : ℤ, IsCoprime n (N : ℤ) → m * n ≡ 1 [ZMOD (N : ℤ)] →
            ((σ ⟨ζ, hζ'⟩ : algebraicClosure ℚ ℂ) : ℂ) = ζ ^ m →
            higherGaussSum ℂ θ n ≠ 0 ∧
            higherGaussSum ℂ θ n =
              premodularDim ℂ θ / ((σ ⟨_, hD⟩ : algebraicClosure ℚ ℂ) : ℂ) *
                twistScalar ℂ θ (π (SimpleClass.unit ℂ C)).out ^ n *
                ((σ ⟨_, hτ⟩ : algebraicClosure ℚ ℂ) : ℂ) ∧
            ∀ γ : ℂ, γ ^ 3 = higherCentralCharge θ 1 →
              ∃ hγ : γ ∈ algebraicClosure ℚ ℂ,
                twistScalar ℂ θ (π (SimpleClass.unit ℂ C)).out =
                  γ / ((σ (σ ⟨γ, hγ⟩) : algebraicClosure ℚ ℂ) : ℂ) ∧
                higherCentralCharge θ n =
                  ((dimensionSignature σ C : ℤ) : ℂ) *
                    ((σ ⟨_, hξ⟩ : algebraicClosure ℚ ℂ) : ℂ) *
                    (γ ^ n / ((σ (σ ⟨γ, hγ⟩) : algebraicClosure ℚ ℂ) : ℂ) ^ n) := by
  let _ : IsFusion ℂ C := hC.1.1
  have hR := hC.1.2
  have hpre := hR.isPremodularData ℂ
  have hT := hC.isOfFinOrder_diagonal_twistScalar ℂ
  have hN' : N = orderOf (twistMatrix ℂ θ) :=
    hN.trans (FrobeniusSchur.exponent_eq_orderOf_twists_proved θ hC).2
  have hN0 : 0 < N := hN' ▸ hT.orderOf_pos
  have hprim : IsPrimitiveRoot ζ N := hζ ▸ Complex.isPrimitiveRoot_exp N hN0.ne'
  have hS : ∀ i j, dualSMatrix ℂ θ i j = sMatrix ℂ θ (SimpleClass.dual ℂ i) j :=
    fun i j => dualSMatrix_apply_eq_sMatrix ℂ θ i j
  have hS0 : ∀ j, dualSMatrix ℂ θ (SimpleClass.unit ℂ C) j =
      sMatrix ℂ θ (SimpleClass.unit ℂ C) j := fun j => by rw [hS, SimpleClass.dual_unit]
  have hgd : globalDim ℂ C = premodularDim ℂ θ := hR.globalDim_eq_premodularDim ℂ
  have htp : IsTotallyPositiveB (premodularDim ℂ θ) := hgd ▸ isTotallyPositive_globalDim ℂ C
  have hd : ∀ i : SimpleClass C, ribbonScalarDim ℂ θ i.out ∈ algebraicClosure ℚ ℂ := fun i =>
    mem_algebraicClosure_iff.mpr
      ((hC.1.isIntegral_ribbonScalarDim ℂ i).tower_top (A := ℚ)).isAlgebraic
  have hsm : ∀ i j, sMatrix ℂ θ i j ∈ algebraicClosure ℚ ℂ := fun i j =>
    mem_algebraicClosure_iff.mpr (hC.1.isAlgebraic_sMatrix ℂ i j)
  have hτ : higherGaussSum ℂ θ 1 ∈ algebraicClosure ℚ ℂ := by
    rw [higherGaussSum_eq_sum hC.1]
    exact sum_mem fun a _ => mul_mem
      (zpow_mem (mem_algebraicClosure_iff.mpr (hC.1.isAlgebraic_twistScalar ℂ a)) 1)
      (pow_mem (hd a) 2)
  have hξ : higherCentralCharge θ 1 ∈ algebraicClosure ℚ ℂ := by
    obtain ⟨m, hm, e⟩ := isOfFinOrder_iff_pow_eq_one.mp (isOfFinOrder_higherCentralCharge_one hC)
    exact mem_algebraicClosure_iff.mpr (IsAlgebraic.of_pow hm (e ▸ isAlgebraic_one))
  refine ⟨hN0, hN', by rw [hS0, hpre.hone, hpre.hd1],
    fun i => ⟨by rw [hS, hpre.hone, hpre.hddual],
      by rw [hS0, hpre.hsymm, hpre.hone]⟩,
    htp, hgd, hd, mem_algebraicClosure_iff.mpr (isAlgebraic_of_isTotallyPositiveB htp),
    mem_algebraicClosure_iff.mpr (isAlgebraic_sqrt_re_of_isTotallyPositiveB htp), hτ, hξ,
    mem_algebraicClosure_iff.mpr ((hprim.isIntegral hN0).tower_top (A := ℚ)).isAlgebraic,
    fun σ => ?_⟩
  obtain ⟨σ', hσ⟩ := Complex.exists_ringEquiv_extending σ
  -- the condition on a permutation, read through the extension to `ℂ`
  have hperm := isGaloisPermutation_iff hC hσ
  obtain ⟨r, hr0, hr⟩ := exists_ne_zero_ringEquiv_sqrt_eq htp σ'
  have hε : ((dimensionSignature σ C : ℤ) : ℂ) = ((SignType.sign r : SignType) : ℂ) := by
    rw [coe_dimensionSignature_eq_sign hσ C, hgd, hr, Complex.ofReal_re]
  refine ⟨?_, ?_, ?_, fun π hπ => ⟨fun k => ?_, fun n m _ hmn hσζ => ?_⟩⟩
  · simp only [← hσ, hr, Complex.ofReal_im]
  · simp only [← hσ, hr, Complex.ofReal_re]
    have hεr : ((dimensionSignature σ C : ℤ) : ℝ) = ((SignType.sign r : SignType) : ℝ) := by
      rcases lt_or_gt_of_ne hr0 with hlt | hlt <;>
        simp [sign_neg, sign_pos, hlt] at hε ⊢ <;> exact_mod_cast hε
    rcases lt_or_gt_of_ne hr0 with hlt | hlt
    · simp [hεr, sign_neg hlt, hlt]
    · simp [hεr, sign_pos hlt, hlt]
  · obtain ⟨π, hπ, hu⟩ := existsUnique_galois_perm ℂ hC σ'
    exact ⟨π, (hperm π).2 hπ, fun π' h => hu π' ((hperm π').1 h)⟩
  · rw [eq_apply_unit_iff ℂ hC σ' ((hperm π).1 hπ) k]
    simp only [← hσ, hS0]
    refine ⟨fun h i => ?_, fun h i => ?_⟩
    · have h1 := h (SimpleClass.dual ℂ i)
      rwa [hS, SimpleClass.dual_dual, hpre.hddual] at h1
    · rw [hS, ← h, hpre.hddual]
  · simp only [← hσ] at hσζ ⊢
    subst hN'
    obtain ⟨hne, hτn, hrest⟩ := higherGaussSum_and_centralCharge hC hσ hprim hσζ hmn
      ((eq_apply_unit_iff ℂ hC σ' ((hperm π).1 hπ) _).1 rfl)
    rw [← hgd]
    exact ⟨hne, hτn, fun γ hγ =>
      ⟨mem_algebraicClosure_iff.mpr (isAlgebraic_of_pow_three_eq hC hγ), hrest γ hγ⟩⟩

end StandardForms.CentralCharge
