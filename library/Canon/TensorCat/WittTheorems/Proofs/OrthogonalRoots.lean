import Canon.Lemmas.TensorCat.CentralChargeZero
import Canon.Lemmas.TensorCat.FPGauss.PositiveTwist
import Canon.Lemmas.TensorCat.OrthogonalLevel.GaussSumRankOne
import Canon.Lemmas.TensorCat.OrthogonalLevel.VectorCentralizer
import Canon.Lemmas.TensorCat.OrthogonalLevel.VectorPart
import Canon.Lemmas.TensorCat.WittBraidedEquivalent
import Canon.Lemmas.TensorCat.WittGroup.SelfReverseFermion
import Canon.TensorCat.WittTheorems.Proofs.LevelCategory

/-!
# Square roots of the Ising classes: the categories of `so(2n+1)` at level `2n+1`

The class of the category of `𝔰𝔬_{2n+1}` at level `2n+1` in the Witt group is a square root of the
class of an Ising category: `TensorCat.OrthogonalLevel.exists_wittClass_sq_eq`.  The vector
representation generates the centralizer of a fermion, this part is braided equivalent to its own
reverse, and the sixteenth power of the Gauss sum is negative.
-/

open CategoryTheory MonoidalCategory TubaWenzl QuantumGroup CartanDatum FiniteTypes Tilting
open ClassicalSeries (B)
open TensorCat.NondegenerateBraidedFusionCat

namespace TensorCat.OrthogonalLevel

variable {n : ℕ} {C : CartanDatum (Fin (B.rank n))}

/-- The order of `q ^ 2` for `𝔰𝔬_{2n+1}` at level `2n+1`. -/
theorem orderOf_levelRMatrixRoot (hn : 1 ≤ n) (hcartan : C.cartan = B.cartanMatrix n)
    (hC : C.IsSimple) :
    orderOf ((C.levelRMatrixRoot (if n = 1 then 6 else 2 * n + 1) ^ C.index) ^ 2) = 8 * n := by
  rw [hC.orderOf_levelRMatrixRoot_zpow_index_sq]
  rcases hn.eq_or_lt with rfl | hn'
  · obtain rfl := eq_typeA_one hC
    have h : (typeA 1).lacingNumber * (6 + (typeA 1).dualCoxeterNumber) = 8 := by
      rw [typeA_lacingNumber le_rfl, typeA_dualCoxeterNumber]
    exact h
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    obtain rfl := eq_typeB hC hcartan
    have h : (typeB (m + 2)).lacingNumber * (2 * (m + 2) + 1 + (typeB (m + 2)).dualCoxeterNumber) =
        8 * (m + 2) := by
      rw [lacingNumber_typeB, dualCoxeterNumber_typeB]
      ring
    rwa [if_neg (by omega)]

/-- The sixteenth power of the Gauss sum of `𝔰𝔬_{2n+1}` at level `2n+1` is negative. -/
theorem exists_neg_fpGaussSum_pow (hn : 1 ≤ n) (hcartan : C.cartan = B.cartanMatrix n)
    (hC : C.IsSimple) {k : ℕ} (hk : (if n = 1 then 6 else 2 * n + 1) = k)
    [br : BraidedCategory (quantumGroupCategory C (C.levelRMatrixRoot k ^ C.index))]
    [rr : RightRigidCategory (quantumGroupCategory C (C.levelRMatrixRoot k ^ C.index))]
    {Θ : 𝟭 (quantumGroupCategory C (C.levelRMatrixRoot k ^ C.index)) ≅ 𝟭 _}
    (hΘ : quantumGroupCategory.IsRMatrixRibbon C (C.levelRMatrixRoot k) Θ) :
    ∃ r : ℝ, r < 0 ∧
      fpGaussSum (quantumGroupCategory C (C.levelRMatrixRoot k ^ C.index)) ^ 16 = r := by
  have hpos := isPositiveTwist_levelRMatrixRoot hC k hΘ
  have := hpos.1.1
  have := SimpleClass.finite_of_isFiniteAbelian ℂ
    (quantumGroupCategory C (C.levelRMatrixRoot k ^ C.index))
  have : Nonempty (SimpleClass (quantumGroupCategory C (C.levelRMatrixRoot k ^ C.index))) :=
    ⟨SimpleClass.unit ℂ _⟩
  obtain ⟨r, hr, h⟩ : ∃ r : ℝ, r < 0 ∧ gaussSum ℂ Θ 1 ^ 16 = r := by
    rcases hn.eq_or_lt with rfl | hn'
    · obtain rfl : 6 = k := hk
      exact exists_neg_gaussSum_pow_one (br := br) (rr := rr) hC hΘ
    · obtain rfl : 2 * n + 1 = k := (if_neg (by omega)).symm.trans hk
      exact exists_neg_gaussSum_pow hn' hcartan hC hΘ
  -- the product of the two Gauss sums is the dimension
  obtain ⟨d, hd, hd'⟩ := hpos.exists_premodularDim_eq
  refine ⟨d ^ 16 / r, div_neg_of_pos_of_neg (pow_pos hd 16) hr, ?_⟩
  rw [hpos.fpGaussSum_eq, Complex.ofReal_div, Complex.ofReal_pow, ← hd', ← h,
    ← (hpos.isModular (hΘ.hasTrivialMugerCenter hC)).gaussSum_mul_gaussSum ℂ, mul_pow,
    mul_div_cancel_left₀]
  rw [h]
  exact Complex.ofReal_ne_zero.2 hr.ne

attribute [local instance] NondegenerateBraidedFusionCat.category
  NondegenerateBraidedFusionCat.preadditive NondegenerateBraidedFusionCat.linear
  NondegenerateBraidedFusionCat.monoidalCategory NondegenerateBraidedFusionCat.braidedCategory
  NondegenerateBraidedFusionCat.isFusion_obj

/-- **The category of `𝔰𝔬_{2n+1}` at level `2n+1` is a square root of an Ising category** in the
Witt group.  For `n = 1` this is the category of `𝔰𝔩₂` at level six. -/
theorem exists_wittClass_sq_eq (hn : 1 ≤ n) (hcartan : C.cartan = B.cartanMatrix n)
    {𝒞 : Type 1} [Category.{0} 𝒞] [Preadditive 𝒞] [Linear ℂ 𝒞] [MonoidalCategory 𝒞]
    [BraidedCategory 𝒞] {θ : 𝟭 𝒞 ≅ 𝟭 𝒞}
    (h : Published3.IsLevelCategory C (if n = 1 then 6 else 2 * n + 1) ⊤ θ) :
    ∃ (I : Type 1) (_ : Category.{0} I) (_ : Preadditive I) (_ : Linear ℂ I)
      (_ : MonoidalCategory I) (_ : BraidedCategory I) (hI : IsFusion ℂ I)
      (hI' : HasTrivialMugerCenter I), IsIsingBraided ℂ I ∧
        TensorCat.wittClass ℂ 𝒞 h.isFusion h.hasTrivialMugerCenter ^ 2 =
          TensorCat.wittClass ℂ I hI hI' := by
  have hC := h.1
  have := h.isFusion
  have hs := orderOf_levelRMatrixRoot hn hcartan hC
  obtain ⟨b, Θ, hΘ, e⟩ := h.exists_isBraidedEquivalent
  have hM := hΘ.hasTrivialMugerCenter hC
  generalize hk : (if n = 1 then 6 else 2 * n + 1) = k at *
  have hω := (weight_mem_alcove_iff hn hcartan hC _).2 (single_one_mem_weightsB hn)
  rw [← hs] at hω
  obtain ⟨L, hL⟩ := exists_isVectorFamily hn hcartan hC hs
  have hV := hL.hasHighestWeight _ hω
  have hF := (quantumGroupCategory.exists_simple_family hC _ hω).1
  have := IsMultitensor.monoidalPreadditiveB (k := ℂ)
    (C := quantumGroupCategory C (C.levelRMatrixRoot k ^ C.index))
  let _ : RightRigidCategory (quantumGroupCategory C (C.levelRMatrixRoot k ^ C.index)) :=
    (IsMultitensor.rigidCategory ℂ _).toRightRigidCategory
  obtain ⟨ψ, hψ, ⟨i⟩, hβ, hP⟩ := exists_fermion hn hcartan hC hs hΘ
    (isPositiveTwist_levelRMatrixRoot hC k hΘ) hM hV
  obtain ⟨I, hI, hI'⟩ := exists_isIsingBraided_wittClass_eq_sq
    ⟨quantumGroupCategory C (C.levelRMatrixRoot k ^ C.index), inferInstance, inferInstance,
      inferInstance, inferInstance, b, hF, hM⟩ i hψ hβ (powerSummand _) hP
    (isBraidedEquivalent_powerSummand_revBraided hn hcartan hC hs hV)
    (exists_neg_fpGaussSum_pow hn hcartan hC hk hΘ)
  refine ⟨I.Obj, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, hasTrivialMugerCenter_obj I, hI, (wittClassHom_bijective ℂ).1 ?_⟩
  exact (map_pow (wittClassHom ℂ) _ 2).trans ((congrArg (· ^ 2)
    (wittClass_eq_iff_isWittEquivalent.2 e.isWittEquivalent)).trans hI'.symm)

end TensorCat.OrthogonalLevel
