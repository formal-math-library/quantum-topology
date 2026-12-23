import Canon.Other.Proofs.Category.DualClosed
import Canon.Other.Proofs.Lemmas.QuantumGroup.NaturalRMatrix
import Canon.Other.Proofs.Lemmas.QuantumGroup.RankOne.BraidingMap
import Canon.Other.Proofs.Lemmas.QuantumGroup.RankOne.Ribbon
import Canon.Other.Proofs.QuantumGroup.RMatrixAction

/-!
# The braided category of tilting modules of quantum `sl₂`

At every parameter `ζ = s ^ 2` the R-matrix makes the tilting modules a braided category, and each
component of the braiding is the commutor of the R-matrix.

## Main definitions and results

* `Canon.LusztigSpecialisation.rankOneBraided`
* `Canon.LusztigSpecialisation.isRMatrixCommutor_rankOneBraiding`
-/

noncomputable section

open CategoryTheory MonoidalCategory TensorProduct
open scoped TensorProduct

namespace Canon.LusztigSpecialisation

open CartanDatum (typeA)

variable {k : Type} [Field k] [CharZero k] {ζ s : kˣ}
  {X Y Z : FinDimModule k (LusztigSpecialisation (typeA 1) ζ)}
  (hX : IsTypeOne (typeA 1) ζ X) (hY : IsTypeOne (typeA 1) ζ Y) (hZ : IsTypeOne (typeA 1) ζ Z)
  (hs : s ^ 2 = ζ)

/-- A morphism commutes with `E^(m)`. -/
lemma hom_eAct (f : X ⟶ Y) (m : ℕ) (x : X) :
    f.hom.hom.hom (eAct X m x) = eAct Y m (f.hom.hom.hom x) :=
  FinDimModule.comm_apply f _ x

/-- A morphism commutes with `F^(m)`. -/
lemma hom_fAct (f : X ⟶ Y) (m : ℕ) (x : X) :
    f.hom.hom.hom (fAct X m x) = fAct Y m (f.hom.hom.hom x) :=
  FinDimModule.comm_apply f _ x

lemma rMatrixSwap_naturality_left (f : X ⟶ Y) :
    rMatrixSwap hY hZ s ∘ₗ f.hom.hom.hom.rTensor Z =
      f.hom.hom.hom.lTensor Z ∘ₗ rMatrixSwap hX hZ s := by
  refine ext_weight_tmul hX hZ fun μ x hx τ z hz => ?_
  have hB : ∀ m, raisingBound hX + raisingBound hY ≤ m → eAct Y m (f.hom.hom.hom x) = 0 :=
    fun m hm => by rw [eAct_eq_zero_of_le hY (by omega), LinearMap.zero_apply]
  have hB' : ∀ m, raisingBound hX + raisingBound hY ≤ m → eAct X m x = 0 :=
    fun m hm => by rw [eAct_eq_zero_of_le hX (by omega), LinearMap.zero_apply]
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.rTensor_tmul,
    rMatrixSwap_tmul hY hZ (hom_mem_weightSpace f hx) hz hB, rMatrixSwap_tmul hX hZ hx hz hB',
    map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [map_smul, LinearMap.lTensor_tmul, hom_eAct]

lemma rMatrixSwap_naturality_right (f : Y ⟶ Z) :
    rMatrixSwap hX hZ s ∘ₗ f.hom.hom.hom.lTensor X =
      f.hom.hom.hom.rTensor X ∘ₗ rMatrixSwap hX hY s := by
  refine ext_weight_tmul hX hY fun μ x hx ν y hy => ?_
  have hB : ∀ m, raisingBound hX ≤ m → eAct X m x = 0 :=
    fun m hm => by rw [eAct_eq_zero_of_le hX hm, LinearMap.zero_apply]
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.lTensor_tmul,
    rMatrixSwap_tmul hX hZ hx (hom_mem_weightSpace f hy) hB, rMatrixSwap_tmul hX hY hx hy hB,
    map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [map_smul, LinearMap.rTensor_tmul, hom_fAct]

include hs in
/-- The hexagon in the second factor. -/
lemma rMatrixSwap_hexagon_forward :
    (TensorProduct.assoc k Y Z X).toLinearMap ∘ₗ
        rMatrixSwap hX (isTypeOne_tensor hY hZ) s ∘ₗ (TensorProduct.assoc k X Y Z).toLinearMap =
      (rMatrixSwap hX hZ s).lTensor Y ∘ₗ (TensorProduct.assoc k Y X Z).toLinearMap ∘ₗ
        (rMatrixSwap hX hY s).rTensor Z := by
  refine ext_weight_tmul₃ hX hY hZ fun μ x hx ν y hy τ z hz => ?_
  set B := raisingBound hX
  have hB : ∀ u : X, ∀ m, B ≤ m → eAct X m u = 0 := fun u m hm => by
    rw [eAct_eq_zero_of_le hX hm, LinearMap.zero_apply]
  let T : ℕ → ℕ → Y ⊗[k] (Z ⊗[k] X) := fun j i =>
    (rankOneRCoeff ζ j * rankOneRCoeff ζ i * qBinom ζ (j + i) j *
      unitZpow s ((μ 0 + 2 * j + 2 * i) * (τ 0 - 2 * i) + (μ 0 + 2 * j) * (ν 0 - 2 * j))) •
      (fAct Y j y ⊗ₜ (fAct Z i z ⊗ₜ eAct X (j + i) x))
  have hL : (TensorProduct.assoc k Y Z X).toLinearMap
      (rMatrixSwap hX (isTypeOne_tensor hY hZ) s (x ⊗ₜ (y ⊗ₜ z))) =
        ∑ m ∈ Finset.range B, ∑ j ∈ Finset.range (m + 1), T j (m - j) := by
    rw [rMatrixSwap_tmul hX (isTypeOne_tensor hY hZ) hx (tmul_mem_weightSpace hy hz) (hB x),
      map_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [map_smul, fAct, action_dividedF_tmul hs hy z m, TensorProduct.sum_tmul, map_sum,
      Finset.smul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le (Finset.mem_range_succ_iff.1 hj)
    simp only [T, Nat.add_sub_cancel_left]
    rw [← TensorProduct.smul_tmul', map_smul, LinearEquiv.coe_coe, TensorProduct.assoc_tmul,
      smul_smul]
    congr 1
    rw [rankOneRCoeff_add, coe_zpow_eq_unitZpow hs]
    have e : unitZpow s (2 * ((j : ℤ) * i)) *
        unitZpow s ((μ 0 + 2 * ((j + i : ℕ) : ℤ)) * ((ν + τ) 0 - 2 * ((j + i : ℕ) : ℤ))) *
        unitZpow s (2 * ((j : ℤ) * (((j + i : ℕ) : ℤ) - j)) +
          -2 * (ν 0 * (((j + i : ℕ) : ℤ) - j))) =
        unitZpow s ((μ 0 + 2 * j + 2 * i) * (τ 0 - 2 * i) +
          (μ 0 + 2 * j) * (ν 0 - 2 * j)) := by
      rw [unitZpow_mul, unitZpow_mul]
      congr 1
      simp only [Pi.add_apply, Nat.cast_add]
      ring
    linear_combination (rankOneRCoeff ζ j * rankOneRCoeff ζ i * qBinom ζ (j + i) j) * e
  have hR : (rMatrixSwap hX hZ s).lTensor Y ((TensorProduct.assoc k Y X Z).toLinearMap
      ((rMatrixSwap hX hY s).rTensor Z ((x ⊗ₜ y) ⊗ₜ z))) =
        ∑ j ∈ Finset.range B, ∑ i ∈ Finset.range B, T j i := by
    rw [LinearMap.rTensor_tmul, rMatrixSwap_tmul hX hY hx hy (hB x), TensorProduct.sum_tmul,
      map_sum, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← TensorProduct.smul_tmul', map_smul, map_smul, LinearEquiv.coe_coe,
      TensorProduct.assoc_tmul, LinearMap.lTensor_tmul,
      rMatrixSwap_tmul hX hZ (eAct_mem hx j) hz (hB _), TensorProduct.tmul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hsymm := qBinom_symm ζ (show j ≤ j + i by omega)
    rw [Nat.add_sub_cancel_left] at hsymm
    simp only [T]
    rw [eAct_eAct, TensorProduct.tmul_smul, TensorProduct.tmul_smul, TensorProduct.tmul_smul,
      smul_smul, smul_smul, add_comm i j, hsymm, ← unitZpow_mul]
    congr 1
    ring
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.assoc_tmul]
  refine hL.trans (Eq.trans ?_ hR.symm)
  rw [Finset.sum_range_diag_flip]
  refine Finset.sum_congr rfl fun j _ => ?_
  refine Finset.sum_subset (Finset.range_mono (by omega)) fun i _ hi => ?_
  simp only [Finset.mem_range] at hi
  simp only [T]
  rw [hB x (j + i) (by omega), TensorProduct.tmul_zero, TensorProduct.tmul_zero, smul_zero]

include hs in
/-- The hexagon in the first factor. -/
lemma rMatrixSwap_hexagon_reverse :
    (TensorProduct.assoc k Z X Y).symm.toLinearMap ∘ₗ
        rMatrixSwap (isTypeOne_tensor hX hY) hZ s ∘ₗ
          (TensorProduct.assoc k X Y Z).symm.toLinearMap =
      (rMatrixSwap hX hZ s).rTensor Y ∘ₗ (TensorProduct.assoc k X Z Y).symm.toLinearMap ∘ₗ
        (rMatrixSwap hY hZ s).lTensor X := by
  refine ext_weight_tmul₃' hX hY hZ fun μ x hx ν y hy τ z hz => ?_
  set B := raisingBound hX + raisingBound hY
  have hBX : ∀ u : X, ∀ m, raisingBound hX ≤ m → eAct X m u = 0 := fun u m hm => by
    rw [eAct_eq_zero_of_le hX hm, LinearMap.zero_apply]
  have hBY : ∀ u : Y, ∀ m, raisingBound hY ≤ m → eAct Y m u = 0 := fun u m hm => by
    rw [eAct_eq_zero_of_le hY hm, LinearMap.zero_apply]
  have hB : ∀ m, B ≤ m → eAct (X ⊗ Y) m (x ⊗ₜ[k] y) = 0 := fun m hm => by
    rw [eAct, action_dividedE_tmul hs x hy m]
    refine Finset.sum_eq_zero fun j _ => ?_
    rcases le_or_gt (raisingBound hX) j with h | h
    · rw [show X.action (ofForm _ ζ (lusztigForm.dividedE _ 0 j)) x = 0 from hBX x j h,
        TensorProduct.zero_tmul, smul_zero]
    · rw [show Y.action (ofForm _ ζ (lusztigForm.dividedE _ 0 (m - j))) y = 0 from
        hBY y (m - j) (by omega), TensorProduct.tmul_zero, smul_zero]
  let T : ℕ → ℕ → (Z ⊗[k] X) ⊗[k] Y := fun j i =>
    (rankOneRCoeff ζ j * rankOneRCoeff ζ i * qBinom ζ (j + i) j *
      unitZpow s ((μ 0 + 2 * j) * (τ 0 - 2 * i - 2 * j) + (ν 0 + 2 * i) * (τ 0 - 2 * i))) •
      ((fAct Z (j + i) z ⊗ₜ eAct X j x) ⊗ₜ eAct Y i y)
  have hL : (TensorProduct.assoc k Z X Y).symm.toLinearMap
      (rMatrixSwap (isTypeOne_tensor hX hY) hZ s ((x ⊗ₜ y) ⊗ₜ z)) =
        ∑ m ∈ Finset.range B, ∑ j ∈ Finset.range (m + 1), T j (m - j) := by
    rw [rMatrixSwap_tmul (isTypeOne_tensor hX hY) hZ (tmul_mem_weightSpace hx hy) hz hB, map_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [map_smul, eAct, action_dividedE_tmul hs x hy m, TensorProduct.tmul_sum, map_sum,
      Finset.smul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le (Finset.mem_range_succ_iff.1 hj)
    simp only [T, Nat.add_sub_cancel_left]
    rw [TensorProduct.tmul_smul, map_smul, LinearEquiv.coe_coe, TensorProduct.assoc_symm_tmul,
      smul_smul]
    congr 1
    rw [rankOneRCoeff_add, coe_zpow_eq_unitZpow hs]
    have e : unitZpow s (2 * ((j : ℤ) * i)) *
        unitZpow s (((μ + ν) 0 + 2 * ((j + i : ℕ) : ℤ)) * (τ 0 - 2 * ((j + i : ℕ) : ℤ))) *
        unitZpow s (-2 * ((j : ℤ) * (((j + i : ℕ) : ℤ) - j)) +
          2 * ((ν 0 + 2 * (((j + i : ℕ) : ℤ) - j)) * j)) =
        unitZpow s ((μ 0 + 2 * j) * (τ 0 - 2 * i - 2 * j) +
          (ν 0 + 2 * i) * (τ 0 - 2 * i)) := by
      rw [unitZpow_mul, unitZpow_mul]
      congr 1
      simp only [Pi.add_apply, Nat.cast_add]
      ring
    linear_combination (rankOneRCoeff ζ j * rankOneRCoeff ζ i * qBinom ζ (j + i) j) * e
  have hR : (rMatrixSwap hX hZ s).rTensor Y ((TensorProduct.assoc k X Z Y).symm.toLinearMap
      ((rMatrixSwap hY hZ s).lTensor X (x ⊗ₜ (y ⊗ₜ z)))) =
        ∑ j ∈ Finset.range B, ∑ i ∈ Finset.range B, T j i := by
    rw [LinearMap.lTensor_tmul, rMatrixSwap_tmul hY hZ hy hz (B := B)
      (fun m hm => hBY y m (by omega)), TensorProduct.tmul_sum, map_sum, map_sum, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [TensorProduct.tmul_smul, map_smul, map_smul, LinearEquiv.coe_coe,
      TensorProduct.assoc_symm_tmul, LinearMap.rTensor_tmul,
      rMatrixSwap_tmul hX hZ hx (fAct_mem hz i) (B := B) (fun m hm => hBX x m (by omega)),
      TensorProduct.sum_tmul, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [T]
    rw [fAct_fAct]
    simp only [← TensorProduct.smul_tmul', smul_smul]
    rw [← unitZpow_mul]
    congr 1
    ring
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.assoc_symm_tmul]
  refine hL.trans (Eq.trans ?_ hR.symm)
  rw [Finset.sum_range_diag_flip]
  refine Finset.sum_congr rfl fun j _ => ?_
  refine Finset.sum_subset (Finset.range_mono (by omega)) fun i _ hi => ?_
  simp only [Finset.mem_range] at hi
  simp only [T]
  rcases le_or_gt (raisingBound hX) j with h | h
  · rw [hBX x j h, TensorProduct.tmul_zero, TensorProduct.zero_tmul, smul_zero]
  · rw [hBY y i (by omega), TensorProduct.tmul_zero, smul_zero]

include hs in
/-- The swap after the series of the R-matrix is the commutor of any two modules of type one. -/
theorem isRMatrixCommutor_rMatrixSwap :
    IsRMatrixCommutor (typeA 1) ζ s [0] X Y (rMatrixSwap hX hY s) := by
  refine ⟨(TensorProduct.comm k X Y).symm.toLinearMap ∘ₗ
    rMatrixSwap hX hY s, ⟨by rw [NaturalModule.weightDenominator_A1, hs],
      NaturalModule.isLongestWord_A1, hX, hY,
      fun μ ν v hv w hw => ?_⟩, ?_⟩
  · let g : ℕ → X ⊗[k] Y := fun n =>
      (rankOneRCoeff ζ n * unitZpow s ((μ 0 + 2 * n) * (ν 0 - 2 * n))) •
        (eAct X n v ⊗ₜ fAct Y n w)
    let e : (Fin [(0 : Fin 1)].length → ℕ) ≃ ℕ :=
      { toFun := fun m => m 0
        invFun := fun n _ => n
        left_inv := fun m => funext fun j =>
          congrArg m (Fin.ext (by have := j.isLt; simp at this ⊢))
        right_inv := fun n => rfl }
    have hterm : ∀ m, rMatrixTerm (typeA 1) ζ s [(0 : Fin 1)] X Y m μ ν v w = g (e m) :=
      fun m => by
        rw [rMatrixTerm, NaturalModule.formMonomialE_eq, NaturalModule.formMonomialF_eq,
          NaturalModule.monomialWeight_A1, NaturalModule.symmetriserGcd_A1,
          NaturalModule.weightExponent_A1]
        simp only [g]
        congr 2
        · simp [rMatrixCoefficient, rankOneRCoeff, CartanDatum.typeA, e]
        · simp [e]
    have hB : ∀ n, raisingBound hX ≤ n → eAct X n v = 0 := fun n hn => by
      rw [eAct_eq_zero_of_le hX hn, LinearMap.zero_apply]
    have hsupp : Function.support g ⊆ Finset.range (raisingBound hX) := fun n hn => by
      by_contra h
      refine hn ?_
      simp only [g]
      rw [hB n (by simpa using h), TensorProduct.zero_tmul, smul_zero]
    refine ⟨((Finset.range (raisingBound hX)).finite_toSet.preimage
      e.injective.injOn).subset fun m hm => hsupp ?_, ?_⟩
    · simpa [Function.mem_support, hterm] using hm
    · rw [finsum_congr hterm, finsum_comp_equiv e (f := g),
        finsum_eq_sum_of_support_subset _ hsupp, LinearMap.comp_apply, LinearEquiv.coe_coe,
        rMatrixSwap_tmul hX hY hv hw hB, map_sum]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [map_smul, TensorProduct.comm_symm_tmul]
  · refine LinearMap.ext fun t => ?_
    exact ((TensorProduct.comm k X Y).apply_symm_apply _).symm

/-- The braiding of two modules of type one. -/
def rMatrixBraidingIso : X ⊗ Y ≅ Y ⊗ X :=
  FinDimModule.isoMk
    (LinearEquiv.toFGModuleCatIso
      (LinearEquiv.ofBijective (rMatrixSwap hX hY s) (bijective_rMatrixSwap hX hY s)))
    (rMatrixSwap_comp_action hX hY hs)

section Category

variable [(tiltingModules (typeA 1) ζ).IsMonoidal]

/-- The tilting modules braided by the R-matrix. -/
@[instance_reducible]
def rankOneBraided :
    BraidedCategory (ObjectProperty.FullSubcategory (tiltingModules (typeA 1) ζ)) where
  braiding X Y := ObjectProperty.isoMk _ (rMatrixBraidingIso X.property.1 Y.property.1 hs)
  braiding_naturality_right X Y Z f := ObjectProperty.hom_ext _ <| FinDimModule.hom_ext <|
    FGModuleCat.hom_ext <|
      rMatrixSwap_naturality_right X.property.1 Y.property.1 Z.property.1 f.hom
  braiding_naturality_left {X Y} f Z := ObjectProperty.hom_ext _ <| FinDimModule.hom_ext <|
    FGModuleCat.hom_ext <|
      rMatrixSwap_naturality_left X.property.1 Y.property.1 Z.property.1 f.hom
  hexagon_forward X Y Z := ObjectProperty.hom_ext _ <| FinDimModule.hom_ext <|
    FGModuleCat.hom_ext <|
      rMatrixSwap_hexagon_forward X.property.1 Y.property.1 Z.property.1 hs
  hexagon_reverse X Y Z := ObjectProperty.hom_ext _ <| FinDimModule.hom_ext <|
    FGModuleCat.hom_ext <|
      rMatrixSwap_hexagon_reverse X.property.1 Y.property.1 Z.property.1 hs

/-- The braiding has the formula of the R-matrix on weight vectors. -/
theorem isRankOneBraiding_rankOneBraided :
    letI := rankOneBraided hs
    IsRankOneBraiding ζ s :=
  fun X Y _ _ _ hx _ hy _ hB => rMatrixSwap_tmul X.property.1 Y.property.1 hx hy hB

/-- On every pair of tilting modules the braiding is the commutor of the R-matrix. -/
theorem isRMatrixCommutor_rankOneBraiding
    (X Y : ObjectProperty.FullSubcategory (tiltingModules (typeA 1) ζ)) :
    letI := rankOneBraided hs
    IsRMatrixCommutor (typeA 1) ζ s [0] X.obj Y.obj
      (BraidedCategory.braiding X Y).hom.hom.hom.hom.hom :=
  isRMatrixCommutor_rMatrixSwap X.property.1 Y.property.1 hs

include hs in
/-- Some braiding of the tilting modules is that of the R-matrix at `s`. -/
theorem exists_braided_isRMatrixCommutor :
    ∃ b : BraidedCategory (ObjectProperty.FullSubcategory (tiltingModules (typeA 1) ζ)),
      ∀ X Y, IsRMatrixCommutor (typeA 1) ζ s [0] X.obj Y.obj
        (b.braiding X Y).hom.hom.hom.hom.hom :=
  ⟨rankOneBraided hs, isRMatrixCommutor_rankOneBraiding hs⟩

/-- No other braiding of the tilting modules is that of the R-matrix at `s`. -/
theorem eq_rankOneBraided
    {b : BraidedCategory (ObjectProperty.FullSubcategory (tiltingModules (typeA 1) ζ))}
    (hb : ∀ X Y, IsRMatrixCommutor (typeA 1) ζ s [0] X.obj Y.obj
      (b.braiding X Y).hom.hom.hom.hom.hom) :
    b = rankOneBraided hs := by
  have h : b.braiding = (rankOneBraided hs).braiding := by
    funext X Y
    obtain ⟨R, hR, hc⟩ := hb X Y
    obtain ⟨R', hR', hc'⟩ := isRMatrixCommutor_rankOneBraiding hs X Y
    refine Iso.ext (ObjectProperty.hom_ext _ (FinDimModule.hom_ext (FGModuleCat.hom_ext ?_)))
    exact hc.trans ((congrArg _ (hR.unique hR')).trans hc'.symm)
  obtain ⟨β, _, _, _, _⟩ := b
  subst h
  rfl

end Category

end Canon.LusztigSpecialisation

end
