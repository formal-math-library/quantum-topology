import Canon.Other.Proofs.Lemmas.QuantumGroup.Unrolled.RMatrix
import Canon.Other.Proofs.QuantumGroup.Unrolled.Hopf

/-!
# The R-matrix on weight modules

On weight modules the action of the R-matrix is invertible and exchanges the comultiplication
with its opposite, so that the flip after it is a map of modules.
-/

noncomputable section

open CategoryTheory MonoidalCategory
open scoped TensorProduct
open Canon.FinDimModule (pairAction)

namespace Canon.UnrolledQuantumGroup

variable {r : ℕ} [r.AtLeastTwo] {X Y : FinDimModule ℂ (UnrolledQuantumGroup.Carrier r)}

lemma E_pow_mem_weightSpace {μ : ℂ} {x : X} (hx : x ∈ weightSpace X μ) (n : ℕ) :
    X.action (E ^ n) x ∈ weightSpace X (μ + 2 * n) := by
  rw [mem_weightSpace, ← Module.End.mul_apply, ← map_mul, H_mul_E_pow, map_add, map_mul, map_smul,
    LinearMap.add_apply, Module.End.mul_apply, mem_weightSpace.1 hx, map_smul, LinearMap.smul_apply,
    add_smul]

lemma F_pow_mem_weightSpace {μ : ℂ} {x : X} (hx : x ∈ weightSpace X μ) (n : ℕ) :
    X.action (F ^ n) x ∈ weightSpace X (μ - 2 * n) := by
  rw [mem_weightSpace, ← Module.End.mul_apply, ← map_mul, H_mul_F_pow, map_sub, map_mul, map_smul,
    LinearMap.sub_apply, Module.End.mul_apply, mem_weightSpace.1 hx, map_smul, LinearMap.smul_apply,
    sub_smul]

lemma E_mem_weightSpace {μ : ℂ} {x : X} (hx : x ∈ weightSpace X μ) :
    X.action E x ∈ weightSpace X (μ + 2) := by
  simpa using E_pow_mem_weightSpace hx 1

lemma F_mem_weightSpace {μ : ℂ} {x : X} (hx : x ∈ weightSpace X μ) :
    X.action F x ∈ weightSpace X (μ - 2) := by
  simpa using F_pow_mem_weightSpace hx 1

/-- Linear maps on the tensor product of two weight modules that agree on the products of weight
vectors are equal. -/
lemma tensor_ext_weight {W : Type*} [AddCommGroup W] [Module ℂ W] (hX : isWeightModule r X)
    (hY : isWeightModule r Y) {f g : X ⊗[ℂ] Y →ₗ[ℂ] W}
    (h : ∀ μ ν, ∀ x ∈ weightSpace X μ, ∀ y ∈ weightSpace Y ν, f (x ⊗ₜ y) = g (x ⊗ₜ y)) :
    f = g := by
  refine TensorProduct.ext (linearMap_ext_of_iSup hX.1 fun μ x hx =>
    linearMap_ext_of_iSup hY.1 fun ν y hy => h μ ν x hx y hy)

section

variable (hX : isWeightModule r X) (hY : isWeightModule r Y)
include hX hY

lemma qPowHH_mul_E :
    qPowHH X Y * pairAction X Y
        ((1 : UnrolledQuantumGroup.Carrier r) ⊗ₜ[ℂ] E + E ⊗ₜ[ℂ] Kinv) =
      pairAction X Y (E ⊗ₜ[ℂ] (1 : UnrolledQuantumGroup.Carrier r) + K ⊗ₜ[ℂ] E) * qPowHH X Y := by
  refine tensor_ext_weight hX hY fun μ ν x hx y hy => ?_
  simp only [Module.End.mul_apply, map_add, LinearMap.add_apply, qPowHH_tmul hx hy, map_smul,
    FinDimModule.pairAction_tmul, map_one, Module.End.one_apply, hY.action_Kinv hy, hX.2 μ x hx,
    TensorProduct.tmul_smul, ← TensorProduct.smul_tmul',
    qPowHH_tmul hx (E_mem_weightSpace hy), qPowHH_tmul (E_mem_weightSpace hx) hy, smul_smul,
    smul_add, ← qPow_add]
  rw [add_comm, show μ * ν / 2 + μ = μ * (ν + 2) / 2 by ring,
    show -ν + (μ + 2) * ν / 2 = μ * ν / 2 by ring]

lemma qPowHH_mul_F :
    qPowHH X Y * pairAction X Y
        ((K : UnrolledQuantumGroup.Carrier r) ⊗ₜ[ℂ] F +
          F ⊗ₜ[ℂ] (1 : UnrolledQuantumGroup.Carrier r)) =
      pairAction X Y (F ⊗ₜ[ℂ] (Kinv : UnrolledQuantumGroup.Carrier r) +
        (1 : UnrolledQuantumGroup.Carrier r) ⊗ₜ F) *
        qPowHH X Y := by
  refine tensor_ext_weight hX hY fun μ ν x hx y hy => ?_
  simp only [Module.End.mul_apply, map_add, LinearMap.add_apply, qPowHH_tmul hx hy, map_smul,
    FinDimModule.pairAction_tmul, map_one, Module.End.one_apply, hY.action_Kinv hy, hX.2 μ x hx,
    TensorProduct.tmul_smul, ← TensorProduct.smul_tmul',
    qPowHH_tmul hx (F_mem_weightSpace hy), qPowHH_tmul (F_mem_weightSpace hx) hy, smul_smul,
    smul_add, ← qPow_add]
  rw [add_comm, show μ + μ * (ν - 2) / 2 = μ * ν / 2 by ring,
    show μ * ν / 2 + -ν = (μ - 2) * ν / 2 by ring]

lemma qPowHH_mul_pairAction {a : UnrolledQuantumGroup.Carrier r ⊗[ℂ] UnrolledQuantumGroup.Carrier r}
    (ha : ∀ μ ν, ∀ x ∈ weightSpace X μ, ∀ y ∈ weightSpace Y ν,
      ∃ c : ℂ, pairAction X Y a (x ⊗ₜ y) = c • (x ⊗ₜ[ℂ] y)) :
    qPowHH X Y * pairAction X Y a = pairAction X Y a * qPowHH X Y := by
  refine tensor_ext_weight hX hY fun μ ν x hx y hy => ?_
  obtain ⟨c, hc⟩ := ha μ ν x hx y hy
  simp only [Module.End.mul_apply, hc, qPowHH_tmul hx hy, map_smul, smul_comm c]

/-- The R-matrix exchanges the comultiplication with its opposite. -/
lemma rMatrixAction_intertwines (u : UnrolledQuantumGroup.Carrier r) :
    rMatrixAction X Y * pairAction X Y (Coalgebra.comul u) =
      pairAction X Y (tensorFlip ℂ (Coalgebra.comul u)) * rMatrixAction X Y := by
  have step : ∀ {a b : UnrolledQuantumGroup.Carrier r ⊗[ℂ] UnrolledQuantumGroup.Carrier r} {c},
      rMatrixSum r * a = b * rMatrixSum r →
      qPowHH X Y * pairAction X Y b = pairAction X Y c * qPowHH X Y →
      rMatrixAction X Y * pairAction X Y a = pairAction X Y c * rMatrixAction X Y := by
    intro a b c h₁ h₂
    rw [rMatrixAction, mul_assoc, ← map_mul, h₁, map_mul, ← mul_assoc, h₂, mul_assoc]
  have hu : u ∈ Algebra.adjoin ℂ ({E, F, H, K, Kinv} : Set (UnrolledQuantumGroup.Carrier r)) :=
    adjoin_generators ▸ Algebra.mem_top
  induction hu using Algebra.adjoin_induction with
  | algebraMap c =>
    rw [← Bialgebra.comulAlgHom_apply, AlgHom.commutes, AlgEquiv.commutes, AlgHom.commutes]
    exact (Algebra.commutes c (rMatrixAction X Y)).symm
  | add a b _ _ ha hb => simp only [map_add, mul_add, add_mul, ha, hb]
  | mul a b _ _ ha hb =>
    rw [Bialgebra.comul_mul, map_mul, map_mul, map_mul, ← mul_assoc, ha, mul_assoc, hb, mul_assoc]
  | mem v hv =>
    rcases hv with rfl | rfl | rfl | rfl | rfl
    · refine step (by rw [comul_E]; exact rMatrixSum_mul_comul_E) ?_
      rw [qPowHH_mul_E hX hY]
      simp [tensorFlip]
    · refine step (by rw [comul_F]; exact rMatrixSum_mul_comul_F) ?_
      rw [qPowHH_mul_F hX hY]
      simp [tensorFlip]
    · refine step (by rw [comul_H]; exact commute_rMatrixSum_H.eq.symm) ?_
      rw [qPowHH_mul_pairAction hX hY fun μ ν x hx y hy => ⟨μ + ν, by
        simp [mem_weightSpace.1 hx, mem_weightSpace.1 hy, ← TensorProduct.smul_tmul',
          TensorProduct.tmul_smul, add_smul]⟩]
      simp [tensorFlip, add_comm]
    · refine step (by rw [comul_K]; exact commute_rMatrixSum_K.eq.symm) ?_
      rw [qPowHH_mul_pairAction hX hY fun μ ν x hx y hy => ⟨qPow r μ * qPow r ν, by
        simp [hX.2 μ x hx, hY.2 ν y hy, ← TensorProduct.smul_tmul', TensorProduct.tmul_smul,
          smul_smul, mul_comm]⟩]
      simp [tensorFlip]
    · refine step (by rw [comul_Kinv]; exact commute_rMatrixSum_Kinv.eq.symm) ?_
      rw [qPowHH_mul_pairAction hX hY fun μ ν x hx y hy => ⟨qPow r (-μ) * qPow r (-ν), by
        simp [hX.action_Kinv hx, hY.action_Kinv hy, ← TensorProduct.smul_tmul',
          TensorProduct.tmul_smul, smul_smul, mul_comm]⟩]
      simp [tensorFlip]

lemma isUnit_qPowHH : IsUnit (qPowHH X Y) := by
  rw [Module.End.isUnit_iff]
  set Q' := eigenMap (pairAction X Y ((H : UnrolledQuantumGroup.Carrier r) ⊗ₜ[ℂ] H))
    fun ν => qPow r (-(ν / 2))
  have h₁ : Q' * qPowHH X Y = 1 := by
    refine tensor_ext_weight hX hY fun μ ν x hx y hy => ?_
    have h : pairAction X Y ((H : UnrolledQuantumGroup.Carrier r) ⊗ₜ[ℂ] H) (x ⊗ₜ y) =
        (μ * ν) • (x ⊗ₜ[ℂ] y) := by
      simp [mem_weightSpace.1 hx, mem_weightSpace.1 hy, TensorProduct.tmul_smul,
        ← TensorProduct.smul_tmul', smul_smul, mul_comm]
    rw [Module.End.mul_apply, qPowHH_tmul hx hy, map_smul, eigenMap_apply h, smul_smul,
      qPow_mul_neg, one_smul, Module.End.one_apply]
  have hinj : Function.Injective (qPowHH X Y) := fun a b hab => by
    have := congrArg Q' hab
    rwa [← Module.End.mul_apply, ← Module.End.mul_apply, h₁] at this
  exact ⟨hinj, LinearMap.injective_iff_surjective.1 hinj⟩

lemma isUnit_rMatrixAction : IsUnit (rMatrixAction X Y) :=
  (isUnit_qPowHH hX hY).mul (isUnit_rMatrixSum.map (pairAction X Y))

end

/-- The flip after the action of the R-matrix. -/
def rMatrixBraiding (X Y : FinDimModule ℂ (UnrolledQuantumGroup.Carrier r)) :
    X ⊗[ℂ] Y →ₗ[ℂ] Y ⊗[ℂ] X :=
  (TensorProduct.comm ℂ X Y).toLinearMap ∘ₗ rMatrixAction X Y

lemma rMatrixBraiding_comm (hX : isWeightModule r X) (hY : isWeightModule r Y)
    (u : UnrolledQuantumGroup.Carrier r) :
    rMatrixBraiding X Y ∘ₗ FinDimModule.tensorAction X Y u =
      FinDimModule.tensorAction Y X u ∘ₗ rMatrixBraiding X Y := by
  refine LinearMap.ext fun t => ?_
  show TensorProduct.comm ℂ X Y (rMatrixAction X Y (pairAction X Y (Coalgebra.comul u) t)) =
    pairAction Y X (Coalgebra.comul u) (TensorProduct.comm ℂ X Y (rMatrixAction X Y t))
  rw [← Module.End.mul_apply, rMatrixAction_intertwines hX hY, Module.End.mul_apply,
    FinDimModule.comm_pairAction]
  congr 2
  exact TensorProduct.comm_comm _ _ _ _

/-- The braiding map on weight vectors. -/
lemma rMatrixBraiding_tmul {μ ν : ℂ} {x : X} {y : Y} (hx : x ∈ weightSpace X μ)
    (hy : y ∈ weightSpace Y ν) :
    rMatrixBraiding X Y (x ⊗ₜ y) = ∑ n ∈ Finset.range r,
      (rMatrixCoeff r n * qPow r ((μ + 2 * n) * (ν - 2 * n) / 2)) •
        (Y.action (F ^ n) y ⊗ₜ[ℂ] X.action (E ^ n) x) := by
  simp only [rMatrixBraiding, rMatrixAction, rMatrixSum, LinearMap.comp_apply, LinearEquiv.coe_coe,
    Module.End.mul_apply, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
    FinDimModule.pairAction_tmul,
    qPowHH_tmul (E_pow_mem_weightSpace hx _) (F_pow_mem_weightSpace hy _),
    TensorProduct.comm_tmul, smul_smul]

lemma rMatrixBraiding_natural {X' Y' : FinDimModule ℂ (UnrolledQuantumGroup.Carrier r)} (f : X ⟶ X')
    (g : Y ⟶ Y') (hX : isWeightModule r X) (hY : isWeightModule r Y) (t : X ⊗[ℂ] Y) :
    rMatrixBraiding X' Y' (TensorProduct.map f.hom.hom.hom g.hom.hom.hom t) =
      TensorProduct.map g.hom.hom.hom f.hom.hom.hom (rMatrixBraiding X Y t) := by
  refine LinearMap.congr_fun (f := rMatrixBraiding X' Y' ∘ₗ TensorProduct.map f.hom.hom.hom
    g.hom.hom.hom) (g := TensorProduct.map g.hom.hom.hom f.hom.hom.hom ∘ₗ rMatrixBraiding X Y)
    (tensor_ext_weight hX hY fun μ ν x hx y hy => ?_) t
  have hfx : f.hom.hom.hom x ∈ weightSpace X' μ := by
    rw [mem_weightSpace, ← FinDimModule.comm_apply, mem_weightSpace.1 hx, map_smul]
  have hgy : g.hom.hom.hom y ∈ weightSpace Y' ν := by
    rw [mem_weightSpace, ← FinDimModule.comm_apply, mem_weightSpace.1 hy, map_smul]
  simp only [LinearMap.comp_apply, TensorProduct.map_tmul, rMatrixBraiding_tmul hfx hgy,
    rMatrixBraiding_tmul hx hy, map_sum, map_smul, FinDimModule.comm_apply]

lemma rMatrixCoeff_mul {m n : ℕ} (h : m + n < r) :
    rMatrixCoeff r m * rMatrixCoeff r n =
      rMatrixCoeff r (m + n) * (qPow r (-(m * n : ℂ)) * qBinom (qRoot r) (m + n) m) := by
  have hb : qBracket r 1 ≠ 0 := qBracket_one_ne_zero
  have hp : ∀ k, ∏ j ∈ Finset.range k, qBracket r (j + 1 : ℕ) =
      qBracket r 1 ^ k * qFactorial (qRoot r) k := by
    intro k
    induction k with
    | zero => simp [qFactorial_zero]
    | succ k ih =>
      rw [Finset.prod_range_succ, ih, qFactorial_succ, ← qBracket_one_mul_qNat, pow_succ]; ring
  have e := qBinom_mul_qFactorial (qRoot r) m n
  have h₁ := qFactorial_qRoot_ne_zero (r := r) (show m < r by omega)
  have h₂ := qFactorial_qRoot_ne_zero (r := r) (show n < r by omega)
  have h₃ := qFactorial_qRoot_ne_zero (r := r) h
  have hq : qPow r ((m + n : ℕ) * ((m + n : ℕ) - 1) / 2) * qPow r (-(m * n : ℂ)) =
      qPow r (m * (m - 1) / 2) * qPow r (n * (n - 1) / 2) := by
    rw [← qPow_add, ← qPow_add]; congr 1; push_cast; ring
  simp only [rMatrixCoeff, hp]
  rw [← e] at h₃ ⊢
  have h₄ : qBinom (qRoot r) (m + n) m ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul h₃)
  calc _ = qBracket r 1 ^ (m + n) / (qFactorial (qRoot r) m * qFactorial (qRoot r) n) *
        (qPow r (m * (m - 1) / 2) * qPow r (n * (n - 1) / 2)) := by
        field_simp; ring
    _ = _ := by rw [← hq]; field_simp; ring

omit [r.AtLeastTwo] in
/-- A sum over `m + n < r` in two ways. -/
lemma sum_range_sum_range_eq {M : Type*} [AddCommMonoid M] (f : ℕ → ℕ → M)
    (hf : ∀ m n, r ≤ m + n → f m n = 0) :
    ∑ N ∈ Finset.range r, ∑ m ∈ Finset.range (N + 1), f m (N - m) =
      ∑ m ∈ Finset.range r, ∑ n ∈ Finset.range r, f m n := by
  rw [Finset.sum_range_diag_flip]
  refine Finset.sum_congr rfl fun m _ => Finset.sum_subset ?_ fun n hn hn' => hf m n ?_
  · exact Finset.range_subset_range.2 (Nat.sub_le r m)
  · simp only [Finset.mem_range] at hn hn'; omega

omit [r.AtLeastTwo] in
lemma E_pow_eq_zero {n : ℕ} (h : r ≤ n) : (E : UnrolledQuantumGroup.Carrier r) ^ n = 0 :=
  pow_eq_zero_of_le h E_pow

omit [r.AtLeastTwo] in
lemma F_pow_eq_zero {n : ℕ} (h : r ≤ n) : (F : UnrolledQuantumGroup.Carrier r) ^ n = 0 :=
  pow_eq_zero_of_le h F_pow

lemma action_K_pow (hX : isWeightModule r X) {μ : ℂ} {x : X} (hx : x ∈ weightSpace X μ) (n : ℕ) :
    X.action (K ^ n) x = qPow r (n * μ) • x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', map_mul, Module.End.mul_apply, ih, map_smul, hX.2 μ x hx, smul_smul, ← qPow_add]
    congr 2; push_cast; ring

lemma action_Kinv_pow (hX : isWeightModule r X) {μ : ℂ} {x : X} (hx : x ∈ weightSpace X μ)
    (n : ℕ) : X.action (Kinv ^ n) x = qPow r (-(n * μ)) • x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', map_mul, Module.End.mul_apply, ih, map_smul, hX.action_Kinv hx, smul_smul,
      ← qPow_add]
    congr 2; push_cast; ring

omit [r.AtLeastTwo] in
lemma qPow_qcomm_neg_two : (((qRoot r) ^ (-2 : ℤ) : ℂˣ) : ℂ) = qPow r (-2) := by
  rw [qRoot_zpow]; norm_num

/-- The coproduct of a power of `F`. -/
lemma comul_F_pow (N : ℕ) : Coalgebra.comul (R := ℂ) ((F : UnrolledQuantumGroup.Carrier r) ^ N) =
    ∑ m ∈ Finset.range (N + 1), (qPow r (-((m : ℂ) * ((N - m : ℕ) : ℂ))) *
      qBinom (qRoot r) N m) • (((Kinv ^ m * F ^ (N - m) : UnrolledQuantumGroup.Carrier r)) ⊗ₜ[ℂ]
        (F ^ m : UnrolledQuantumGroup.Carrier r)) := by
  rw [← Bialgebra.comulAlgHom_apply, map_pow, Bialgebra.comulAlgHom_apply, comul_F,
    add_pow_of_qcomm (qRoot r) ?_]
  · refine Finset.sum_congr rfl fun m hm => ?_
    have hm' : m ≤ N := Nat.lt_succ_iff.1 (Finset.mem_range.1 hm)
    rw [qRoot_zpow, Algebra.TensorProduct.tmul_pow, Algebra.TensorProduct.tmul_pow, one_pow,
      Algebra.TensorProduct.tmul_mul_tmul, mul_one]
    congr 3
    push_cast [Nat.cast_sub hm']; ring
  · rw [qPow_qcomm_neg_two, Algebra.TensorProduct.tmul_mul_tmul,
      Algebra.TensorProduct.tmul_mul_tmul, Kinv_mul_F, one_mul, mul_one, TensorProduct.smul_tmul',
      smul_smul, ← qPow_add, neg_add_cancel, qPow_zero, one_smul]

/-- The coproduct of a power of `E`. -/
lemma comul_E_pow (N : ℕ) : Coalgebra.comul (R := ℂ) ((E : UnrolledQuantumGroup.Carrier r) ^ N) =
    ∑ m ∈ Finset.range (N + 1), (qPow r (-((m : ℂ) * ((N - m : ℕ) : ℂ))) *
      qBinom (qRoot r) N m) • ((E ^ m : UnrolledQuantumGroup.Carrier r) ⊗ₜ[ℂ]
        (K ^ m * E ^ (N - m) : UnrolledQuantumGroup.Carrier r)) := by
  rw [← Bialgebra.comulAlgHom_apply, map_pow, Bialgebra.comulAlgHom_apply, comul_E,
    add_comm ((1 : UnrolledQuantumGroup.Carrier r) ⊗ₜ[ℂ] E), add_pow_of_qcomm (qRoot r) ?_]
  · refine Finset.sum_congr rfl fun m hm => ?_
    have hm' : m ≤ N := Nat.lt_succ_iff.1 (Finset.mem_range.1 hm)
    rw [qRoot_zpow, Algebra.TensorProduct.tmul_pow, Algebra.TensorProduct.tmul_pow, one_pow,
      Algebra.TensorProduct.tmul_mul_tmul, mul_one]
    congr 3
    push_cast [Nat.cast_sub hm']; ring
  · rw [qPow_qcomm_neg_two, Algebra.TensorProduct.tmul_mul_tmul,
      Algebra.TensorProduct.tmul_mul_tmul, K_mul_E, one_mul, mul_one, TensorProduct.tmul_smul,
      smul_smul, ← qPow_add, neg_add_cancel, qPow_zero, one_smul]

variable {Z : FinDimModule ℂ (UnrolledQuantumGroup.Carrier r)}

lemma rMatrixBraiding_forward (hY : isWeightModule r Y) {μ ν ρ : ℂ} {x : X} {y : Y} {z : Z}
    (hx : x ∈ weightSpace X μ) (hy : y ∈ weightSpace Y ν) (hz : z ∈ weightSpace Z ρ) :
    TensorProduct.assoc ℂ Y Z X
        (rMatrixBraiding X (Y ⊗ Z : FinDimModule ℂ (UnrolledQuantumGroup.Carrier r))
          (x ⊗ₜ[ℂ] (y ⊗ₜ[ℂ] z))) =
      (rMatrixBraiding X Z).lTensor Y (TensorProduct.assoc ℂ Y X Z
        ((rMatrixBraiding X Y).rTensor Z ((x ⊗ₜ[ℂ] y) ⊗ₜ[ℂ] z))) := by
  rw [rMatrixBraiding_tmul hx (tmul_mem_weightSpace hy hz), map_sum, LinearMap.rTensor_tmul,
    rMatrixBraiding_tmul hx hy, TensorProduct.sum_tmul, map_sum, map_sum]
  simp only [← TensorProduct.smul_tmul', map_smul, TensorProduct.assoc_tmul,
    LinearMap.lTensor_tmul, rMatrixBraiding_tmul (E_pow_mem_weightSpace hx _) hz,
    TensorProduct.tmul_sum, TensorProduct.tmul_smul, Finset.smul_sum, smul_smul,
    ← Module.End.mul_apply, ← map_mul, ← pow_add]
  rw [Finset.sum_comm (s := Finset.range r) (t := Finset.range r),
    ← sum_range_sum_range_eq]
  · refine Finset.sum_congr rfl fun N hN => ?_
    change _ • TensorProduct.assoc ℂ Y Z X
      (pairAction Y Z (Coalgebra.comul (F ^ N)) (y ⊗ₜ z) ⊗ₜ X.action (E ^ N) x) = _
    rw [comul_F_pow]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
      FinDimModule.pairAction_tmul, TensorProduct.sum_tmul, ← TensorProduct.smul_tmul',
      TensorProduct.assoc_tmul, Finset.smul_sum, smul_smul]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hm' : m ≤ N := Nat.lt_succ_iff.1 (Finset.mem_range.1 hm)
    obtain ⟨n, rfl⟩ : ∃ n, N = m + n := ⟨N - m, by omega⟩
    rw [show m + n - m = n by omega, map_mul Y.action, Module.End.mul_apply,
      action_Kinv_pow hY (F_pow_mem_weightSpace hy n), ← TensorProduct.smul_tmul', smul_smul]
    congr 1
    have hc := rMatrixCoeff_mul (r := r) (Finset.mem_range.1 hN)
    have he : qPow r ((μ + 2 * n) * (ν - 2 * n) / 2) *
        qPow r ((μ + 2 * n + 2 * m) * (ρ - 2 * m) / 2) =
        qPow r ((μ + 2 * (m + n : ℕ)) * (ν + ρ - 2 * (m + n : ℕ)) / 2) *
          qPow r (-(m * (ν - 2 * n))) := by
      rw [← qPow_add, ← qPow_add]; congr 1; push_cast; ring
    linear_combination -rMatrixCoeff r m * rMatrixCoeff r n * he -
      qPow r ((μ + 2 * (m + n : ℕ)) * (ν + ρ - 2 * (m + n : ℕ)) / 2) *
        qPow r (-(m * (ν - 2 * n))) * hc
  · intro m n hmn
    rw [E_pow_eq_zero (r := r) (show r ≤ m + n by omega), map_zero, LinearMap.zero_apply,
      TensorProduct.tmul_zero, TensorProduct.tmul_zero, smul_zero]

lemma rMatrixBraiding_reverse (hY : isWeightModule r Y) {μ ν ρ : ℂ} {x : X} {y : Y} {z : Z}
    (hx : x ∈ weightSpace X μ) (hy : y ∈ weightSpace Y ν) (hz : z ∈ weightSpace Z ρ) :
    (TensorProduct.assoc ℂ Z X Y).symm
        (rMatrixBraiding (X ⊗ Y : FinDimModule ℂ (UnrolledQuantumGroup.Carrier r)) Z
          ((x ⊗ₜ[ℂ] y) ⊗ₜ[ℂ] z)) =
      (rMatrixBraiding X Z).rTensor Y ((TensorProduct.assoc ℂ X Z Y).symm
        ((rMatrixBraiding Y Z).lTensor X (x ⊗ₜ[ℂ] (y ⊗ₜ[ℂ] z)))) := by
  rw [rMatrixBraiding_tmul (tmul_mem_weightSpace hx hy) hz, map_sum, LinearMap.lTensor_tmul,
    rMatrixBraiding_tmul hy hz, TensorProduct.tmul_sum, map_sum, map_sum]
  simp only [TensorProduct.tmul_smul, map_smul, TensorProduct.assoc_symm_tmul,
    LinearMap.rTensor_tmul, rMatrixBraiding_tmul hx (F_pow_mem_weightSpace hz _),
    TensorProduct.sum_tmul, ← TensorProduct.smul_tmul', Finset.smul_sum, smul_smul,
    ← Module.End.mul_apply, ← map_mul, ← pow_add]
  rw [Finset.sum_comm (s := Finset.range r) (t := Finset.range r),
    ← sum_range_sum_range_eq]
  · refine Finset.sum_congr rfl fun N hN => ?_
    change _ • (TensorProduct.assoc ℂ Z X Y).symm
      (Z.action (F ^ N) z ⊗ₜ pairAction X Y (Coalgebra.comul (E ^ N)) (x ⊗ₜ y)) = _
    rw [comul_E_pow]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
      FinDimModule.pairAction_tmul, TensorProduct.tmul_sum, TensorProduct.tmul_smul,
      TensorProduct.assoc_symm_tmul, Finset.smul_sum, smul_smul]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hm' : m ≤ N := Nat.lt_succ_iff.1 (Finset.mem_range.1 hm)
    obtain ⟨n, rfl⟩ : ∃ n, N = m + n := ⟨N - m, by omega⟩
    rw [show m + n - m = n by omega, map_mul Y.action, Module.End.mul_apply,
      action_K_pow hY (E_pow_mem_weightSpace hy n), TensorProduct.tmul_smul, smul_smul]
    congr 1
    have hc := rMatrixCoeff_mul (r := r) (Finset.mem_range.1 hN)
    have he : qPow r ((ν + 2 * n) * (ρ - 2 * n) / 2) *
        qPow r ((μ + 2 * m) * (ρ - 2 * n - 2 * m) / 2) =
        qPow r ((μ + ν + 2 * (m + n : ℕ)) * (ρ - 2 * (m + n : ℕ)) / 2) *
          qPow r (m * (ν + 2 * n)) := by
      rw [← qPow_add, ← qPow_add]; congr 1; push_cast; ring
    linear_combination -rMatrixCoeff r m * rMatrixCoeff r n * he -
      qPow r ((μ + ν + 2 * (m + n : ℕ)) * (ρ - 2 * (m + n : ℕ)) / 2) *
        qPow r (m * (ν + 2 * n)) * hc
  · intro m n hmn
    rw [F_pow_eq_zero (r := r) (show r ≤ m + n by omega), map_zero, LinearMap.zero_apply,
      TensorProduct.zero_tmul, TensorProduct.zero_tmul, smul_zero]

end Canon.UnrolledQuantumGroup
