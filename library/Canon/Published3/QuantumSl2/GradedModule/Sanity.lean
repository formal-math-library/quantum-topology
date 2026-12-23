/-
Tests of the weight modules of quantum `sl₂` given as graded modules.
-/
import Canon.Published3.QuantumSl2.GradedModule
import Canon.Lemmas.QuantumGroup.QNumber
import Canon.Lemmas.QuantumGroup.QuantumSlTwo.Presentation
import Canon.QuantumSl2.WeightModule
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Weight modules of quantum `sl₂` without a basis, tested

For `q ≠ ±1` such operators are an action of `U_q(sl₂)` in which `K` acts as `q^m` on the vectors of
weight `m`, and if `q` is not a root of unity, then every action for which `K` is diagonalisable
with eigenvalues `q^m` arises so.  The finite-dimensional ones are the weight modules of the library
that are given by matrices in a weight basis.
-/

namespace Published3.QuantumSl2.IsWeightModuleSanity

open DirectSum Module

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V] {q : kˣ}

section Internal

variable {𝒱 : ℤ → Submodule k V} (h : IsInternal 𝒱)

include h

/-- There is an operator that is the scalar `c m` on each summand `𝒱 m`. -/
theorem exists_diagonal (c : ℤ → k) : ∃ D : End k V, ∀ m, ∀ v ∈ 𝒱 m, D v = c m • v := by
  refine ⟨toModule k ℤ V (fun m => c m • (𝒱 m).subtype) ∘ₗ
    (LinearEquiv.ofBijective (coeLinearMap 𝒱) h).symm.toLinearMap, fun m v hv => ?_⟩
  have he : (LinearEquiv.ofBijective (coeLinearMap 𝒱) h).symm v =
      lof k ℤ (fun m => 𝒱 m) m ⟨v, hv⟩ := by
    rw [LinearEquiv.symm_apply_eq]
    exact (coeLinearMap_lof 𝒱 m ⟨v, hv⟩).symm
  rw [LinearMap.comp_apply, LinearEquiv.coe_coe, he, toModule_lof]
  rfl

/-- Operators that agree on the summands are equal. -/
theorem operator_ext {S T : End k V} (hST : ∀ m, ∀ v ∈ 𝒱 m, S v = T v) : S = T := by
  refine LinearMap.ext fun v => ?_
  have hv : v ∈ ⨆ m, 𝒱 m := h.submodule_iSup_eq_top ▸ Submodule.mem_top
  induction hv using Submodule.iSup_induction' with
  | mem m v hv => exact hST m v hv
  | zero => rw [map_zero, map_zero]
  | add v w _ _ hv hw => rw [map_add, map_add, hv, hw]

end Internal

/-- For `q ≠ ±1` a weight module is a module over `U_q(sl₂)` in exactly one way such that `E` and
`F` act by the given operators and `K` as `q^m` on the vectors of weight `m`. -/
theorem existsUnique_action {𝒱 : ℤ → Submodule k V} {E F : End k V} (h1 : q ≠ 1) (h2 : q ≠ -1)
    (h : IsWeightModule q 𝒱 E F) :
    ∃! ρ : QuantumGroup.QuantumSlTwo q →ₐ[k] End k V,
      ρ (QuantumGroup.QuantumSlTwo.E q) = E ∧ ρ (QuantumGroup.QuantumSlTwo.F q) = F ∧
        ∀ m, ∀ v ∈ 𝒱 m, ρ (QuantumGroup.QuantumSlTwo.K q) v = ((q ^ m : kˣ) : k) • v := by
  obtain ⟨K, hK⟩ := exists_diagonal h.isInternal fun m => ((q ^ m : kˣ) : k)
  obtain ⟨L, hL⟩ := exists_diagonal h.isInternal fun m => ((q ^ (-m) : kˣ) : k)
  have hq := QuantumGroup.QuantumSlTwo.sub_inv_ne_zero h1 h2
  have hKL : K * L = 1 := operator_ext h.isInternal fun m v hv => by
    rw [End.mul_apply, hL m v hv, map_smul, hK m v hv, smul_smul, ← Units.val_mul, ← zpow_add,
      neg_add_cancel, zpow_zero, Units.val_one, one_smul, End.one_apply]
  have hLK : L * K = 1 := operator_ext h.isInternal fun m v hv => by
    rw [End.mul_apply, hK m v hv, map_smul, hL m v hv, smul_smul, ← Units.val_mul, ← zpow_add,
      add_neg_cancel, zpow_zero, Units.val_one, one_smul, End.one_apply]
  have hE : K * E * L = (q : k) ^ 2 • E := operator_ext h.isInternal fun m v hv => by
    rw [End.mul_apply, End.mul_apply, hL m v hv, map_smul, map_smul, hK _ _ (h.E_mem m hv),
      smul_smul, ← Units.val_mul, ← zpow_add, neg_add_cancel_left, LinearMap.smul_apply]
    rfl
  have hF : K * F * L = (q : k) ^ (-2 : ℤ) • F := operator_ext h.isInternal fun m v hv => by
    rw [End.mul_apply, End.mul_apply, hL m v hv, map_smul, map_smul, hK _ _ (h.F_mem m hv),
      smul_smul, ← Units.val_mul, ← zpow_add, sub_eq_add_neg, neg_add_cancel_left,
      LinearMap.smul_apply, Units.val_zpow_eq_zpow_val]
  have hEF : E * F - F * E = ((q : k) - (q : k)⁻¹)⁻¹ • (K - L) :=
    operator_ext h.isInternal fun m v hv => by
      rw [LinearMap.sub_apply, End.mul_apply, End.mul_apply, h.comm m hv, LinearMap.smul_apply,
        LinearMap.sub_apply, hK m v hv, hL m v hv, ← sub_smul, smul_smul,
        QuantumGroup.qInt_eq_div q hq, div_eq_inv_mul, Units.val_zpow_eq_zpow_val,
        Units.val_zpow_eq_zpow_val]
  refine ⟨QuantumGroup.QuantumSlTwo.lift q E F K L hKL hLK hE hF hEF,
    ⟨QuantumGroup.QuantumSlTwo.lift_E .., QuantumGroup.QuantumSlTwo.lift_F .., fun m v hv => ?_⟩,
    fun ρ ⟨h3, h4, h5⟩ => QuantumGroup.QuantumSlTwo.algHom_ext ?_ ?_ ?_⟩
  · rw [QuantumGroup.QuantumSlTwo.lift_K, hK m v hv]
  · rw [h3, QuantumGroup.QuantumSlTwo.lift_E]
  · rw [h4, QuantumGroup.QuantumSlTwo.lift_F]
  · rw [QuantumGroup.QuantumSlTwo.lift_K]
    exact operator_ext h.isInternal fun m v hv => by rw [h5 m v hv, hK m v hv]

/-- If `q` is not a root of unity, then a module over `U_q(sl₂)` that is spanned by eigenvectors of
`K` for integral powers of `q` is a weight module, with the eigenspaces as weight spaces. -/
theorem of_action (hq : ∀ n : ℤ, q ^ n = 1 → n = 0)
    (ρ : QuantumGroup.QuantumSlTwo q →ₐ[k] End k V)
    (h : ⨆ m : ℤ, (ρ (QuantumGroup.QuantumSlTwo.K q)).eigenspace ((q ^ m : kˣ) : k) = ⊤) :
    IsWeightModule q (fun m => (ρ (QuantumGroup.QuantumSlTwo.K q)).eigenspace ((q ^ m : kˣ) : k))
      (ρ (QuantumGroup.QuantumSlTwo.E q)) (ρ (QuantumGroup.QuantumSlTwo.F q)) := by
  have h1 : q ≠ 1 := fun h => one_ne_zero (hq 1 (by rw [h, one_zpow]))
  have h2 : q ≠ -1 := fun h => two_ne_zero (hq 2 (by rw [h]; norm_num))
  have hinj : Function.Injective fun m : ℤ => ((q ^ m : kˣ) : k) := fun m n hmn => by
    have h3 : q ^ (m - n) = 1 := by
      rw [zpow_sub, mul_inv_eq_one]
      exact Units.ext hmn
    exact sub_eq_zero.mp (hq _ h3)
  have hKE := congrArg ρ (QuantumGroup.QuantumSlTwo.K_mul_E q)
  have hKF := congrArg ρ (QuantumGroup.QuantumSlTwo.K_mul_F q)
  have hEF := congrArg ρ (QuantumGroup.QuantumSlTwo.sub_inv_smul_commutator h1 h2)
  have hLK := congrArg ρ (QuantumGroup.QuantumSlTwo.Kinv_mul_K q)
  simp only [map_mul, map_smul, map_sub, map_one] at hKE hKF hEF hLK
  refine ⟨?_, fun m v hv => ?_, fun m v hv => ?_, fun m v hv => ?_⟩
  · rw [isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
    exact ⟨(End.eigenspaces_iSupIndep _).comp hinj, h⟩
  all_goals rw [End.mem_eigenspace_iff] at hv
  · have h3 := LinearMap.congr_fun hKE v
    rw [End.mem_eigenspace_iff]
    rw [End.mul_apply, LinearMap.smul_apply, End.mul_apply, hv, map_smul, smul_smul] at h3
    rw [h3, add_comm, zpow_add, Units.val_mul]
    rfl
  · have h3 := LinearMap.congr_fun hKF v
    rw [End.mem_eigenspace_iff]
    rw [End.mul_apply, LinearMap.smul_apply, End.mul_apply, hv, map_smul, smul_smul] at h3
    rw [h3, sub_eq_add_neg, add_comm, zpow_add, Units.val_mul, Units.val_zpow_eq_zpow_val q (-2)]
  · have h3 := LinearMap.congr_fun hEF v
    have h4 := LinearMap.congr_fun hLK v
    have hc := QuantumGroup.QuantumSlTwo.sub_inv_ne_zero h1 h2
    rw [End.mul_apply, hv, map_smul, End.one_apply] at h4
    have h5 : ρ (QuantumGroup.QuantumSlTwo.Kinv q) v = ((q ^ (-m) : kˣ) : k) • v := by
      rw [← one_smul k (ρ _ v), ← Units.val_one, ← zpow_zero q, ← neg_add_cancel m, zpow_add,
        Units.val_mul, mul_smul, h4]
    rw [LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.sub_apply, End.mul_apply,
      End.mul_apply, hv, h5, ← sub_smul] at h3
    refine smul_right_injective V hc ?_
    simp only
    rw [h3, smul_smul]
    exact congrArg (· • v) ((QuantumGroup.sub_inv_mul_qInt q m).symm.trans
      (by rw [Units.val_inv_eq_inv_val]))

/-- A weight module given by matrices in a weight basis is a weight module.  Its vectors of weight
`m` are those with no coordinate of another weight. -/
theorem ofWeightModuleB (X : _root_.QuantumSl2.WeightModuleB q) :
    IsWeightModule q (fun m => Submodule.pi {i | X.wt i ≠ m} fun _ => ⊥) (Matrix.toLin' X.E)
      (Matrix.toLin' X.F) := by
  have hmem (m : ℤ) (v : X.ι → k) : (v ∈ Submodule.pi {i | X.wt i ≠ m} fun _ => (⊥ : Submodule k k))
      ↔ ∀ i, X.wt i ≠ m → v i = 0 := by
    simp [Submodule.mem_pi]
  refine ⟨?_, fun m v hv => ?_, fun m v hv => ?_, fun m v hv => ?_⟩
  · rw [isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
    constructor
    · refine fun m => Submodule.disjoint_def.mpr fun v hv hv' => funext fun i => ?_
      by_cases hi : X.wt i = m
      · exact (iSup₂_le fun n hn w hw => (hmem n w).mp hw i fun h => hn (h.symm.trans hi) :
          _ ≤ LinearMap.ker (LinearMap.proj i : (X.ι → k) →ₗ[k] k)) hv'
      · exact (hmem m v).mp hv i hi
    · refine eq_top_iff.mpr fun v _ => ?_
      rw [← Finset.univ_sum_single v]
      refine Submodule.sum_mem _ fun i _ => Submodule.mem_iSup_of_mem (X.wt i) ((hmem _ _).mpr ?_)
      exact fun j hj => Pi.single_eq_of_ne (fun h => hj (by rw [h])) _
  · rw [hmem] at hv ⊢
    intro i hi
    rw [Matrix.toLin'_apply, Matrix.mulVec, dotProduct]
    refine Finset.sum_eq_zero fun j _ => ?_
    by_cases hE : X.E i j = 0
    · rw [hE, zero_mul]
    · rw [hv j fun hj => hi (by rw [X.E_wt i j hE, hj]), mul_zero]
  · rw [hmem] at hv ⊢
    intro i hi
    rw [Matrix.toLin'_apply, Matrix.mulVec, dotProduct]
    refine Finset.sum_eq_zero fun j _ => ?_
    by_cases hF : X.F i j = 0
    · rw [hF, zero_mul]
    · rw [hv j fun hj => hi (by rw [X.F_wt i j hF, hj]), mul_zero]
  · rw [hmem] at hv
    rw [Matrix.toLin'_apply, Matrix.toLin'_apply, Matrix.toLin'_apply, Matrix.toLin'_apply,
      Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← Matrix.sub_mulVec, X.comm]
    funext i
    rw [Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul]
    by_cases hi : X.wt i = m
    · rw [hi]
    · rw [hv i hi, mul_zero, mul_zero]

/-- Every weight module of finite dimension is given by matrices in a weight basis. -/
theorem exists_weightModuleB [FiniteDimensional k V] {𝒱 : ℤ → Submodule k V} {E F : End k V}
    (h : IsWeightModule q 𝒱 E F) :
    ∃ (X : _root_.QuantumSl2.WeightModuleB q) (e : V ≃ₗ[k] (X.ι → k)),
      (∀ m v, v ∈ 𝒱 m ↔ ∀ i, X.wt i ≠ m → e v i = 0) ∧
        (∀ v, e (E v) = Matrix.toLin' X.E (e v)) ∧ ∀ v, e (F v) = Matrix.toLin' X.F (e v) := by
  classical
  let b := h.isInternal.collectedBasis fun m => finBasis k (𝒱 m)
  have := FiniteDimensional.fintypeBasisIndex b
  have hb : ∀ i, b i ∈ 𝒱 i.1 := h.isInternal.collectedBasis_mem _
  have hr : ∀ {m v i}, v ∈ 𝒱 m → b.repr v i ≠ 0 → i.1 = m := fun {m v i} hv hi => by
    by_contra hm
    exact hi (h.isInternal.collectedBasis_repr_of_mem_ne _ (Ne.symm hm) hv)
  let X : _root_.QuantumSl2.WeightModuleB q :=
    { ι := Σ m, Fin (finrank k (𝒱 m))
      wt := Sigma.fst
      E := LinearMap.toMatrix b b E
      F := LinearMap.toMatrix b b F
      E_wt := fun i j hij => hr (h.E_mem _ (hb j)) (by rwa [LinearMap.toMatrix_apply] at hij)
      F_wt := fun i j hij => hr (h.F_mem _ (hb j)) (by rwa [LinearMap.toMatrix_apply] at hij)
      comm := by
        rw [← LinearMap.toMatrix_mul, ← LinearMap.toMatrix_mul, ← map_sub]
        ext i j
        rw [LinearMap.toMatrix_apply, LinearMap.sub_apply, End.mul_apply, End.mul_apply,
          h.comm _ (hb j), map_smul, Finsupp.smul_apply, Basis.repr_self, Finsupp.single_apply,
          Matrix.diagonal_apply, smul_eq_mul]
        by_cases hij : i = j
        · rw [if_pos hij.symm, if_pos hij, mul_one, hij]
        · rw [if_neg (Ne.symm hij), if_neg hij, mul_zero] }
  refine ⟨X, b.equivFun, fun m v => ?_, fun v => ?_, fun v => ?_⟩
  · refine ⟨fun hv i hi => not_not.mp fun h0 => hi (hr hv h0), fun hv => ?_⟩
    rw [← b.sum_equivFun v]
    refine Submodule.sum_mem _ fun i _ => ?_
    by_cases hi : i.1 = m
    · exact Submodule.smul_mem _ _ (hi ▸ hb i)
    · rw [hv i hi, zero_smul]
      exact Submodule.zero_mem _
  · exact (LinearMap.toMatrix_mulVec_repr b b E v).symm
  · exact (LinearMap.toMatrix_mulVec_repr b b F v).symm

/-- If `q` is not a root of unity, then the zero operators make a weight module of the weight `0`
only. -/
theorem eq_bot_of_zero {𝒱 : ℤ → Submodule k V} (hq : ∀ n : ℤ, q ^ n = 1 → n = 0)
    (h : IsWeightModule q 𝒱 0 0) {m : ℤ} (hm : m ≠ 0) : 𝒱 m = ⊥ := by
  refine (Submodule.eq_bot_iff _).mpr fun v hv => ?_
  have h1 : q ≠ 1 := fun h => one_ne_zero (hq 1 (by rw [h, one_zpow]))
  have h2 : q ≠ -1 := fun h => two_ne_zero (hq 2 (by rw [h]; norm_num))
  refine (smul_eq_zero.mp ((h.comm m hv).symm.trans (sub_self _))).resolve_left fun h0 => hm ?_
  rw [QuantumGroup.qInt_eq_zero_iff q (QuantumGroup.QuantumSlTwo.sub_inv_ne_zero h1 h2)] at h0
  exact (mul_eq_zero.mp (hq _ h0)).resolve_left two_ne_zero

end Published3.QuantumSl2.IsWeightModuleSanity
