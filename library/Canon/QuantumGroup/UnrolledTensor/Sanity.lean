/-
Tests for the duals in the tensor category of weight modules of the unrolled quantum group of
`sl(2)`.
-/
import Canon.QuantumGroup.UnrolledTensor
import Canon.QuantumGroup.UnrolledSimple
import Canon.Lemmas.Hopf.FDRepDual
import Canon.Lemmas.Hopf.RepCoevaluation
import Canon.Lemmas.CGP.QPow
import Canon.Lemmas.QuantumGroup.UnrolledDuality

/-!
# Tests for the duals of weight modules of `U_q^H sl(2)`

* Duals (`QuantumGroup.UnrolledSl2.WeightModuleB.instRightRigidCategory`): on the dual the
  generators act as the transposes of `-H`, `K⁻¹`, `-E K⁻¹` and `-K F`; the evaluation is
  `φ ⊗ v ↦ φ v` and the coevaluation is `1 ↦ ∑ bᵢ ⊗ bᵢ*` for every basis; values on the modules
  `V_α` and on the one-dimensional modules.
* Degrees: the dual of a module of degree `g` has degree `-g`.
* The dual of `V_(-α)` is isomorphic to `V_α`, for every complex `α`.
* The contraction `v ⊗ φ ↦ φ v` on the other side is not a morphism `V ⊗ V* → ℂ`.

The tests of the tensor product itself are in `Canon/QuantumGroup/UnrolledWeight/Sanity.lean`.
-/

namespace QuantumGroup

namespace UnrolledSl2

namespace WeightModuleB

open CategoryTheory MonoidalCategory
open scoped TensorProduct

variable {r : ℕ} [NeZero r]

/-- On the dual of `V` an element `x` acts by the transpose of the action of its antipode. -/
theorem rightDual_rho_apply_apply (V : WeightModuleB r) (x : UnrolledSl2 ℂ (rootQ r))
    (φ : Module.Dual ℂ V.obj.V) (v : V.obj.V) :
    (show Module.Dual ℂ V.obj.V from (Vᘁ : WeightModuleB r).obj.ρ x φ) v =
      φ (V.obj.ρ (HopfAlgebra.antipode ℂ x) v) :=
  rfl

/-- The evaluation of `V` is `φ ⊗ v ↦ φ v`. -/
theorem evaluation_hom_apply_tmul (V : WeightModuleB r) (φ : Module.Dual ℂ V.obj.V)
    (v : V.obj.V) : (ε_ V Vᘁ).hom.1 (φ ⊗ₜ[ℂ] v) = φ v :=
  rfl

/-- The coevaluation of `V` is `1 ↦ ∑ bᵢ ⊗ bᵢ*`, for every basis `bᵢ` of `V` with dual basis
`bᵢ*`. -/
theorem coevaluation_hom_apply_one (V : WeightModuleB r) {ι : Type*} [Fintype ι]
    (b : Module.Basis ι ℂ V.obj.V) :
    (η_ V Vᘁ).hom.1 (1 : ℂ) = ∑ i, b i ⊗ₜ[ℂ] b.coord i := by
  change _root_.coevaluation ℂ V.obj.V 1 = _
  apply LinearMap.tensorDualToEnd_injective
  rw [LinearMap.tensorDualToEnd_coevaluation]
  refine LinearMap.ext fun x => ?_
  simp only [map_sum, LinearMap.sum_apply, LinearMap.tensorDualToEnd_tmul,
    Module.Basis.coord_apply, LinearMap.id_apply]
  exact (b.sum_repr x).symm

/-- The dual of a module of degree `g` has degree `-g`. -/
theorem hasDegree_rightDual {g : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)} {V : WeightModuleB r}
    (hV : hasDegree r g V) : hasDegree r (-g) (Vᘁ : WeightModuleB r) := by
  intro μ hμ
  classical
  obtain ⟨ι, _, b, wt, hb⟩ :=
    Module.End.exists_basis_of_iSup_eigenspace (V.obj.ρ H) V.iSup_eigenspace
  obtain ⟨i, hi⟩ := Module.End.exists_eq_of_hasEigenvalue_of_basis
    ((Vᘁ : WeightModuleB r).obj.ρ H) b.dualBasis (fun i => -wt i)
    (fun i => dualRep_H_dualBasis V.obj.ρ b wt hb i) hμ
  have h1 := hV (wt i) (Module.End.hasEigenvalue_of_hasEigenvector
    ⟨Module.End.mem_eigenspace_iff.2 (hb i), b.ne_zero i⟩)
  rw [← hi, ← h1]
  rfl

/-- On the dual of `V` the generator `H` acts by minus the transpose of `H`. -/
theorem rightDual_rho_H (V : WeightModuleB r) (φ : Module.Dual ℂ V.obj.V) :
    (Vᘁ : WeightModuleB r).obj.ρ H φ = -(φ ∘ₗ V.obj.ρ H) := by
  change Hopf.dualRep V.obj.ρ H φ = _
  rw [Hopf.dualRep_apply, antipode_H, map_neg, LinearMap.comp_neg]

/-- On the dual of `V` the generator `K` acts by the transpose of `K⁻¹`. -/
theorem rightDual_rho_K (V : WeightModuleB r) (φ : Module.Dual ℂ V.obj.V) :
    (Vᘁ : WeightModuleB r).obj.ρ K φ = φ ∘ₗ V.obj.ρ Kinv := by
  change Hopf.dualRep V.obj.ρ K φ = _
  rw [Hopf.dualRep_apply, antipode_K]

/-- On the dual of `V` the generator `E` acts by the transpose of `-E K⁻¹`. -/
theorem rightDual_rho_E (V : WeightModuleB r) (φ : Module.Dual ℂ V.obj.V) :
    (Vᘁ : WeightModuleB r).obj.ρ E φ = -(φ ∘ₗ (V.obj.ρ E * V.obj.ρ Kinv)) :=
  dualRep_E V.obj.ρ φ

/-- On the dual of `V` the generator `F` acts by the transpose of `-K F`. -/
theorem rightDual_rho_F (V : WeightModuleB r) (φ : Module.Dual ℂ V.obj.V) :
    (Vᘁ : WeightModuleB r).obj.ρ F φ = -(φ ∘ₗ (V.obj.ρ K * V.obj.ρ F)) :=
  dualRep_F V.obj.ρ φ

/-- The dual of the one-dimensional module of weight `k r` has weight `-k r`. -/
theorem rightDual_oneDimModule_rho_H (k : ℤ) (φ : Module.Dual ℂ (Fin 1 → ℂ)) :
    ((oneDimModule r k)ᘁ : WeightModuleB r).obj.ρ H φ = (-((k : ℂ) * r)) • φ := by
  rw [rightDual_rho_H]
  refine LinearMap.pi_ext' fun j => LinearMap.ext_ring ?_
  have h := highestWeightRep_H_single (hwCoeff_intCast_mul_one (NeZero.ne r) k) j
  have hj : ((j : ℕ) : ℂ) = 0 := by
    rw [Subsingleton.elim j 0]
    simp
  rw [hj, mul_zero, sub_zero] at h
  simp only [LinearMap.comp_apply, LinearMap.single_apply, LinearMap.neg_apply,
    LinearMap.smul_apply]
  rw [h, map_smul, smul_eq_mul, smul_eq_mul, neg_mul]

/-- The evaluation of the module `V_0` at `r = 2` on the first basis vector and its dual. -/
theorem evaluation_typicalModule_two_zero :
    (ε_ (typicalModule 2 0) (typicalModule 2 0)ᘁ).hom.1
      ((LinearMap.proj 0 : Module.Dual ℂ (Fin 2 → ℂ)) ⊗ₜ[ℂ] (Pi.single 0 1 : Fin 2 → ℂ)) =
        (1 : ℂ) := by
  rw [evaluation_hom_apply_tmul, LinearMap.proj_apply, Pi.single_eq_same]

/-- The coevaluation of the module `V_α` in its basis `v_0, …, v_(r-1)`. -/
theorem coevaluation_typicalModule (α : ℂ) :
    (η_ (typicalModule r α) (typicalModule r α)ᘁ).hom.1 (1 : ℂ) =
      ∑ j : Fin r, (Pi.single j 1 : Fin r → ℂ) ⊗ₜ[ℂ]
        (LinearMap.proj j : Module.Dual ℂ (Fin r → ℂ)) := by
  rw [coevaluation_hom_apply_one (typicalModule r α) (Pi.basisFun ℂ (Fin r))]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Pi.basisFun_apply]
  rfl

/-- The contraction on the other side, `v ⊗ φ ↦ φ v`, is not a morphism from `V ⊗ V*` to the
unit object for the module `V = V_0` at `r = 2`: the duality morphisms of the dual `V*` sit on
one side only. -/
theorem not_isRepHom_contractLeft_comp_comm :
    ¬ Hopf.IsRepHom
      (typicalModule 2 0 ⊗ ((typicalModule 2 0)ᘁ : WeightModuleB 2)).obj.ρ
      (𝟙_ (WeightModuleB 2)).obj.ρ
      (contractLeft ℂ (Fin 2 → ℂ) ∘ₗ
        (TensorProduct.comm ℂ (Fin 2 → ℂ) (Module.Dual ℂ (Fin 2 → ℂ))).toLinearMap) := by
  intro h
  have hT : ∀ (V W : WeightModuleB 2) (v : V.obj.V) (w : W.obj.V),
      (V ⊗ W).obj.ρ E (v ⊗ₜ[ℂ] w) =
        v ⊗ₜ[ℂ] W.obj.ρ E w + V.obj.ρ E v ⊗ₜ[ℂ] W.obj.ρ K w := by
    intro V W v w
    have hVW : (V ⊗ W).obj.ρ E = TensorProduct.map LinearMap.id (W.obj.ρ E) +
        TensorProduct.map (V.obj.ρ E) (W.obj.ρ K) := tensorRep_E V.obj.ρ W.obj.ρ
    rw [hVW]
    rfl
  have hU : ∀ (x : UnrolledSl2 ℂ (rootQ 2)) (c : ℂ),
      (𝟙_ (WeightModuleB 2)).obj.ρ x c = Coalgebra.counit (R := ℂ) x * c := fun _ _ => rfl
  have h1 := LinearMap.congr_fun (h E)
    ((Pi.single 1 1 : Fin 2 → ℂ) ⊗ₜ[ℂ] (LinearMap.proj 0 : Module.Dual ℂ (Fin 2 → ℂ)))
  have hE : (typicalModule 2 0).obj.ρ E (Pi.single 1 1) =
      hwCoeff 2 ((0 : ℂ) + (2 : ℕ) - 1) 1 • (Pi.single 0 1 : Fin 2 → ℂ) :=
    highestWeightRep_E_single_succ (hwCoeff_cast_self 2 _) (i := 0) (by norm_num)
  have hH0 : (typicalModule 2 0).obj.ρ H (Pi.single 0 1) =
      (1 : ℂ) • (Pi.single 0 1 : Fin 2 → ℂ) := by
    have h0 := highestWeightRep_H_single (hwCoeff_cast_self 2 ((0 : ℂ) + (2 : ℕ) - 1)) 0
    have e : (0 : ℂ) + (2 : ℕ) - 1 - 2 * (((0 : Fin 2) : ℕ) : ℂ) = 1 := by
      push_cast
      norm_num
    rw [e] at h0
    exact h0
  have hH1 : (typicalModule 2 0).obj.ρ H (Pi.single 1 1) =
      (-1 : ℂ) • (Pi.single 1 1 : Fin 2 → ℂ) := by
    have h0 := highestWeightRep_H_single (hwCoeff_cast_self 2 ((0 : ℂ) + (2 : ℕ) - 1)) 1
    have e : (0 : ℂ) + (2 : ℕ) - 1 - 2 * (((1 : Fin 2) : ℕ) : ℂ) = -1 := by
      push_cast
      norm_num
    rw [e] at h0
    exact h0
  have hK0 := (typicalModule 2 0).Kinv_apply hH0
  have hK1 := (typicalModule 2 0).Kinv_apply hH1
  have hb : CGP.qBrace 2 1 ≠ 0 := CGP.QBrace.one_ne_zero (by norm_num)
  have hc : hwCoeff 2 ((0 : ℂ) + (2 : ℕ) - 1) 1 = 1 := by
    unfold hwCoeff
    have e : (0 : ℂ) + (2 : ℕ) - 1 + 1 - ((1 : ℕ) : ℂ) = 1 := by
      push_cast
      norm_num
    rw [e, Nat.cast_one]
    field_simp
  have hL : (typicalModule 2 0 ⊗ ((typicalModule 2 0)ᘁ : WeightModuleB 2)).obj.ρ E
      ((Pi.single 1 1 : Fin 2 → ℂ) ⊗ₜ[ℂ] (LinearMap.proj 0 : Module.Dual ℂ (Fin 2 → ℂ))) =
      (Pi.single 1 1 : Fin 2 → ℂ) ⊗ₜ[ℂ] (-((LinearMap.proj 0 : Module.Dual ℂ (Fin 2 → ℂ)) ∘ₗ
        ((typicalModule 2 0).obj.ρ E * (typicalModule 2 0).obj.ρ Kinv))) +
      (Pi.single 0 1 : Fin 2 → ℂ) ⊗ₜ[ℂ] ((LinearMap.proj 0 : Module.Dual ℂ (Fin 2 → ℂ)) ∘ₗ
        (typicalModule 2 0).obj.ρ Kinv) := by
    rw [hT, rightDual_rho_E, rightDual_rho_K, hE, hc, one_smul]
  simp only [LinearMap.comp_apply] at h1
  rw [hL, LinearEquiv.coe_coe, map_add, map_add, TensorProduct.comm_tmul,
    TensorProduct.comm_tmul, TensorProduct.comm_tmul, contractLeft_apply, contractLeft_apply,
    contractLeft_apply, hU, counit_E, zero_mul, LinearMap.neg_apply,
    LinearMap.comp_apply, LinearMap.comp_apply, Module.End.mul_apply, hK1, map_smul, hE, hc,
    one_smul, hK0, map_smul, map_smul, LinearMap.proj_apply, Pi.single_eq_same, smul_eq_mul,
    smul_eq_mul, mul_one, mul_one, neg_neg] at h1
  apply hb
  unfold CGP.qBrace
  linear_combination -h1

/-- The module `V_α` is isomorphic to the dual of `V_(-α)`, for every complex `α`, by an
isomorphism that sends the highest weight vector `v_0` to the last coordinate functional
`v_(r-1)^*`: this functional has weight `α + r - 1` and is killed by `E`, and the morphism
`V_α ⟶ V_(-α)^*` sending `v_0` to it sends each `v_i` to a nonzero multiple of `v_(r-1-i)^*`. -/
theorem exists_typicalModule_iso_rightDual (α : ℂ) :
    ∃ e : typicalModule r α ≅ ((typicalModule r (-α))ᘁ : WeightModuleB r),
      e.hom.hom.1 (Pi.single ⟨0, NeZero.pos r⟩ 1) =
        (LinearMap.proj ⟨r - 1, Nat.sub_one_lt (NeZero.ne r)⟩ : Module.Dual ℂ (Fin r → ℂ)) := by
  have hr : 0 < r := NeZero.pos r
  have hE : ((typicalModule r (-α))ᘁ : WeightModuleB r).obj.ρ E
      (LinearMap.proj ⟨r - 1, by omega⟩ : Module.Dual ℂ (Fin r → ℂ)) = 0 :=
    rightDual_typicalModule_E_proj_last (-α) _ (by simp; omega)
  have hH : ((typicalModule r (-α))ᘁ : WeightModuleB r).obj.ρ H
      (LinearMap.proj ⟨r - 1, by omega⟩ : Module.Dual ℂ (Fin r → ℂ)) =
      (α + r - 1) • (LinearMap.proj ⟨r - 1, by omega⟩ : Module.Dual ℂ (Fin r → ℂ)) := by
    rw [rightDual_typicalModule_H_proj]
    congr 1
    have h1 : ((r - 1 : ℕ) : ℂ) = r - 1 := by
      rw [Nat.cast_sub hr]
      simp
    simp only [h1]
    ring
  obtain ⟨f, hf⟩ := exists_hom_typicalModule α _ hE hH
  have hF : ∀ i : ℕ, ∀ hi : i < r, ∃ d : ℂ, d ≠ 0 ∧
      (((typicalModule r (-α))ᘁ : WeightModuleB r).obj.ρ F ^ i)
        (LinearMap.proj ⟨r - 1, by omega⟩ : Module.Dual ℂ (Fin r → ℂ)) =
      d • (LinearMap.proj ⟨r - 1 - i, by omega⟩ : Module.Dual ℂ (Fin r → ℂ)) := by
    intro i
    induction i with
    | zero => exact fun _ => ⟨1, one_ne_zero, by simp⟩
    | succ i ih =>
      intro hi
      obtain ⟨d, hd, hdi⟩ := ih (by omega)
      have h2 : r - 1 - (i + 1) + 1 < r := by omega
      have h3 := rightDual_typicalModule_F_proj_succ (-α) h2
      have h4 : (⟨r - 1 - (i + 1) + 1, h2⟩ : Fin r) = ⟨r - 1 - i, by omega⟩ :=
        Fin.ext (by simp only; omega)
      rw [h4] at h3
      refine ⟨d * -CGP.qPow r (-α + r - 1 - 2 * ((r - 1 - (i + 1) + 1 : ℕ) : ℂ)),
        mul_ne_zero hd (neg_ne_zero.2 (CGP.QPow.ne_zero r _)), ?_⟩
      rw [pow_succ', Module.End.mul_apply, hdi, map_smul, h3, smul_smul]
  choose d hd hdF using hF
  have hinj : Function.Injective f.hom.1 := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v hv
    funext j
    have hr1 : r - 1 - (j : ℕ) < r := by omega
    have key : (LinearMap.applyₗ (Pi.single ⟨r - 1 - (j : ℕ), hr1⟩ 1 : Fin r → ℂ)) ∘ₗ f.hom.1 =
        d j j.2 • (LinearMap.proj j : (Fin r → ℂ) →ₗ[ℂ] ℂ) := by
      refine LinearMap.pi_ext' fun i => LinearMap.ext_ring ?_
      rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.single_apply, hf, hdF i i.2,
        LinearMap.applyₗ_apply_apply, LinearMap.smul_apply, LinearMap.proj_apply,
        LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.proj_apply,
        LinearMap.single_apply]
      by_cases hij : i = j
      · subst hij
        rw [Pi.single_eq_same, Pi.single_eq_same]
      · have h5 : (⟨r - 1 - (i : ℕ), by omega⟩ : Fin r) ≠ ⟨r - 1 - (j : ℕ), hr1⟩ := by
          intro h
          apply hij
          have := congrArg Fin.val h
          simp only at this
          exact Fin.ext (by omega)
        rw [Pi.single_eq_of_ne h5, Pi.single_eq_of_ne (Ne.symm hij), smul_zero, smul_zero]
    have h6 := LinearMap.congr_fun key v
    rw [LinearMap.comp_apply, hv] at h6
    simp only [LinearMap.applyₗ_apply_apply, LinearMap.zero_apply, LinearMap.smul_apply,
      LinearMap.proj_apply, smul_eq_mul] at h6
    rcases mul_eq_zero.1 h6.symm with h7 | h7
    · exact absurd h7 (hd j j.2)
    · exact h7
  have hbij : Function.Bijective f.hom.1 :=
    ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (Subspace.dual_finrank_eq (K := ℂ) (V := Fin r → ℂ)).symm).1 hinj⟩
  refine ⟨(isWeightModule r).isoMk (Hopf.FDRep.isoOfLinearEquiv
    (LinearEquiv.ofBijective f.hom.1 hbij) f.hom.2), ?_⟩
  exact (hf ⟨0, hr⟩).trans (by simp)

end WeightModuleB

end UnrolledSl2

end QuantumGroup
