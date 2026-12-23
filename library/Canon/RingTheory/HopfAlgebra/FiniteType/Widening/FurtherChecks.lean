import Canon.RingTheory.HopfAlgebra.FiniteType
import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.SymmetricAlgebra.Basis
import Mathlib.LinearAlgebra.TensorPower.Symmetric
import Mathlib.RingTheory.Bialgebra.SymmetricAlgebra
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Tactic.LinearCombination

open TensorProduct

namespace HopfAlgebraFiniteTypeFurtherChecks

theorem nonempty_symmetricAlgebra_self_algEquiv_polynomial (K : Type*) [Field K] :
    Nonempty (SymmetricAlgebra K K ≃ₐ[K] Polynomial K) :=
  ⟨(SymmetricAlgebra.equivMvPolynomial (Module.Basis.singleton Unit K)).trans
    (MvPolynomial.uniqueAlgEquiv K Unit)⟩

theorem symmetricAlgebra_comul_ι (K V : Type*) [Field K] [AddCommGroup V] [Module K V] :
    ∀ x : V, Coalgebra.comul (R := K) (SymmetricAlgebra.ι K V x) =
      SymmetricAlgebra.ι K V x ⊗ₜ 1 + 1 ⊗ₜ SymmetricAlgebra.ι K V x :=
  fun x ↦ SymmetricAlgebra.comul_ι K V x

theorem finrank_symmetricPower_two_complex_two :
    Module.finrank ℂ (SymmetricPower ℂ (Fin 2) (Fin 2 → ℂ)) = 3 := by
  classical
  set b : Fin 2 → Fin 2 → ℂ := fun i j ↦ if i = j then 1 else 0 with hb
  set v : Fin 3 → SymmetricPower ℂ (Fin 2) (Fin 2 → ℂ) :=
    ![SymmetricPower.tprod ℂ ![b 0, b 0], SymmetricPower.tprod ℂ ![b 0, b 1],
      SymmetricPower.tprod ℂ ![b 1, b 1]] with hv
  have key : ∀ (ℓ : (Fin 2 → ℂ) →ₗ[ℂ] ℂ) (x y : ⨂[ℂ] _ : Fin 2, (Fin 2 → ℂ)),
      SymmetricPower.mk ℂ (Fin 2) (Fin 2 → ℂ) x = SymmetricPower.mk ℂ (Fin 2) (Fin 2 → ℂ) y →
      PiTensorProduct.lift ((MultilinearMap.mkPiAlgebra ℂ (Fin 2) ℂ).compLinearMap
          (fun _ ↦ ℓ)) x =
        PiTensorProduct.lift ((MultilinearMap.mkPiAlgebra ℂ (Fin 2) ℂ).compLinearMap
          (fun _ ↦ ℓ)) y := by
    intro ℓ x y h
    have h' : addConGen (SymmetricPower.Rel ℂ (Fin 2) (Fin 2 → ℂ)) x y := AddCon.eq _ |>.mp h
    refine (AddCon.addConGen_le (c := AddCon.ker (PiTensorProduct.lift
      ((MultilinearMap.mkPiAlgebra ℂ (Fin 2) ℂ).compLinearMap (fun _ ↦ ℓ))).toAddMonoidHom)).2
        ?_ h'
    rintro _ _ ⟨e, f⟩
    rw [AddCon.ker_rel]
    simp only [LinearMap.toAddMonoidHom_coe, PiTensorProduct.lift.tprod,
      MultilinearMap.compLinearMap_apply, MultilinearMap.mkPiAlgebra_apply]
    exact (Equiv.prod_comp e fun i ↦ ℓ (f i)).symm
  have hli : LinearIndependent ℂ v := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hmk : SymmetricPower.mk ℂ (Fin 2) (Fin 2 → ℂ)
        (∑ i, g i • PiTensorProduct.tprod ℂ (![![b 0, b 0], ![b 0, b 1], ![b 1, b 1]] i)) =
        SymmetricPower.mk ℂ (Fin 2) (Fin 2 → ℂ) 0 := by
      rw [map_sum, map_zero, ← hg]
      simp only [map_smul, Fin.sum_univ_three, hv]
      rfl
    have e0 := key (LinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 ↦ ℂ) 0) _ _ hmk
    have e1 := key (LinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 ↦ ℂ) 1) _ _ hmk
    have e2 := key (LinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 ↦ ℂ) 0 +
      LinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 ↦ ℂ) 1) _ _ hmk
    simp only [Fin.isValue, Nat.succ_eq_add_one, Nat.reduceAdd, hb, Fin.sum_univ_three,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, map_add, map_smul,
      PiTensorProduct.lift.tprod, MultilinearMap.compLinearMap_apply, LinearMap.coe_proj,
      Function.eval, Matrix.cons_val', ↓reduceIte, Matrix.cons_val_fin_one,
      MultilinearMap.mkPiAlgebra_apply, Fin.prod_univ_two, mul_one, smul_eq_mul, one_ne_zero,
      mul_zero, add_zero, map_zero, zero_ne_one, zero_add, LinearMap.add_apply] at e0 e1 e2
    intro i
    fin_cases i
    · exact e0
    · change g 1 = 0
      linear_combination e2 - e0 - e1
    · exact e1
  have hsp : ⊤ ≤ Submodule.span ℂ (Set.range v) := by
    rw [← SymmetricPower.span_tprod_eq_top, Submodule.span_le]
    rintro _ ⟨f, rfl⟩
    have hf : f = fun i ↦ ∑ j, f i j • b j := by
      funext i
      exact pi_eq_sum_univ (f i)
    rw [hf, MultilinearMap.map_sum]
    refine Submodule.sum_mem _ fun r _ ↦ ?_
    rw [MultilinearMap.map_smul_univ]
    refine Submodule.smul_mem _ _ ?_
    have hr : (fun i ↦ b (r i)) = ![b (r 0), b (r 1)] := by
      funext i; fin_cases i <;> rfl
    rw [hr]
    generalize r 0 = p
    generalize r 1 = q
    fin_cases p <;> fin_cases q
    · exact Submodule.subset_span ⟨0, rfl⟩
    · exact Submodule.subset_span ⟨1, rfl⟩
    · refine Submodule.subset_span ⟨1, ?_⟩
      rw [← SymmetricPower.tprod_equiv (Equiv.swap 0 1)]
      change SymmetricPower.tprod ℂ ![b 0, b 1] = _
      congr 1
      funext i
      fin_cases i <;>
        simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.isValue, Fin.zero_eta, Fin.mk_one,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
          Equiv.swap_apply_left, Equiv.swap_apply_right]
    · exact Submodule.subset_span ⟨2, rfl⟩
  rw [Module.finrank_eq_card_basis (Module.Basis.mk hli hsp), Fintype.card_fin]

end HopfAlgebraFiniteTypeFurtherChecks
