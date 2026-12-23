import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.Homology.HomologicalComplex
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Algebra.Module.Opposite
import Mathlib.AlgebraicTopology.SimplexCategory.Basic
import Mathlib.CategoryTheory.Adjunction.Basic
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.LinearAlgebra.Finsupp.Defs
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.TensorProduct.Tower


universe u v

open CategoryTheory TensorProduct

namespace Bimodule

def HasDoubleCentralizerProperty (A B M : Type*) [Ring A] [Ring B] [AddCommGroup M] [Module A M]
    [Module Bᵐᵒᵖ M] [SMulCommClass A Bᵐᵒᵖ M] : Prop :=
  haveI : SMulCommClass Bᵐᵒᵖ A M := .symm _ _ _
  Function.Bijective (Module.toModuleEnd Bᵐᵒᵖ (S := A) M) ∧
    Function.Bijective (Module.toModuleEnd A (S := Bᵐᵒᵖ) M)

variable (A₁ A₂ : Type u) [Ring A₁] [Ring A₂] (N : Type u) [AddCommGroup N] [Module A₁ N]
  [Module A₂ᵐᵒᵖ N]

def balancingRelations (P : Type u) [AddCommGroup P] [Module A₂ P] : Submodule A₁ (N ⊗[ℤ] P) :=
  Submodule.span A₁
    {x | ∃ (b : A₂) (n : N) (p : P), x = (MulOpposite.op b • n) ⊗ₜ p - n ⊗ₜ (b • p)}

abbrev balancedTensor (P : Type u) [AddCommGroup P] [Module A₂ P] : Type u :=
  N ⊗[ℤ] P ⧸ balancingRelations A₁ A₂ N P

def balancedTensorMap {P Q : Type u} [AddCommGroup P] [Module A₂ P] [AddCommGroup Q]
    [Module A₂ Q] (f : P →ₗ[A₂] Q) : balancedTensor A₁ A₂ N P →ₗ[A₁] balancedTensor A₁ A₂ N Q :=
  Submodule.mapQ _ _ (AlgebraTensorModule.lTensor A₁ N f.toAddMonoidHom.toIntLinearMap) <|
    Submodule.span_le.2 fun x ⟨b, n, p, hx⟩ => by
      rw [SetLike.mem_coe, Submodule.mem_comap]
      exact Submodule.subset_span ⟨b, n, f p, by
        simp only [hx, AlgebraTensorModule.coe_lTensor, map_sub, LinearMap.lTensor_tmul,
          AddMonoidHom.coe_toIntLinearMap, LinearMap.toAddMonoidHom_coe, map_smul]⟩

def tensorFunctor [SMulCommClass A₁ A₂ᵐᵒᵖ N] : ModuleCat.{u} A₂ ⥤ ModuleCat.{u} A₁ where
  obj P := ModuleCat.of A₁ (balancedTensor A₁ A₂ N P)
  map f := ModuleCat.ofHom (balancedTensorMap A₁ A₂ N f.hom)
  map_id P := by
    ext
    simp only [balancedTensorMap, ModuleCat.hom_id, ConcreteCategory.hom_ofHom,
      AlgebraTensorModule.curry_apply, LinearMap.restrictScalars_comp, curry_apply,
      LinearMap.coe_comp, LinearMap.coe_restrictScalars, Function.comp_apply, Submodule.mkQ_apply,
      Submodule.mapQ_apply, AlgebraTensorModule.lTensor_tmul, AddMonoidHom.coe_toIntLinearMap,
      LinearMap.toAddMonoidHom_coe, LinearMap.id_coe, id_eq, LinearMap.id_comp]
  map_comp f g := by
    ext
    simp only [balancedTensorMap, ModuleCat.hom_comp, ConcreteCategory.hom_ofHom,
      AlgebraTensorModule.curry_apply, LinearMap.restrictScalars_comp, curry_apply,
      LinearMap.coe_comp, LinearMap.coe_restrictScalars, Function.comp_apply, Submodule.mkQ_apply,
      Submodule.mapQ_apply, AlgebraTensorModule.lTensor_tmul, AddMonoidHom.coe_toIntLinearMap,
      LinearMap.toAddMonoidHom_coe]
    rfl

def IsFrobenius [SMulCommClass A₁ A₂ᵐᵒᵖ N] : Prop :=
  ∃ G : ModuleCat.{u} A₁ ⥤ ModuleCat.{u} A₂,
    Nonempty (tensorFunctor A₁ A₂ N ⊣ G) ∧ Nonempty (G ⊣ tensorFunctor A₁ A₂ N)

end Bimodule

abbrev OrderedSetPartition (m k : ℕ) : Type :=
  {θ : Fin m → Fin k // Function.Surjective θ}

def OrderedSetPartition.merge {m n : ℕ} (p : Fin n) (θ : OrderedSetPartition m (n + 1)) :
    OrderedSetPartition m n :=
  ⟨p.predAbove ∘ θ.1, (Fin.predAbove_surjective p).comp θ.2⟩

noncomputable def orderedSetPartitionComplex (R : Type u) [CommRing R] (m : ℕ) :
    ChainComplex (ModuleCat.{u} R) ℕ :=
  ChainComplex.of (fun k => ModuleCat.of R (OrderedSetPartition m k →₀ R))
    (fun n => ∑ p : Fin n, ((-1 : ℤ) ^ (p : ℕ)) •
      ModuleCat.ofHom (Finsupp.lmapDomain R R (OrderedSetPartition.merge (m := m) p)))
    fun n => by
      rcases n with _ | n
      · simp only [Nat.reduceAdd, Finset.univ_unique, Fin.default_eq_zero, Fin.isValue,
          Int.reduceNeg, Fin.val_eq_zero, pow_zero, one_smul, Finset.sum_singleton,
          Finset.univ_eq_empty, Finset.sum_empty, Limits.comp_zero]
      simp only [Preadditive.comp_sum, Preadditive.sum_comp, ← Finset.sum_product']
      let P := Fin (n + 1) × Fin (n + 2)
      let S : Finset P := {pq : P | (pq.2 : ℕ) ≤ (pq.1 : ℕ)}
      rw [Finset.univ_product_univ]; refine (Finset.sum_add_sum_compl S _).symm.trans ?_
      rw [← eq_neg_iff_add_eq_zero, ← Finset.sum_neg_distrib]
      let φ : ∀ pq : P, pq ∈ S → P := fun pq hpq =>
        (Fin.castLT pq.2 (lt_of_le_of_lt (Finset.mem_filter.mp hpq).right pq.1.is_lt), pq.1.succ)
      apply Finset.sum_bij φ
      · intro pq hpq
        simp_rw [S, φ, Finset.compl_filter, Finset.mem_filter_univ, Fin.val_succ,
          Fin.val_castLT] at hpq ⊢
        lia
      · rintro ⟨p, q⟩ hpq ⟨p', q'⟩ hpq' h
        rw [Prod.mk_inj]
        exact ⟨by simpa only [Fin.succ_inj, φ] using! congr_arg Prod.snd h,
          by simpa only [Fin.castSucc_castLT, φ] using!
            congr_arg Fin.castSucc (congr_arg Prod.fst h)⟩
      · rintro ⟨p', q'⟩ hpq'
        simp_rw [S, Finset.compl_filter, Finset.mem_filter_univ, not_le] at hpq'
        refine ⟨(q'.pred <| ?_, Fin.castSucc p'), ?_, ?_⟩
        · rintro rfl; simp only [Fin.val_zero, not_lt_zero] at hpq'
        · simpa only [S, Finset.mem_filter, Finset.mem_univ, Fin.val_castSucc, Fin.val_pred,
            true_and] using! Nat.le_sub_one_of_lt hpq'
        · simp only [φ, Fin.castLT_castSucc, Fin.succ_pred]
      · rintro ⟨p, q⟩ hpq
        dsimp
        simp only [Preadditive.zsmul_comp, Preadditive.comp_zsmul, smul_smul, ← neg_smul]
        congr 1
        · simp only [φ, Fin.val_succ, pow_add, pow_one, mul_neg, neg_neg, mul_one]
          apply mul_comm
        · rw [← ModuleCat.ofHom_comp, ← ModuleCat.ofHom_comp, ← Finsupp.lmapDomain_comp,
            ← Finsupp.lmapDomain_comp]
          congr 2; funext θ; refine Subtype.ext (funext fun x => ?_)
          have hle : Fin.castLT q (lt_of_le_of_lt (Finset.mem_filter.mp hpq).right p.is_lt) ≤ p :=
            Fin.le_iff_val_le_val.2 (Finset.mem_filter.mp hpq).right
          have h := congr_arg
            (fun f : SimplexCategory.mk (n + 2) ⟶ SimplexCategory.mk n => f.toOrderHom (θ.1 x))
            (SimplexCategory.σ_comp_σ hle)
          rwa [Fin.castSucc_castLT] at h

noncomputable def orderedSetPartitionCochainComplex (R : Type u) [CommRing R] (m : ℕ) :
    CochainComplex (ModuleCat.{u} R) ℕ :=
  CochainComplex.of
    (fun k => ModuleCat.of R (Module.Dual R ((orderedSetPartitionComplex R m).X k)))
    (fun n => ModuleCat.ofHom ((orderedSetPartitionComplex R m).d (n + 1) n).hom.dualMap)
    fun n => by
      ext1
      rw [ModuleCat.hom_comp, ModuleCat.hom_ofHom, ModuleCat.hom_ofHom,
        LinearMap.dualMap_comp_dualMap, ← ModuleCat.hom_comp, HomologicalComplex.d_comp_d]
      ext
      simp only [ModuleCat.hom_zero, LinearMap.dualMap_apply, LinearMap.zero_apply, map_zero]
