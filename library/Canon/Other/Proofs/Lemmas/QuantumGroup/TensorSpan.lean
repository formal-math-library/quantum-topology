import Canon.Other.Proofs.HopfAlgebra.ModuleCategory.Monoidal
import Canon.Other.Proofs.HopfAlgebra.Ribbon
import Mathlib.RingTheory.HopfAlgebra.Basic

/-!
# Generators of tensor products of modules over a Hopf algebra

A submodule of `X ⊗ Y` that contains `x ⊗ Y` contains `(H x) ⊗ Y`, and, when the antipode is
bijective, one that contains `X ⊗ y` contains `X ⊗ (H y)`.
-/

open CategoryTheory MonoidalCategory HopfAlgebra
open scoped TensorProduct Coalgebra

namespace Canon.FinDimModule

noncomputable section

universe u v

variable {k : Type u} [Field k] {H : Type v} [Ring H] [HopfAlgebra k H]

omit [Field k] in
lemma _root_.Canon.IsPivotalElement.antipode_bijective {k : Type u} [CommRing k] [HopfAlgebra k H]
    {g : H} (hg : IsPivotalElement k g) : Function.Bijective (antipode k : H → H) := by
  obtain ⟨u, hu⟩ := hg.isGroupLikeElem.isUnit
  refine ⟨fun a b h => u.mul_right_inj.1 (by rw [hu, hg.mul_eq, hg.mul_eq, h]), fun h => ?_⟩
  refine ⟨antipode k ((↑u⁻¹ : H) * h * g), ?_⟩
  have e := hg.mul_eq ((↑u⁻¹ : H) * h * g)
  rw [← hu, ← mul_assoc, ← mul_assoc, Units.mul_inv, one_mul] at e
  refine Eq.trans ?_ (u.mul_left_inj.1 e).symm
  rw [hu]

variable (X Y : FinDimModule k H) (S : Submodule H (X ⊗ Y : FinDimModule k H))

lemma mem_of_left {x : X} (hx : ∀ y : Y, (x ⊗ₜ[k] y : X ⊗[k] Y) ∈ S) (h : H) (y : Y) :
    (X.action h x ⊗ₜ[k] y : X ⊗[k] Y) ∈ S := by
  let r := ℛ k h
  let a₁ := fun i => ℛ k (r.left i)
  let a₂ := fun i => ℛ k (r.right i)
  let φ : H ⊗[k] (H ⊗[k] H) →ₗ[k] X ⊗[k] Y :=
    TensorProduct.map (X.action.toLinearMap.flip x)
      ((TensorProduct.lift (LinearMap.mk₂ k (fun b c => Y.action (b * antipode k c) y)
        (by simp [add_mul]) (by simp) (by simp [mul_add]) (by simp))))
  have key := congrArg φ (Coalgebra.sum_tmul_tmul_eq r a₁ a₂)
  simp only [φ, map_sum, TensorProduct.map_tmul, LinearMap.flip_apply, AlgHom.toLinearMap_apply,
    TensorProduct.lift.tmul, LinearMap.mk₂_apply] at key
  have hS : ∀ i ∈ r.index, tensorAction X Y (r.left i)
      (x ⊗ₜ Y.action (antipode k (r.right i)) y) ∈ S :=
    fun i _ => S.smul_mem _ (hx _)
  have e : ∑ i ∈ r.index, tensorAction X Y (r.left i) (x ⊗ₜ Y.action (antipode k (r.right i)) y) =
      X.action h x ⊗ₜ y := by
    simp only [fun a b => tensorAction_tmul X Y a x b]
    refine Eq.trans ?_ (key.trans ?_)
    · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [map_mul, Module.End.mul_apply]
    · have e2 : ∀ i, ∑ j ∈ (a₂ i).index,
          Y.action ((a₂ i).left j * antipode k ((a₂ i).right j)) y =
            Coalgebra.counit (R := k) (r.right i) • y := fun i => by
        rw [← LinearMap.sum_apply, ← map_sum, sum_mul_antipode_eq_smul, map_smul, map_one,
          LinearMap.smul_apply, Module.End.one_apply]
      simp only [← TensorProduct.tmul_sum, e2, TensorProduct.tmul_smul]
      have key' : ∑ i ∈ r.index, Coalgebra.counit (R := k) (r.right i) • r.left i = h := by
        simpa only [map_sum, TensorProduct.lift.tmul, LinearMap.flip_apply,
          LinearMap.lsmul_apply, one_smul] using
          congrArg (TensorProduct.lift (LinearMap.lsmul k H).flip)
            (Coalgebra.sum_tmul_counit_eq r)
      conv_rhs => rw [← key', map_sum, LinearMap.sum_apply, TensorProduct.sum_tmul]
      simp [TensorProduct.smul_tmul']
  exact e ▸ S.sum_mem hS

lemma mem_of_right (hS : Function.Bijective (antipode k : H → H)) {y : Y}
    (hy : ∀ x : X, (x ⊗ₜ[k] y : X ⊗[k] Y) ∈ S) (h : H) (x : X) :
    (x ⊗ₜ[k] Y.action h y : X ⊗[k] Y) ∈ S := by
  let e := LinearEquiv.ofBijective (antipode k : H →ₗ[k] H) hS
  let r := ℛ k h
  let a₁ := fun i => ℛ k (r.left i)
  let a₂ := fun i => ℛ k (r.right i)
  let φ : H ⊗[k] (H ⊗[k] H) →ₗ[k] X ⊗[k] Y :=
    TensorProduct.map (TensorProduct.lift (LinearMap.mk₂ k
        (fun a b => X.action (b * e.symm a) x)
        (by simp [mul_add]) (by simp) (by simp [add_mul]) (by simp)))
      (Y.action.toLinearMap.flip y) ∘ₗ (TensorProduct.assoc k H H H).symm.toLinearMap
  have key := congrArg φ (Coalgebra.sum_tmul_tmul_eq r a₁ a₂)
  simp only [φ, map_sum, LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.assoc_symm_tmul,
    TensorProduct.map_tmul, LinearMap.flip_apply, AlgHom.toLinearMap_apply,
    TensorProduct.lift.tmul, LinearMap.mk₂_apply] at key
  have hmem : ∀ i ∈ r.index, tensorAction X Y (r.right i)
      (X.action (e.symm (r.left i)) x ⊗ₜ y) ∈ S :=
    fun i _ => S.smul_mem _ (hy _)
  have he : ∀ i, ∑ j ∈ (a₁ i).index,
      (a₁ i).right j * e.symm ((a₁ i).left j) = Coalgebra.counit (R := k) (r.left i) • 1 :=
        fun i => by
    refine hS.1 ?_
    rw [map_sum, map_smul, antipode_one, ← sum_mul_antipode_eq_smul (a₁ i)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [antipode_mul_antidistrib]
    congr 1
    exact e.apply_symm_apply _
  have ht : ∑ i ∈ r.index, tensorAction X Y (r.right i) (X.action (e.symm (r.left i)) x ⊗ₜ y) =
      x ⊗ₜ Y.action h y := by
    simp only [fun a b => tensorAction_tmul X Y a b y]
    refine Eq.trans ?_ (key.symm.trans ?_)
    · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [map_mul, Module.End.mul_apply]
    · simp only [← TensorProduct.sum_tmul, ← LinearMap.sum_apply, ← map_sum, he, map_smul, map_one,
        LinearMap.smul_apply, Module.End.one_apply, TensorProduct.smul_tmul]
      rw [← TensorProduct.tmul_sum]
      congr 1
      conv_rhs => rw [← Coalgebra.sum_counit_smul r, map_sum, LinearMap.sum_apply]
      simp
  exact ht ▸ S.sum_mem hmem

end

end Canon.FinDimModule
