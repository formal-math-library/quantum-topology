import Canon.Lemmas.SmallIndexSubfactors.GroupModel.FixedPointTower
import Canon.Subfactor.Witnesses.JonesTowerAmplification
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.RingTheory.TensorProduct.Maps

/-!
# An action on both factors of a tensor product

A group acting by star-automorphisms on `B` and on `A` acts on `B ⊗ A`. This file records this
action, the slice map `x ↦ (id ⊗ φ) x`, and that an element of `B ⊗ A` commuting with `1 ⊗ r` for
all `r` in a set with scalar centralizer has the form `z ⊗ 1`.

## Main definitions

* `SmallIndexSubfactors.ampAction ρ σ`: the action `ρ ⊗ σ`.
* `SmallIndexSubfactors.sliceMap φ`: the slice map.

## Main results

* `SmallIndexSubfactors.exists_eq_tmul_one`
-/

open scoped TensorProduct
open Subfactor Subfactor.JonesAmplification

namespace SmallIndexSubfactors

variable {B : Type*} [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B]
  {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A] {G : Type*} [Group G]

/-- The star-automorphism `u ⊗ v` of `B ⊗ A`. -/
noncomputable def tensorCongrStar (u : B ≃⋆ₐ[ℂ] B) (v : A ≃⋆ₐ[ℂ] A) :
    B ⊗[ℂ] A ≃⋆ₐ[ℂ] B ⊗[ℂ] A where
  toFun := Algebra.TensorProduct.congr u.toAlgEquiv v.toAlgEquiv
  invFun := (Algebra.TensorProduct.congr u.toAlgEquiv v.toAlgEquiv).symm
  left_inv := AlgEquiv.symm_apply_apply _
  right_inv := AlgEquiv.apply_symm_apply _
  map_mul' := map_mul _
  map_add' := map_add _
  map_star' x := by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul b a => simp [map_star]
    | add x y hx hy => rw [star_add, map_add, map_add, star_add, hx, hy]
  map_smul' := map_smul _

/-- The automorphism `u ⊗ v` on pure tensors. -/
theorem tensorCongrStar_tmul (u : B ≃⋆ₐ[ℂ] B) (v : A ≃⋆ₐ[ℂ] A) (b : B) (a : A) :
    tensorCongrStar u v (b ⊗ₜ[ℂ] a) = u b ⊗ₜ[ℂ] v a := by
  change Algebra.TensorProduct.congr u.toAlgEquiv v.toAlgEquiv (b ⊗ₜ[ℂ] a) = _
  simp

/-- The action `ρ ⊗ σ` of a group on a tensor product. -/
noncomputable def ampAction (ρ : G →* (B ≃⋆ₐ[ℂ] B)) (σ : G →* (A ≃⋆ₐ[ℂ] A)) :
    G →* (B ⊗[ℂ] A ≃⋆ₐ[ℂ] B ⊗[ℂ] A) where
  toFun g := tensorCongrStar (ρ g) (σ g)
  map_one' := StarAlgEquiv.ext fun x => by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul b a => simp [tensorCongrStar_tmul]
    | add x y hx hy => rw [map_add, hx, hy, map_add]
  map_mul' g h := StarAlgEquiv.ext fun x => by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul b a => simp [tensorCongrStar_tmul, map_mul]
    | add x y hx hy => rw [map_add, hx, hy, map_add]

/-- The action on pure tensors. -/
theorem ampAction_tmul (ρ : G →* (B ≃⋆ₐ[ℂ] B)) (σ : G →* (A ≃⋆ₐ[ℂ] A)) (g : G) (b : B) (a : A) :
    ampAction ρ σ g (b ⊗ₜ[ℂ] a) = ρ g b ⊗ₜ[ℂ] σ g a :=
  tensorCongrStar_tmul _ _ _ _

/-- The action keeps the amplification of an invariant subalgebra. -/
theorem ampAction_mem_ampLevel (ρ : G →* (B ≃⋆ₐ[ℂ] B)) (σ : G →* (A ≃⋆ₐ[ℂ] A))
    {S : StarSubalgebra ℂ B} (hS : ∀ g, ∀ b ∈ S, ρ g b ∈ S) (g : G) {x : B ⊗[ℂ] A}
    (hx : x ∈ ampLevel A S) : ampAction ρ σ g x ∈ ampLevel A S := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨t, ht, a, rfl⟩ := hx
    rw [ampAction_tmul]
    exact tmul_mem_ampLevel (hS g t ht) _
  | zero => rw [map_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul c x _ hx => rw [map_smul]; exact (ampLevel A S).smul_mem hx c

/-- The action preserves the product of invariant functionals. -/
theorem ampTr_ampAction (ρ : G →* (B ≃⋆ₐ[ℂ] B)) (σ : G →* (A ≃⋆ₐ[ℂ] A)) {tr : B →ₗ[ℂ] ℂ}
    {φ : A →ₗ[ℂ] ℂ} (htr : ∀ g b, tr (ρ g b) = tr b) (hφ : ∀ g a, φ (σ g a) = φ a) (g : G)
    (x : B ⊗[ℂ] A) : ampTr tr φ (ampAction ρ σ g x) = ampTr tr φ x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul b a => rw [ampAction_tmul, ampTr_tmul, ampTr_tmul, htr, hφ]
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]

/-- The slice `id ⊗ φ`. -/
noncomputable def sliceMap (φ : A →ₗ[ℂ] ℂ) : B ⊗[ℂ] A →ₗ[ℂ] B :=
  (TensorProduct.rid ℂ B).toLinearMap ∘ₗ TensorProduct.map LinearMap.id φ

omit [StarRing B] [StarModule ℂ B] [StarRing A] [StarModule ℂ A] in
/-- The slice of a pure tensor. -/
theorem sliceMap_tmul (φ : A →ₗ[ℂ] ℂ) (b : B) (a : A) :
    sliceMap φ (b ⊗ₜ[ℂ] a) = φ a • b := by
  simp [sliceMap]

/-- The slice of an element of an amplification lies in the subalgebra. -/
theorem sliceMap_mem (φ : A →ₗ[ℂ] ℂ) {S : StarSubalgebra ℂ B} {x : B ⊗[ℂ] A}
    (hx : x ∈ ampLevel A S) : sliceMap φ x ∈ S := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨t, ht, a, rfl⟩ := hx
    rw [sliceMap_tmul]
    exact S.smul_mem ht _
  | zero => rw [map_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul c x _ hx => rw [map_smul]; exact S.smul_mem hx c

omit [StarRing B] [StarModule ℂ B] [StarRing A] [StarModule ℂ A] in
/-- For a normalised functional the slice undoes `b ↦ b ⊗ 1`. -/
theorem tmul_one_injective {φ : A →ₗ[ℂ] ℂ} (hφ : φ 1 = 1) :
    Function.Injective fun b : B => b ⊗ₜ[ℂ] (1 : A) := fun b b' h => by
  simpa [sliceMap_tmul, hφ] using congrArg (sliceMap φ) h

omit [StarRing B] [StarModule ℂ B] [StarRing A] [StarModule ℂ A] in
/-- An element of `B ⊗ A` that commutes with `1 ⊗ r` for all `r` of a set whose centralizer
consists of scalars is of the form `z ⊗ 1`. -/
theorem exists_eq_tmul_one {s : Set A}
    (hs : ∀ a : A, (∀ r ∈ s, a * r = r * a) → ∃ c : ℂ, a = c • (1 : A)) {x : B ⊗[ℂ] A}
    (hx : ∀ r ∈ s, x * ((1 : B) ⊗ₜ[ℂ] r) = (1 : B) ⊗ₜ[ℂ] r * x) :
    ∃ z : B, x = z ⊗ₜ[ℂ] (1 : A) := by
  classical
  let b := Module.Basis.ofVectorSpace ℂ B
  let c := TensorProduct.equivFinsuppOfBasisLeft (R := ℂ) (N := A) b
  have hr : ∀ (r : A) (y : B ⊗[ℂ] A) (i : _), c (y * ((1 : B) ⊗ₜ[ℂ] r)) i = c y i * r ∧
      c ((1 : B) ⊗ₜ[ℂ] r * y) i = r * c y i := fun r y i => by
    induction y using TensorProduct.induction_on with
    | zero => simp
    | tmul u a => simp [c]
    | add y z hy hz =>
      simp only [add_mul, mul_add, map_add, Finsupp.add_apply, hy.1, hy.2, hz.1, hz.2, and_self]
  choose d hd using fun i => hs (c x i) fun r hr' => by
    rw [← (hr r x i).1, ← (hr r x i).2, hx r hr']
  refine ⟨∑ i ∈ (c x).support, d i • b i, ?_⟩
  conv_lhs => rw [← c.symm_apply_apply x, TensorProduct.equivFinsuppOfBasisLeft_symm_apply]
  rw [TensorProduct.sum_tmul]
  exact Finset.sum_congr rfl fun i _ => by
    change b i ⊗ₜ[ℂ] c x i = (d i • b i) ⊗ₜ[ℂ] (1 : A)
    rw [hd i, TensorProduct.smul_tmul]

end SmallIndexSubfactors
