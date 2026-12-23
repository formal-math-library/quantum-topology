import Canon.Subfactor.SmallIndex.Proofs.GroupModel.AmplifiedAction
import Mathlib.GroupTheory.GroupAction.Basic

/-!
# The first level of the model of a group–subgroup subfactor

Let a finite group `G` act transitively on a finite set `X`, let `S` be the stabiliser of `x₀`,
and let it act on a star-algebra `B` carrying orthogonal projections `d x` of sum `1` that it
permutes and on a star-algebra `R`. The fixed points of `∑ x, d x ⊗ R` are a copy of the fixed
points of `S` in `R`, by `m ↦ ∑ x, d x ⊗ α (g x) m` for any `g x` with `g x • x₀ = x`.

## Main definitions

* `SmallIndexSubfactors.orbitLift d α g r`: the element `∑ x, d x ⊗ α (g x) r`.

## Main results

* `SmallIndexSubfactors.orbitLift_fixed`, `SmallIndexSubfactors.exists_orbitLift_eq`
-/

open scoped TensorProduct
open Subfactor Subfactor.JonesAmplification

namespace SmallIndexSubfactors

variable {R : Type*} [Ring R] [StarRing R] [Algebra ℂ R] [StarModule ℂ R] {G : Type*} [Group G]
  {α : G →* (R ≃⋆ₐ[ℂ] R)}

omit [StarModule ℂ R] in
/-- The automorphism of a product is the composite. -/
theorem starAut_mul_apply (g h : G) (x : R) : α (g * h) x = α g (α h x) := by
  rw [map_mul, StarAlgEquiv.mul_apply]

/-- A nonzero vector may be cancelled from the left of a tensor. -/
theorem tmul_left_cancel {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    {v : V} (hv : v ≠ 0) {w w' : W} (h : v ⊗ₜ[ℂ] w = v ⊗ₜ[ℂ] w') : w = w' := by
  classical
  let b := Module.Basis.ofVectorSpace ℂ V
  obtain ⟨i, hi⟩ : ∃ i, b.repr v i ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hv (b.repr.injective (by rw [map_zero]; exact Finsupp.ext hall))
  have e := congrArg (fun z => TensorProduct.equivFinsuppOfBasisLeft (R := ℂ) (N := W) b z i) h
  simp only [TensorProduct.equivFinsuppOfBasisLeft_apply_tmul_apply] at e
  exact smul_right_injective W hi e

variable {X : Type*} [Fintype X] {B : Type*} [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B]
  (d : X → B)

variable (α) in
/-- The element `∑ x, d x ⊗ α (g x) r`. -/
noncomputable def orbitLift (g : X → G) (r : R) :
    B ⊗[ℂ] R :=
  ∑ x, d x ⊗ₜ[ℂ] α (g x) r

variable {d} [MulAction G X] {x₀ : X} {g : X → G} (hg : ∀ x, g x • x₀ = x)

omit [StarModule ℂ R] in
include hg in
omit [Fintype X] in
/-- On the fixed points of the stabiliser `α (g x)` does not depend on the choice of `g x`. -/
theorem starAut_eq_of_smul_eq {r : R}
    (hr : ∀ s ∈ MulAction.stabilizer G x₀, α s r = r) {h : G} {x : X} (hx : h • x₀ = x) :
    α h r = α (g x) r := by
  have hs : (g x)⁻¹ * h ∈ MulAction.stabilizer G x₀ := by
    rw [MulAction.mem_stabilizer_iff, mul_smul, hx, inv_smul_eq_iff, hg x]
  conv_rhs => rw [← hr _ hs, ← starAut_mul_apply, mul_inv_cancel_left]

variable {ρ : G →* (B ≃⋆ₐ[ℂ] B)} (hρd : ∀ h x, ρ h (d x) = d (h • x))

include hg hρd in
/-- The lift of a fixed point of the stabiliser is fixed by the diagonal action. -/
theorem orbitLift_fixed {r : R}
    (hr : ∀ s ∈ MulAction.stabilizer G x₀, α s r = r) :
    orbitLift α d g r ∈ fixedPoints (ampAction ρ α) := fun h => by
  rw [orbitLift, map_sum]
  simp only [ampAction_tmul, hρd]
  refine Fintype.sum_equiv (MulAction.toPerm h) _ _ fun x => ?_
  change d (h • x) ⊗ₜ[ℂ] α h (α (g x) r) = d (h • x) ⊗ₜ[ℂ] α (g (h • x)) r
  rw [← starAut_mul_apply, starAut_eq_of_smul_eq hg hr]
  rw [mul_smul, hg x]

variable [DecidableEq X] (hdd : ∀ x y, d x * d y = if x = y then d x else 0) (hd0 : ∀ x, d x ≠ 0)

omit [MulAction G X] [StarRing B] [StarModule ℂ B] [StarRing R] [StarModule ℂ R] in
include hdd in
/-- A projection selects its term. -/
theorem tmul_one_mul_sum (y : X) (r : X → R) :
    (d y ⊗ₜ[ℂ] (1 : R)) * ∑ x, d x ⊗ₜ[ℂ] r x = d y ⊗ₜ[ℂ] r y := by
  rw [Finset.mul_sum, Finset.sum_eq_single y]
  · rw [Algebra.TensorProduct.tmul_mul_tmul, hdd, if_pos rfl, one_mul]
  · intro x _ hx
    rw [Algebra.TensorProduct.tmul_mul_tmul, hdd, if_neg (Ne.symm hx), TensorProduct.zero_tmul]
  · exact fun hy => absurd (Finset.mem_univ y) hy

omit [StarRing R] [StarModule ℂ R] in
include hdd hd0 in
omit [MulAction G X] [StarRing B] [StarModule ℂ B] in
/-- The coefficients of `∑ x, d x ⊗ r x` are determined. -/
theorem eq_of_sum_tmul_eq {r r' : X → R}
    (h : ∑ x, d x ⊗ₜ[ℂ] r x = ∑ x, d x ⊗ₜ[ℂ] r' x) : r = r' := funext fun y =>
  tmul_left_cancel (hd0 y) <| by
    rw [← tmul_one_mul_sum hdd y r, ← tmul_one_mul_sum hdd y r', h]

omit [MulAction G X] in
include hdd in
/-- For self-adjoint orthogonal projections of sum `1` the lift is a star-homomorphism. -/
theorem exists_orbitHom (g : X → G) (hdsum : ∑ x, d x = 1) (hdstar : ∀ x, star (d x) = d x) :
    ∃ L : R →⋆ₐ[ℂ] B ⊗[ℂ] R, ∀ r, L r = orbitLift α d g r := by
  have hone : orbitLift α d g 1 = 1 := by
    simp only [orbitLift, map_one, ← TensorProduct.sum_tmul, hdsum, Algebra.TensorProduct.one_def]
  have hmul : ∀ r r' : R,
      orbitLift α d g (r * r') = orbitLift α d g r * orbitLift α d g r' := fun r r' => by
    rw [orbitLift, orbitLift, orbitLift, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum, Finset.sum_eq_single x, Algebra.TensorProduct.tmul_mul_tmul, hdd,
      if_pos rfl, map_mul]
    · intro y _ hy
      rw [Algebra.TensorProduct.tmul_mul_tmul, hdd, if_neg (Ne.symm hy), TensorProduct.zero_tmul]
    · exact fun h => absurd (Finset.mem_univ x) h
  have hadd : ∀ r r' : R,
      orbitLift α d g (r + r') = orbitLift α d g r + orbitLift α d g r' := fun r r' => by
    rw [orbitLift, orbitLift, orbitLift, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ => by rw [map_add, TensorProduct.tmul_add]
  have hsmul : ∀ (c : ℂ) (r : R),
      orbitLift α d g (c • r) = c • orbitLift α d g r := fun c r => by
    rw [orbitLift, orbitLift, Finset.smul_sum]
    exact Finset.sum_congr rfl fun x _ => by rw [map_smul, TensorProduct.tmul_smul]
  have hstar : ∀ r, orbitLift α d g (star r) = star (orbitLift α d g r) := fun r => by
    rw [orbitLift, orbitLift, star_sum]
    exact Finset.sum_congr rfl fun x _ => by rw [TensorProduct.star_tmul, hdstar, map_star]
  exact ⟨{ toFun := orbitLift α d g
           map_one' := hone
           map_mul' := hmul
           map_zero' := by simpa using hsmul 0 0
           map_add' := hadd
           commutes' := fun c => by
             rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, hsmul, hone]
           map_star' := hstar }, fun _ => rfl⟩

include hg hρd hdd hd0 in
/-- Every fixed element of `∑ x, d x ⊗ R` is a lift of a fixed point of the stabiliser. -/
theorem exists_orbitLift_eq {r : X → R}
    (hfix : ∑ x, d x ⊗ₜ[ℂ] r x ∈ fixedPoints (ampAction ρ α)) :
    (∀ s ∈ MulAction.stabilizer G x₀, α s (r x₀) = r x₀) ∧
      orbitLift α d g (r x₀) = ∑ x, d x ⊗ₜ[ℂ] r x := by
  have key : ∀ h x, r (h • x) = α h (r x) := fun h x => by
    have e := hfix h
    rw [map_sum] at e
    simp only [ampAction_tmul, hρd] at e
    have e' : ∑ y, d y ⊗ₜ[ℂ] α h (r (h⁻¹ • y)) = ∑ y, d y ⊗ₜ[ℂ] r y := by
      rw [← e]
      exact (Fintype.sum_equiv (MulAction.toPerm h) _ _ fun y => by simp).symm
    rw [← congrFun (eq_of_sum_tmul_eq hdd hd0 e') (h • x), inv_smul_smul]
  refine ⟨fun s hs => ?_, Finset.sum_congr rfl fun x _ => ?_⟩
  · rw [← key, MulAction.mem_stabilizer_iff.1 hs]
  · rw [← key, hg x]

end SmallIndexSubfactors
