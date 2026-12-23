/-
Tests of the tensor product of representations of a group functor.
-/
import Canon.Published2.GroupFunctor.Rep.Sanity
import Canon.Published2.GroupFunctor.Tensor
import Mathlib.RepresentationTheory.Basic

/-!
# Tests: tensor products of representations

* The tensor product of lines of weights `m` and `n` is the line of weight `m + n`.
* The trivial line is the line of weight `0`, and no other.
* For a constant group functor the tensor product is Mathlib's tensor product of representations
  of the group.
-/

namespace Published2.GroupFunctor.TensorTest

universe u

open CategoryTheory TensorProduct RepTest

noncomputable section

variable (k : Type u) [CommRing k] (G : CommAlgCat.{u} k ⥤ GrpCat.{u})

/-! ### Trivial representations -/

/-- The trivial representation on `V` has the module `V`. -/
theorem trivial_carrier (V : Type u) [AddCommGroup V] [Module k V] :
    Nonempty (Rep.trivial G V ≃ₗ[k] V) := ⟨LinearEquiv.refl k V⟩

/-- Every linear map between trivial representations is a morphism. -/
theorem mem_trivial {V W : Type u} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    (f : V →ₗ[k] W) : f ∈ Rep.homSubmodule (Rep.trivial G V) (Rep.trivial G W) := fun R g => by
  rw [Rep.trivial_act, Rep.trivial_act]
  rfl

/-- The trivial line of the multiplicative group is the line of weight `0`. -/
theorem trivial_iso_weight : Nonempty (Rep.trivial (unitsFunctor k) k ≅ weightRep k 0) :=
  ⟨Rep.isoOfLinearEquiv (LinearEquiv.refl k k) fun R (t : Rˣ) => LinearMap.ext fun x => by
    refine (weightRep_act k 0 R t _).trans ?_
    rw [zpow_zero, Units.val_one, one_smul]
    rfl⟩

/-- Over a nontrivial ring the line of weight `1` is not the trivial line. -/
theorem not_trivial_iso_weight [Nontrivial k] :
    ¬ Nonempty (Rep.trivial (unitsFunctor k) k ≅ weightRep k 1) := fun ⟨e⟩ => by
  obtain ⟨e'⟩ := trivial_iso_weight k
  have h0 : 𝟙 (weightRep k 0) = 0 := by
    rw [← e'.inv_hom_id, ← e.hom_inv_id_assoc e'.hom, ← Category.assoc,
      eq_zero_of_weight_ne k Int.zero_ne_one (e'.inv ≫ e.hom), Limits.zero_comp]
  exact one_ne_zero (LinearMap.congr_fun (congrArg Rep.Hom.toLinearMap h0 :
    (LinearMap.id : k →ₗ[k] k) = 0) 1)

/-! ### Weights add -/

/-- Two scalars on the factors of a tensor product give their product. -/
theorem smul_lid_baseMul {R : Type u} [CommRing R] [Algebra k R] (r s : R) (x y : R ⊗[k] k) :
    (r * s) • (TensorProduct.lid k k).toLinearMap.baseChange R (baseMul x y) =
      (TensorProduct.lid k k).toLinearMap.baseChange R (baseMul (r • x) (s • y)) := by
  rw [map_smul, map_smul, map_smul, LinearMap.smul_apply, map_smul, smul_smul, mul_comm]

/-- The tensor product of the lines of weights `m` and `n` is the line of weight `m + n`. -/
theorem weights_add (m n : ℤ) :
    Nonempty (Rep.tensorObj (G := unitsFunctor k) ⟨k, weight k m⟩ ⟨k, weight k n⟩ ≅
      ⟨k, weight k (m + n)⟩) := by
  refine ⟨Rep.isoOfLinearEquiv (TensorProduct.lid k k) fun R (t : Rˣ) => hom_ext_baseMul fun x y => ?_⟩
  have h := Rep.tensorObj_act (weightRep k m) (weightRep k n) R t x y
  have h' := smul_lid_baseMul k ((t ^ m : Rˣ) : R) ((t ^ n : Rˣ) : R) x y
  rw [weightRep_act, weightRep_act] at h
  rw [← Units.val_mul, ← zpow_add] at h'
  exact (weightRep_act k (m + n) R t _).trans
    (h'.trans (congrArg ((TensorProduct.lid k k).toLinearMap.baseChange R) h.symm))

/-! ### Constant group functors -/

/-- For representations of a group `Γ` the tensor product is Mathlib's tensor product. -/
theorem constant_act {k : Type u} [CommRing k] {Γ V W : Type u} [Group Γ] [AddCommGroup V]
    [Module k V] [AddCommGroup W] [Module k W] (ρ : Representation k Γ V)
    (σ : Representation k Γ W) (R : CommAlgCat.{u} k) (g : Γ) :
    (Rep.tensorObj (ofRepresentation ρ) (ofRepresentation σ)).act R g =
      ((ρ.tprod σ) g).baseChange R :=
  hom_ext_baseMul fun x y => by
    have h := Rep.tensorObj_act (ofRepresentation ρ) (ofRepresentation σ) R g x y
    rw [ofRepresentation_act, ofRepresentation_act, ← baseChange_map_baseMul] at h
    exact h

end

end Published2.GroupFunctor.TensorTest
