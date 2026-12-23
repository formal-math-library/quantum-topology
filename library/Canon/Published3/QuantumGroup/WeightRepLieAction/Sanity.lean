/-
Tests for the action of the Lie algebra on a weight representation.
-/
import Canon.Lemmas.Links3.QuantumGroup.WeightRepLieAction
import Canon.Published3.QuantumGroup.WeightRepLieAction
import Canon.Published3.QuantumGroup.WeightRepTrivial

/-!
# Tests for the action of the Lie algebra on a weight representation

* The generators act as the operators of the weight representation, and brackets as commutators;
  there is only one such action.
* The morphisms of weight representations are the linear maps that commute with the Lie algebra, and
  the action on a tensor product is the one of Lie algebras.
* Every representation of the Lie algebra that is spanned by weight vectors arises.
* For `GL₂` the action on the column vectors is the one of all matrices, and the adjoint
  representation is a weight representation.
-/

namespace Published3.QuantumGroup.WeightRepLieActionSanity

universe u

open _root_.QuantumGroup _root_.QuantumGroup.ReductiveDatum WeightRep TensorProduct
open _root_.QuantumGroup.ReductiveDatum.lieAlgebra (e f h gl2Rep)

attribute [local instance 100] LieRing.ofAssociativeRing

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {G : ReductiveDatum I Λ}

section

variable {k : Type*} [Field k] [CharZero k] {S : Type u} [CommRing S] [Algebra k S]
  {M N : WeightRep G.coroot_root S 1}

/-- The Chevalley generators act as the operators `E_i` and `F_i`. -/
theorem lieAction_generators (i : I) :
    M.lieAction k (e G k i) = M.E i ∧ M.lieAction k (f G k i) = M.F i :=
  ⟨M.lieAction_e i, M.lieAction_f i⟩

/-- The element `h_μ` multiplies the vectors of weight `x` by `⟨μ, x⟩`. -/
theorem lieAction_h_apply (μ : Λ →+ ℤ) {x : Λ} {v : M.V} (hv : v ∈ M.weight x) :
    M.lieAction k (h G k μ) v = ((μ x : ℤ) : S) • v := by
  rw [lieAction_h, M.coweight_apply μ hv]

/-- The bracket acts as the commutator. -/
theorem lieAction_bracket (x y : G.lieAlgebra k) (v : M.V) :
    M.lieAction k ⁅x, y⁆ v =
      M.lieAction k x (M.lieAction k y v) - M.lieAction k y (M.lieAction k x v) :=
  LinearMap.congr_fun (M.lieAction_lie x y) v

/-- The action is the only one with these values on the generators. -/
theorem eq_lieAction {σ : G.lieAlgebra k →ₛₗ[algebraMap k S] Module.End S M.V}
    (hσ : ∀ x y, σ ⁅x, y⁆ = σ x * σ y - σ y * σ x) (hE : ∀ i, σ (e G k i) = M.E i)
    (hF : ∀ i, σ (f G k i) = M.F i)
    (hH : ∀ (μ : Λ →+ ℤ) (x : Λ), ∀ v ∈ M.weight x, σ (h G k μ) v = ((μ x : ℤ) : S) • v) :
    σ = M.lieAction k := by
  refine LinearMap.ext fun x => ?_
  induction x using lieAlgebra_induction with
  | hh μ =>
    rw [lieAction_h]
    exact M.linearMap_ext fun x v hv => (hH μ x v hv).trans (M.coweight_apply μ hv).symm
  | he i => rw [hE, lieAction_e]
  | hf i => rw [hF, lieAction_f]
  | hadd x y hx hy => rw [map_add, map_add, hx, hy]
  | hsmul c x hx => rw [map_smulₛₗ, map_smulₛₗ, hx]
  | hlie x y hx hy => rw [hσ, lieAction_lie, hx, hy]

/-- The morphisms of weight representations are the homomorphisms of representations of the Lie
algebra.
-/
theorem mem_homSubmodule_iff_lieAction {φ : M.V →ₗ[S] N.V} : φ ∈ homSubmodule M N ↔
    ∀ (x : G.lieAlgebra k) (v : M.V), φ (M.lieAction k x v) = N.lieAction k x (φ v) :=
  mem_homSubmodule_iff.trans (forall_congr' fun _ => LinearMap.ext_iff)

/-- The action on a tensor product. -/
theorem lieAction_tmul (x : G.lieAlgebra k) (v : M.V) (w : N.V) :
    (tensorObj M N).lieAction k x (v ⊗ₜ w) =
      (M.lieAction k x v ⊗ₜ w + v ⊗ₜ N.lieAction k x w : M.V ⊗[S] N.V) :=
  LinearMap.congr_fun (lieAction_tensorObj M N x) (v ⊗ₜ w)

/-- The Lie algebra acts on the trivial representation by zero. -/
theorem lieAction_trivial (x : G.lieAlgebra k) :
    (WeightRep.trivial G.coroot_root S 1).lieAction k x = 0 := by
  refine LinearMap.congr_fun (f := (WeightRep.trivial G.coroot_root S 1).lieAction k) (g := 0)
    (eq_lieAction (fun _ _ => ?_) (fun _ => rfl) (fun _ => rfl) fun μ x v hv => ?_).symm x
  · simp
  · by_cases hx : x = 0
    · rw [hx, map_zero, Int.cast_zero, zero_smul]
      rfl
    · have h0 : v = (0 : S) := eq_zero_of_mem_singleDegree S S hx hv
      rw [h0]
      exact (smul_zero (A := S) _).symm

end

section

variable {k : Type u} [Field k] [CharZero k]

/-- Every representation of the Lie algebra that is spanned by vectors which each `h_μ` multiplies
by an integer `⟨μ, x⟩` is the one of a weight representation. -/
theorem exists_weightRep {V : Type u} [AddCommGroup V] [Module k V]
    (ρ : G.lieAlgebra k →ₗ⁅k⁆ Module.End k V)
    (hρ : ⨆ x : Λ, ⨅ μ : Λ →+ ℤ, Module.End.eigenspace (ρ (h G k μ)) (μ x : k) = ⊤) :
    ∃ (M : WeightRep G.coroot_root k 1) (φ : M.V ≃ₗ[k] V),
      ∀ x v, φ (M.lieAction k x v) = ρ x (φ v) :=
  ⟨ofLieHom ρ hρ, LinearEquiv.refl k V, fun x v =>
    LinearMap.congr_fun (lieAction_ofLieHom ρ hρ x) v⟩

/-- The adjoint representation is a weight representation, on which the Lie algebra acts by
brackets. -/
theorem lieAction_adjoint {I Λ : Type} [Fintype I] [AddCommGroup Λ] [Module.Free ℤ Λ]
    [Module.Finite ℤ Λ] (G : ReductiveDatum I Λ) (x y : G.lieAlgebra k) :
    (ofLieHom (LieAlgebra.ad k (G.lieAlgebra k)) (iSup_lieWeightSpace_ad G k)).lieAction k x y =
      ⁅x, y⁆ :=
  LinearMap.congr_fun (lieAction_ofLieHom _ (iSup_lieWeightSpace_ad G k) x) y

/-- For `GL₂` the Lie algebra acts on the column vectors by the matrices. -/
theorem lieAction_glTwoVector (x : gl2.lieAlgebra k) (v : Fin 2 → k) :
    (glTwoVector k).lieAction k x v = (gl2Rep k x).mulVec v :=
  LinearMap.congr_fun (lieAction_ofLieHom (glTwoHom k) (iSup_glTwoHom k) x) v

end

end Published3.QuantumGroup.WeightRepLieActionSanity
