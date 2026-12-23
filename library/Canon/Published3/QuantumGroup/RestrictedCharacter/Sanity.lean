/-
Tests for the formal characters of modules over the restricted quantum group.
-/
import Canon.Lemmas.Tilting.Character.Tensor
import Canon.Lemmas.Tilting.Character.Weyl
import Canon.Lemmas.Tilting.RankOneTilting
import Canon.Published3.QuantumGroup.RestrictedCharacter
import Mathlib.Tactic

/-!
# Tests for formal characters at a value of the parameter

* The coefficient at a weight is the dimension of the weight space.
* The Weyl module of a dominant highest weight has the Weyl character, at every unit `ζ`. In rank
  one it is `e^n + e^(n-2) + ⋯ + e^(-n)`.
* The formal character of a direct sum is the sum, and that of a tensor product of modules of type
  one the product.
-/

namespace Published3.QuantumGroup.RestrictedCharacterSanity

open _root_.QuantumGroup Tilting

section General

variable {I : Type*} {C : CartanDatum I} {k : Type*} [Field k] {ζ : kˣ}
  {V V' : Type*} [AddCommGroup V] [Module k V] [AddCommGroup V'] [Module k V']
  [Module.Finite k V] [Module.Finite k V']
  (ρ : RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k V)
  (σ : RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k V')

omit [AddCommGroup V'] [Module k V'] [Module.Finite k V'] in
/-- The coefficient at a weight is the dimension of the weight space. -/
theorem coeff_restrictedCharacter (x : I → ℤ) :
    (restrictedCharacter ρ).coeff x = Module.finrank k (RestrictedUq.weightSpace ρ x) :=
  RestrictedUq.coeff_character ρ x

/-- The formal character of a direct sum is the sum of the formal characters. -/
theorem restrictedCharacter_prodRep :
    restrictedCharacter (Hopf.prodRep ρ σ) = restrictedCharacter ρ + restrictedCharacter σ :=
  RestrictedUq.character_prodRep ρ σ

end General

/-- The formal character of a tensor product of modules of type one is the product of the formal
characters. -/
theorem restrictedCharacter_tensorRep {I : Type*} {C : CartanDatum I} {k : Type} [Field k]
    [Algebra ℚ k] {ζ : kˣ} {V V' : Type*} [AddCommGroup V] [Module k V] [AddCommGroup V']
    [Module k V']
    [Module.Finite k V] [Module.Finite k V']
    (ρ : RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k V)
    (σ : RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k V')
    (hρ : RestrictedUq.IsTypeOne ρ) (hσ : RestrictedUq.IsTypeOne σ) :
    restrictedCharacter (Hopf.tensorRep ρ σ) = restrictedCharacter ρ * restrictedCharacter σ :=
  RestrictedUq.character_tensorRep ρ σ hρ hσ

/-- The formal character of a Weyl module is the Weyl character, also at a root of unity. -/
theorem restrictedCharacter_weylModule {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I}
    {k : Type*} [Field k] (ζ : kˣ) (hC : C.IsFiniteType) {x : I → ℤ} (hx : C.IsDominant x) :
    restrictedCharacter (WeylModule.action C k ζ x) = C.weylCharacter x :=
  character_weylModule C ζ hC hx

/-- In rank one the formal character of the Weyl module of highest weight `n` is
`e^n + e^(n-2) + ⋯ + e^(-n)`. -/
theorem restrictedCharacter_rankOne {I : Type*} [Unique I] (C : CartanDatum I) {k : Type*} [Field k]
    (ζ : kˣ) (x : I → ℤ) (n : ℕ) (hx : x default = n) :
    restrictedCharacter (WeylModule.action C k ζ x) =
      ∑ j : Fin (n + 1), AddMonoidAlgebra.single (fun _ => (n : ℤ) - 2 * ((j : ℕ) : ℤ)) (1 : ℤ) :=
  RestrictedUq.character_eq_sum_of_basis _
    ((Pi.basisFun k (Fin (n + 1))).map (WeylModule.rankOneCoord C k ζ x n hx).symm) _ fun j => by
      rw [Module.Basis.map_apply, Pi.basisFun_apply]
      exact rankOneCoord_symm_single_mem_weightSpace C k ζ x n hx j

/-- A weight is counted as often as the dimension of its weight space says: the direct sum of two
trivial modules of the quantum group of `sl₂` has the formal character `2 e^0`. -/
theorem restrictedCharacter_two :
    restrictedCharacter (Hopf.prodRep (WeylModule.action (CartanDatum.typeA 1) ℚ 1 0)
      (WeylModule.action (CartanDatum.typeA 1) ℚ 1 0)) = AddMonoidAlgebra.single 0 2 := by
  have : Module.Finite ℚ (WeylModule (CartanDatum.typeA 1) ℚ 1 0) :=
    Module.Finite.equiv (WeylModule.rankOneCoord (CartanDatum.typeA 1) ℚ 1 0 0 rfl).symm
  have h := restrictedCharacter_rankOne (CartanDatum.typeA 1) (1 : ℚˣ) 0 0 rfl
  rw [Fin.sum_univ_one] at h
  rw [restrictedCharacter_prodRep, h, ← AddMonoidAlgebra.single_add]
  rfl

end Published3.QuantumGroup.RestrictedCharacterSanity
