/-
Tests for Weyl modules as universal finite quotients of Verma modules.
-/
import Canon.QuantumGroup.RestrictedWeyl
import Canon.Lemmas.QuantumGroup.RestrictedWeylUniversal
import Canon.Lemmas.QuantumGroup.RestrictedVermaRankOne
import Canon.Lemmas.QuantumGroup.RestrictedVermaFiniteType
import Canon.Lemmas.Tilting.Ribbon.WeylLattice

/-!
# Tests for Weyl modules as universal finite quotients of Verma modules

Let `M(x)` be the Verma module of highest weight `x` of the restricted quantum group `U` at a
unit `ζ` of a commutative ring `B`.

* A homomorphism `π : M(x) → Δ` is a Weyl module exactly when it is onto, `Δ` is finitely
  generated over `B`, and the kernel of `π` is the least submodule of `M(x)` with a quotient
  that is finitely generated over `B`.  The factorisation property holds for quotients in every
  universe, and two Weyl modules of the same highest weight are isomorphic by exactly one
  isomorphism under `M(x)`.
* Finite type, over a field of characteristic zero, at any unit `ζ`, roots of unity included:
  for a dominant weight `x` the map from `M(x)` onto `Tilting.WeylModule`, the base change of
  the lattice of the generic simple module, is a Weyl module; for a weight that is not dominant
  the Weyl module is zero.
* Quantum `sl₂` over any field, at any unit `ζ`: the same, and every Weyl module of highest
  weight `n ≥ 0` has dimension `n + 1`; the zero module is not one.
* At the generic parameter the Verma module is not its own Weyl module, and no Weyl module of
  a dominant highest weight is all of the Verma module.
-/

namespace QuantumGroup

namespace RestrictedUq

namespace WeylSanity

open Tilting

universe u v w w'

section General

variable {I : Type u} {C : CartanDatum I} {B : Type v} [CommRing B] {ζ : Bˣ} {x : I → ℤ}
variable {Δ : Type w} [AddCommGroup Δ] [Module B Δ]
  [Module (RestrictedUq (RootDatum.rootLattice C) B ζ) Δ]
  [IsScalarTower B (RestrictedUq (RootDatum.rootLattice C) B ζ) Δ]
  {π : VermaModule C B ζ x →ₗ[RestrictedUq (RootDatum.rootLattice C) B ζ] Δ}

/-- A homomorphism `π` from the Verma module is a Weyl module exactly when it is onto a module
that is finitely generated over the base ring and its kernel lies in every submodule of the
Verma module whose quotient is finitely generated over the base ring: the Weyl module is the
largest quotient of the Verma module that is finitely generated over the base ring. -/
theorem isWeylModule_iff_ker_le :
    IsWeylModule C B ζ x π ↔ Function.Surjective π ∧ Module.Finite B Δ ∧
      ∀ N : Submodule (RestrictedUq (RootDatum.rootLattice C) B ζ) (VermaModule C B ζ x),
        Module.Finite B (VermaModule C B ζ x ⧸ N) → LinearMap.ker π ≤ N :=
  RestrictedUq.isWeylModule_iff_ker_le

/-- The factorisation property of a Weyl module holds for the quotients of the Verma module in
every universe. -/
theorem existsUnique_comp_eq {V : Type w'} [AddCommGroup V] [Module B V]
    [Module (RestrictedUq (RootDatum.rootLattice C) B ζ) V]
    [IsScalarTower B (RestrictedUq (RootDatum.rootLattice C) B ζ) V]
    (h : IsWeylModule C B ζ x π)
    (p : VermaModule C B ζ x →ₗ[RestrictedUq (RootDatum.rootLattice C) B ζ] V)
    (hp : Function.Surjective p) (hV : Module.Finite B V) :
    ∃! f : Δ →ₗ[RestrictedUq (RootDatum.rootLattice C) B ζ] V, f ∘ₗ π = p :=
  h.existsUnique_comp_eq' p hp hV

/-- Two Weyl modules of the same highest weight are isomorphic, by exactly one isomorphism
that commutes with the maps from the Verma module. -/
theorem existsUnique_linearEquiv {Δ' : Type w'} [AddCommGroup Δ'] [Module B Δ']
    [Module (RestrictedUq (RootDatum.rootLattice C) B ζ) Δ']
    [IsScalarTower B (RestrictedUq (RootDatum.rootLattice C) B ζ) Δ']
    {π' : VermaModule C B ζ x →ₗ[RestrictedUq (RootDatum.rootLattice C) B ζ] Δ'}
    (h : IsWeylModule C B ζ x π) (h' : IsWeylModule C B ζ x π') :
    ∃! e : Δ ≃ₗ[RestrictedUq (RootDatum.rootLattice C) B ζ] Δ', e.toLinearMap ∘ₗ π = π' :=
  h.existsUnique_linearEquiv h'

end General

section RankOne

variable {I : Type u} [Unique I] (C : CartanDatum I) (k : Type v) [Field k] (ζ : kˣ)
  (x : I → ℤ)

/-- Quantum `sl₂` over a field, at any unit `ζ`: for a dominant weight `n`, the map from the
Verma module `M(n)` onto `Tilting.WeylModule`, the base change of the lattice that the integral
form generates in the generic simple module, is a Weyl module. -/
theorem isWeylModule_toWeylModule (n : ℕ) (hx : x default = n) :
    IsWeylModule C k ζ x (VermaModule.toWeylModule C k ζ x) :=
  RestrictedUq.isWeylModule_iff_ker_le.2 ⟨VermaModule.toWeylModule_surjective C k ζ x,
    Module.Finite.equiv (WeylModule.rankOneCoord C k ζ x n hx).symm, fun N hN => by
      have := hN
      have h := VermaModule.ker_toWeylModule_le_ker (x := x) N.mkQ
      rwa [Submodule.ker_mkQ] at h⟩

variable {Δ : Type w} [AddCommGroup Δ] [Module k Δ]
  [Module (RestrictedUq (RootDatum.rootLattice C) k ζ) Δ]
  [IsScalarTower k (RestrictedUq (RootDatum.rootLattice C) k ζ) Δ]
  {π : VermaModule C k ζ x →ₗ[RestrictedUq (RootDatum.rootLattice C) k ζ] Δ}

/-- Quantum `sl₂` over a field, at any unit `ζ`: a Weyl module of highest weight `n ≥ 0` has
dimension `n + 1`. -/
theorem finrank_eq (n : ℕ) (hx : x default = n) (h : IsWeylModule C k ζ x π) :
    Module.finrank k Δ = n + 1 := by
  obtain ⟨e, -, -⟩ := (isWeylModule_toWeylModule C k ζ x n hx).existsUnique_linearEquiv h
  rw [← (e.restrictScalars k).finrank_eq, (WeylModule.rankOneCoord C k ζ x n hx).finrank_eq,
    Module.finrank_fin_fun]

/-- Quantum `sl₂` over a field: the image of the highest weight vector in a Weyl module of
highest weight `n ≥ 0` is not zero. -/
theorem apply_vector_ne_zero (n : ℕ) (hx : x default = n) (h : IsWeylModule C k ζ x π) :
    π (VermaModule.vector C k ζ x) ≠ 0 := by
  intro h0
  have hv : VermaModule.vector C k ζ x ∈ LinearMap.ker (VermaModule.toWeylModule C k ζ x) := by
    rw [← h.ker_eq (isWeylModule_toWeylModule C k ζ x n hx)]
    exact h0
  rw [LinearMap.mem_ker, VermaModule.toWeylModule_vector] at hv
  have h2 := congrFun (congrArg (WeylModule.rankOneCoord C k ζ x n hx) hv) 0
  rw [WeylModule.rankOneCoord_highestWeightVector, map_zero, Pi.single_eq_same,
    Pi.zero_apply] at h2
  exact one_ne_zero h2

/-- Quantum `sl₂` over a field: the divided powers `F^(r)`, `r > n`, kill the image of the
highest weight vector in a Weyl module of highest weight `n ≥ 0`. -/
theorem F_smul_apply_vector (n : ℕ) (hx : x default = n) (h : IsWeylModule C k ζ x π) {r : ℕ}
    (hr : n < r) :
    F (RootDatum.rootLattice C) k ζ default r • π (VermaModule.vector C k ζ x) = 0 := by
  have hv : F (RootDatum.rootLattice C) k ζ default r • VermaModule.vector C k ζ x ∈
      LinearMap.ker (VermaModule.toWeylModule C k ζ x) := by
    rw [LinearMap.mem_ker, map_smul, VermaModule.toWeylModule_vector]
    exact F_smul_highestWeightVector_eq_zero_of_lt C k ζ x default hx hr
  rw [← h.ker_eq (isWeylModule_toWeylModule C k ζ x n hx), LinearMap.mem_ker, map_smul] at hv
  exact hv

/-- Quantum `sl₂` over a field: for a dominant weight, the zero module is not a Weyl
module. -/
theorem not_isWeylModule_zero (n : ℕ) (hx : x default = n) :
    ¬ IsWeylModule C k ζ x
      (0 : VermaModule C k ζ x →ₗ[RestrictedUq (RootDatum.rootLattice C) k ζ] PUnit.{w + 1}) :=
  fun h => apply_vector_ne_zero C k ζ x n hx h rfl

/-- Quantum `sl₂` over a field: for a weight that is not dominant, the zero module is the Weyl
module. -/
theorem isWeylModule_zero_of_neg (hx : x default < 0) :
    IsWeylModule C k ζ x
      (0 : VermaModule C k ζ x →ₗ[RestrictedUq (RootDatum.rootLattice C) k ζ] PUnit.{w + 1}) :=
  RestrictedUq.isWeylModule_iff_ker_le.2 ⟨fun _ => ⟨0, rfl⟩, inferInstance, fun N hN => by
    have := hN
    have h := VermaModule.eq_zero_of_finite_of_neg hx N.mkQ
    intro m _
    have h1 : N.mkQ m = 0 := by rw [h, LinearMap.zero_apply]
    exact (Submodule.Quotient.mk_eq_zero N).1 h1⟩

/-- Quantum `sl₂` over a field: a Weyl module of a highest weight that is not dominant is
zero. -/
theorem subsingleton_of_neg (hx : x default < 0) (h : IsWeylModule C k ζ x π) :
    Subsingleton Δ := by
  have := h.finite
  have h0 := VermaModule.eq_zero_of_finite_of_neg hx π
  refine ⟨fun a b => ?_⟩
  obtain ⟨m, rfl⟩ := h.surjective a
  obtain ⟨m', rfl⟩ := h.surjective b
  rw [h0, LinearMap.zero_apply, LinearMap.zero_apply]

end RankOne

section FiniteType

variable {I : Type u} [Fintype I] (C : CartanDatum I) (k : Type v) [Field k] [Algebra ℚ k]
  (ζ : kˣ) (x : I → ℤ)

/-- Finite type, over a field of characteristic zero, at any unit `ζ`: for a dominant weight
`x`, the map from the Verma module `M(x)` onto `Tilting.WeylModule`, the base change of the
lattice that the integral form generates in the generic simple module, is a Weyl module. -/
theorem isWeylModule_toWeylModule_of_isFiniteType (hC : C.IsFiniteType)
    (hx : C.IsDominant x) : IsWeylModule C k ζ x (VermaModule.toWeylModule C k ζ x) :=
  RestrictedUq.isWeylModule_iff_ker_le.2 ⟨VermaModule.toWeylModule_surjective C k ζ x,
    finite_weylModule C hC ζ hx, fun N hN => by
      have := hN
      have h := VermaModule.ker_toWeylModule_le_ker_of_isFiniteType (x := x) hC N.mkQ
      rwa [Submodule.ker_mkQ] at h⟩

/-- Finite type, over a field of characteristic zero: a Weyl module of a highest weight that is
not dominant is zero. -/
theorem subsingleton_of_not_isDominant {Δ : Type w} [AddCommGroup Δ] [Module k Δ]
    [Module (RestrictedUq (RootDatum.rootLattice C) k ζ) Δ]
    [IsScalarTower k (RestrictedUq (RootDatum.rootLattice C) k ζ) Δ]
    {π : VermaModule C k ζ x →ₗ[RestrictedUq (RootDatum.rootLattice C) k ζ] Δ}
    (hC : C.IsFiniteType) (hx : ¬ C.IsDominant x) (h : IsWeylModule C k ζ x π) :
    Subsingleton Δ := by
  have := h.finite
  have h0 := VermaModule.eq_zero_of_finite_of_not_isDominant hC hx π
  refine ⟨fun a b => ?_⟩
  obtain ⟨m, rfl⟩ := h.surjective a
  obtain ⟨m', rfl⟩ := h.surjective b
  rw [h0, LinearMap.zero_apply, LinearMap.zero_apply]

end FiniteType

section Generic

variable {I : Type u} [Unique I] (C : CartanDatum I) (x : I → ℤ)

/-- At the generic parameter, for quantum `sl₂`, the Verma module is not its own Weyl module:
it is not finite-dimensional. -/
theorem not_isWeylModule_id :
    ¬ IsWeylModule C (RatFunc ℚ) (genericParameter ℚ) x LinearMap.id :=
  fun h => VermaModule.not_finite C x h.finite

/-- At the generic parameter, for quantum `sl₂` and a dominant weight, a Weyl module is a
proper quotient of the Verma module. -/
theorem not_injective {Δ : Type w} [AddCommGroup Δ] [Module (RatFunc ℚ) Δ]
    [Module (RestrictedUq (RootDatum.rootLattice C) (RatFunc ℚ) (genericParameter ℚ)) Δ]
    [IsScalarTower (RatFunc ℚ)
      (RestrictedUq (RootDatum.rootLattice C) (RatFunc ℚ) (genericParameter ℚ)) Δ]
    {π : VermaModule C (RatFunc ℚ) (genericParameter ℚ) x →ₗ[RestrictedUq
      (RootDatum.rootLattice C) (RatFunc ℚ) (genericParameter ℚ)] Δ}
    (n : ℕ) (hx : x default = n) (h : IsWeylModule C (RatFunc ℚ) (genericParameter ℚ) x π) :
    ¬ Function.Injective π := by
  intro hinj
  refine VermaModule.not_injective_toWeylModule C x n hx ?_
  rw [← LinearMap.ker_eq_bot, ← h.ker_eq (isWeylModule_toWeylModule C _ _ x n hx)]
  exact LinearMap.ker_eq_bot.2 hinj

end Generic

end WeylSanity

end RestrictedUq

end QuantumGroup
