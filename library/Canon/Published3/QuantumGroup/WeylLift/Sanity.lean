import Canon.Published3.QuantumGroup.WeylLift
import Canon.Lemmas.Tilting.RankOneUniversal
import Canon.Lemmas.Tilting.WeylIntegrable
import Canon.Lemmas.Tilting.WeylModule

/-!
# Tests for the universal property of Weyl modules

`Published3.weylLift` is the only homomorphism of representations that sends the highest weight
vector to the given vector. The conditions on this vector are necessary, so that the homomorphisms
from a Weyl module correspond to the vectors which satisfy them. The highest weight vector itself
gives the identity, and in rank one the map has the known values on a basis.
-/

namespace Published3

namespace WeylLiftSanity

open QuantumGroup

section General

variable {I : Type*} {C : CartanDatum I} {B : Type*} [CommRing B] {ζ : Bˣ} {x : I → ℤ}
  {V : Type*} [AddCommGroup V] [Module B V]
  {ρ : RestrictedUq (RootDatum.rootLattice C) B ζ →ₐ[B] Module.End B V} {v : V}

/-- Two homomorphisms from a Weyl module with the same value at the highest weight vector are
equal. -/
theorem ext_of_isRepHom {f g : Tilting.WeylModule C B ζ x →ₗ[B] V}
    (hf : Hopf.IsRepHom (Tilting.WeylModule.action C B ζ x) ρ f)
    (hg : Hopf.IsRepHom (Tilting.WeylModule.action C B ζ x) ρ g)
    (h : f (weylVector C B ζ x) = g (weylVector C B ζ x)) : f = g := by
  refine LinearMap.ext fun w => ?_
  have hw : w ∈ Submodule.span (RestrictedUq (RootDatum.rootLattice C) B ζ)
      {weylVector C B ζ x} := Tilting.WeylModule.span_highestWeightVector C B ζ x ▸ trivial
  obtain ⟨u, rfl⟩ := Submodule.mem_span_singleton.1 hw
  exact (LinearMap.congr_fun (hf u) _).trans
    ((congrArg (ρ u) h).trans (LinearMap.congr_fun (hg u) _).symm)

variable [Fintype I] [DecidableEq I]

/-- The map is the only homomorphism of representations that sends the highest weight vector to
`v`. -/
theorem isRepHom_and_apply_iff (hC : C.IsFiniteType) (hx : C.IsDominant x)
    (hv : v ∈ RestrictedUq.weightSpace ρ x)
    (hE : ∀ i (r : ℕ), r ≠ 0 → ρ (RestrictedUq.E (RootDatum.rootLattice C) B ζ i r) v = 0)
    (hF : ∀ i (r : ℕ), x i < r → ρ (RestrictedUq.F (RootDatum.rootLattice C) B ζ i r) v = 0)
    (g : Tilting.WeylModule C B ζ x →ₗ[B] V) :
    Hopf.IsRepHom (Tilting.WeylModule.action C B ζ x) ρ g ∧ g (weylVector C B ζ x) = v ↔
      g = weylLift hC hx ρ hv hE hF := by
  have h := (FurtherTheory.TiltingRibbon.exists_isRepHom_weylModule C hC ζ hx ρ hv hE
    hF).choose_spec
  exact ⟨fun hg => ext_of_isRepHom hg.1 h.1 (hg.2.trans h.2.symm), fun hg => hg ▸ h⟩

/-- The conditions on `v` are necessary: the image of the highest weight vector under a homomorphism
of representations satisfies them. -/
theorem exists_isRepHom_iff (hC : C.IsFiniteType) (hx : C.IsDominant x) :
    (∃ g : Tilting.WeylModule C B ζ x →ₗ[B] V,
      Hopf.IsRepHom (Tilting.WeylModule.action C B ζ x) ρ g ∧ g (weylVector C B ζ x) = v) ↔
    v ∈ RestrictedUq.weightSpace ρ x ∧
      (∀ i (r : ℕ), r ≠ 0 → ρ (RestrictedUq.E (RootDatum.rootLattice C) B ζ i r) v = 0) ∧
      ∀ i (r : ℕ), x i < r → ρ (RestrictedUq.F (RootDatum.rootLattice C) B ζ i r) v = 0 := by
  constructor
  · rintro ⟨g, hg, rfl⟩
    have h (u) (w : Tilting.WeylModule C B ζ x) : ρ u (g w) = g (u • w) :=
      (LinearMap.congr_fun (hg u) w).symm
    have hw := Tilting.WeylModule.highestWeightVector_mem_weightSpace C B ζ x
    refine ⟨fun i => ⟨(h _ _).trans ?_, fun t => (h _ _).trans ?_⟩, fun i r hr => ?_,
      fun i r hr => ?_⟩
    · exact (congrArg g (hw i).1).trans (map_smul g _ _)
    · exact (congrArg g ((hw i).2 t)).trans (map_smul g _ _)
    · rw [h, weylVector, Tilting.WeylModule.E_smul_highestWeightVector C B ζ x i hr, map_zero]
    · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (hx i)
      rw [h, weylVector, Tilting.F_smul_highestWeightVector_eq_zero_of_lt C B ζ x i hn
        (Int.ofNat_lt.1 (hn ▸ hr)), map_zero]
  · rintro ⟨hv, hE, hF⟩
    exact ⟨_, (isRepHom_and_apply_iff hC hx hv hE hF _).2 rfl⟩

/-- The highest weight vector of the Weyl module itself gives the identity. -/
theorem weylVector_self (hC : C.IsFiniteType) (hx : C.IsDominant x)
    (hv : weylVector C B ζ x ∈ RestrictedUq.weightSpace (Tilting.WeylModule.action C B ζ x) x)
    (hE : ∀ i (r : ℕ), r ≠ 0 → Tilting.WeylModule.action C B ζ x
      (RestrictedUq.E (RootDatum.rootLattice C) B ζ i r) (weylVector C B ζ x) = 0)
    (hF : ∀ i (r : ℕ), x i < r → Tilting.WeylModule.action C B ζ x
      (RestrictedUq.F (RootDatum.rootLattice C) B ζ i r) (weylVector C B ζ x) = 0) :
    weylLift hC hx (Tilting.WeylModule.action C B ζ x) hv hE hF = LinearMap.id :=
  ((isRepHom_and_apply_iff hC hx hv hE hF _).1 ⟨fun _ => rfl, rfl⟩).symm

end General

/-- Over a field the conditions on the `F_i^(r)` hold as soon as every `F_i^(r)` with large `r`
kills the vector `v`, as in every finite-dimensional representation with integral weights. -/
theorem F_apply_eq_zero {I : Type*} {C : CartanDatum I} {k : Type*} [Field k] {ζ : kˣ} {x : I → ℤ}
    {V : Type*} [AddCommGroup V] [Module k V]
    {ρ : RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k V} {v : V}
    (hv : v ∈ RestrictedUq.weightSpace ρ x)
    (hE : ∀ i (r : ℕ), r ≠ 0 → ρ (RestrictedUq.E (RootDatum.rootLattice C) k ζ i r) v = 0)
    (hF : ∀ i, ∃ S : ℕ, ∀ s, S ≤ s → ρ (RestrictedUq.F (RootDatum.rootLattice C) k ζ i s) v = 0)
    (i : I) (r : ℕ) (hr : x i < r) : ρ (RestrictedUq.F (RootDatum.rootLattice C) k ζ i r) v = 0 :=
  Tilting.F_apply_eq_zero_of_highestWeight hv i (hE i) (hF i) hr

section RankOne

variable {C : CartanDatum (Fin 1)} {B : Type*} [CommRing B] {ζ : Bˣ} {V : Type*} [AddCommGroup V]
  [Module B V] {ρ : RestrictedUq (RootDatum.rootLattice C) B ζ →ₐ[B] Module.End B V} {v : V}

/-- In rank one the map sends the vector `F^(j) w` of the Weyl module with the highest weight vector
`w` to `F^(j) v`. -/
theorem apply_F_smul {x : Fin 1 → ℤ} (hC : C.IsFiniteType) (hx : C.IsDominant x)
    (hv : v ∈ RestrictedUq.weightSpace ρ x)
    (hE : ∀ i (r : ℕ), r ≠ 0 → ρ (RestrictedUq.E (RootDatum.rootLattice C) B ζ i r) v = 0)
    (hF : ∀ i (r : ℕ), x i < r → ρ (RestrictedUq.F (RootDatum.rootLattice C) B ζ i r) v = 0)
    (j : ℕ) : weylLift hC hx ρ hv hE hF
      (RestrictedUq.F (RootDatum.rootLattice C) B ζ 0 j • weylVector C B ζ x) =
        ρ (RestrictedUq.F (RootDatum.rootLattice C) B ζ 0 j) v := by
  obtain ⟨h₁, h₂⟩ := (isRepHom_and_apply_iff hC hx hv hE hF _).2 rfl
  exact (LinearMap.congr_fun (h₁ _) _).trans (congrArg _ h₂)

end RankOne

/-- The value at the highest weight vector, for quantum `sl₂` over the rational numbers. -/
theorem apply_weylVector_rat {C : CartanDatum (Fin 1)} {ζ : ℚˣ} {x : Fin 1 → ℤ} {V : Type}
    [AddCommGroup V] [Module ℚ V] (hC : C.IsFiniteType) (hx : C.IsDominant x)
    (ρ : RestrictedUq (RootDatum.rootLattice C) ℚ ζ →ₐ[ℚ] Module.End ℚ V) {v : V}
    (hv : v ∈ RestrictedUq.weightSpace ρ x)
    (hE : ∀ i (r : ℕ), r ≠ 0 → ρ (RestrictedUq.E (RootDatum.rootLattice C) ℚ ζ i r) v = 0)
    (hF : ∀ i (r : ℕ), x i < r → ρ (RestrictedUq.F (RootDatum.rootLattice C) ℚ ζ i r) v = 0) :
    weylLift hC hx ρ hv hE hF (weylVector C ℚ ζ x) = v :=
  ((isRepHom_and_apply_iff hC hx hv hE hF _).2 rfl).2

end WeylLiftSanity

end Published3
