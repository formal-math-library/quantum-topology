import Canon.Tilting.Basic
import Canon.Lemmas.Tilting.FiltrationFree
import Canon.Lemmas.Tilting.TrivialModule
import Canon.Lemmas.Tilting.RankOneTilting
import Canon.Lemmas.Tilting.DualFiltration
import Canon.Lemmas.Tilting.DualTilting
import Canon.Lemmas.Tilting.RankOneMonoidal
import Canon.Lemmas.Tilting.RankOneSummandDual
import Canon.Lemmas.Tilting.RankOneExt
import Canon.Lemmas.QuantumGroup.RestrictedCharacter
import Mathlib.Data.Complex.Basic

/-!
# Tests for Weyl filtrations, dual Weyl filtrations and tilting modules

General properties, at every value of the parameter: a Weyl module of dominant highest weight
has a Weyl filtration and its dual a dual Weyl filtration; the zero module has both; both kinds
of filtration, and being tilting, pass to isomorphic modules, to extensions and to direct sums.

Duals, over a field: the dual of a module with a Weyl filtration has a dual Weyl filtration;
for a Cartan datum of finite type the dual of a finite-dimensional module with a dual Weyl
filtration has a Weyl filtration, a finite-dimensional module has a filtration of one kind if
and only if its dual has one of the other kind, and the dual of a finite-dimensional tilting
module is a tilting module.

For every Cartan datum the trivial module has a Weyl filtration and a dual Weyl filtration, so
it is a tilting module, over every commutative algebra over the rational numbers and at every
value of the parameter.

In rank one: the natural module, the Weyl module of highest weight `1`, is a tilting module
over every field; a module with a Weyl filtration or a dual Weyl filtration is finitely
generated over the ground ring, and free over it; a one-dimensional module on which `K_i` acts by
`-1` has no Weyl filtration when `-1` is not a power of the parameter.

The Weyl module of highest weight `2` at a parameter with `ζ_i ^ 2 = -1`, for instance at the
fourth root of unity `i` of the complex numbers, has a Weyl filtration but no dual Weyl
filtration, so it is not a tilting module; its dual has a dual Weyl filtration but no Weyl
filtration.

Tensor products, in rank one, over a field of characteristic zero and at every value of the
parameter: the tensor product of two Weyl modules has a Weyl filtration; having a Weyl
filtration, having a dual Weyl filtration and being a tilting module are preserved by tensor
products; the tensor square of the natural module is a tilting module.

Direct summands, in rank one and at every value of the parameter: a direct sum of two
finite-dimensional modules of type 1 has a Weyl filtration, has a dual Weyl filtration, or is a
tilting module, if and only if both summands have the property; so no direct sum with the Weyl
module of highest weight `2` is a tilting module at a parameter with `ζ_i ^ 2 = -1`.

Extensions, in rank one, over a field of characteristic zero and at every value of the
parameter, among finite-dimensional modules of type 1: every short exact sequence
`0 → S → B → Q → 0` in which `Q` has a Weyl filtration and `S` has a dual Weyl filtration
splits, that is, the first extension group of `Q` by `S` vanishes (Lemma 6 of the source); so
an extension of a tilting module by a tilting module is their direct sum.  The hypotheses on
the filtrations cannot be dropped: at a parameter with `ζ_i ^ 2 = -1` the Weyl module of
highest weight `2` is the middle term of a short exact sequence that does not split, in which
the submodule has no dual Weyl filtration or the quotient has no Weyl filtration.
-/

namespace Tilting.BasicSanity

open QuantumGroup

section General

variable {I : Type*} (C : CartanDatum I) (B : Type*) [CommRing B] (ζ : Bˣ)

/-- A Weyl module of dominant highest weight has a Weyl filtration, with one step. -/
theorem hasWeylFiltration_weylModule {x : I → ℤ} (hx : C.IsDominant x) :
    HasWeylFiltration C B ζ (WeylModule C B ζ x) :=
  hasFiltration_apply (fun y : {y : I → ℤ // C.IsDominant y} => WeylModule C B ζ y.1) ⟨x, hx⟩

/-- The zero module has a Weyl filtration, with no step. -/
theorem hasWeylFiltration_of_subsingleton (V : Type*) [AddCommGroup V]
    [Module (RestrictedUq (RootDatum.rootLattice C) B ζ) V] [Subsingleton V] :
    HasWeylFiltration C B ζ V :=
  hasFiltration_of_subsingleton _

/-- A module isomorphic to one with a Weyl filtration has a Weyl filtration. -/
theorem hasWeylFiltration_of_linearEquiv {V V' : Type*} [AddCommGroup V]
    [Module (RestrictedUq (RootDatum.rootLattice C) B ζ) V] [AddCommGroup V']
    [Module (RestrictedUq (RootDatum.rootLattice C) B ζ) V']
    (e : V ≃ₗ[RestrictedUq (RootDatum.rootLattice C) B ζ] V') (h : HasWeylFiltration C B ζ V) :
    HasWeylFiltration C B ζ V' :=
  HasFiltration.of_linearEquiv e h

/-- Extensions: if a submodule `N` of `V` and the quotient `V / N` have Weyl filtrations, then
so does `V`. -/
theorem hasWeylFiltration_of_submodule_quotient {V : Type*} [AddCommGroup V]
    [Module (RestrictedUq (RootDatum.rootLattice C) B ζ) V]
    (N : Submodule (RestrictedUq (RootDatum.rootLattice C) B ζ) V)
    (hN : HasWeylFiltration C B ζ N) (hQ : HasWeylFiltration C B ζ (V ⧸ N)) :
    HasWeylFiltration C B ζ V :=
  HasFiltration.of_submodule_quotient N hN hQ

/-- The direct sum of two modules with Weyl filtrations has a Weyl filtration. -/
theorem hasWeylFiltration_prod {V V' : Type*} [AddCommGroup V]
    [Module (RestrictedUq (RootDatum.rootLattice C) B ζ) V] [AddCommGroup V']
    [Module (RestrictedUq (RootDatum.rootLattice C) B ζ) V']
    (h : HasWeylFiltration C B ζ V) (h' : HasWeylFiltration C B ζ V') :
    HasWeylFiltration C B ζ (V × V') :=
  HasFiltration.prod h h'

/-- A nonzero module with a Weyl filtration maps onto a Weyl module of dominant highest weight:
onto the last subquotient of the filtration. -/
theorem exists_surjective_of_hasWeylFiltration {V : Type*} [AddCommGroup V]
    [Module (RestrictedUq (RootDatum.rootLattice C) B ζ) V] [Nontrivial V]
    (h : HasWeylFiltration C B ζ V) :
    ∃ (x : I → ℤ) (_ : C.IsDominant x)
      (f : V →ₗ[RestrictedUq (RootDatum.rootLattice C) B ζ] WeylModule C B ζ x),
      Function.Surjective f := by
  obtain ⟨⟨x, hx⟩, f, hf⟩ := HasFiltration.exists_surjective h
  exact ⟨x, hx, f, hf⟩

variable [Algebra ℚ B]

/-- The dual of a Weyl module of dominant highest weight has a dual Weyl filtration, with one
step. -/
theorem hasDualWeylFiltration_dualWeylModule {x : I → ℤ} (hx : C.IsDominant x) :
    HasDualWeylFiltration C B ζ (DualWeylModule C B ζ x) :=
  hasFiltration_apply (fun y : {y : I → ℤ // C.IsDominant y} => DualWeylModule C B ζ y.1) ⟨x, hx⟩

/-- The zero module has a dual Weyl filtration, with no step. -/
theorem hasDualWeylFiltration_of_subsingleton (V : Type*) [AddCommGroup V]
    [Module (RestrictedUq (RootDatum.rootLattice C) B ζ) V] [Subsingleton V] :
    HasDualWeylFiltration C B ζ V :=
  hasFiltration_of_subsingleton _

/-- A module isomorphic to one with a dual Weyl filtration has a dual Weyl filtration. -/
theorem hasDualWeylFiltration_of_linearEquiv {V V' : Type*} [AddCommGroup V]
    [Module (RestrictedUq (RootDatum.rootLattice C) B ζ) V] [AddCommGroup V']
    [Module (RestrictedUq (RootDatum.rootLattice C) B ζ) V']
    (e : V ≃ₗ[RestrictedUq (RootDatum.rootLattice C) B ζ] V')
    (h : HasDualWeylFiltration C B ζ V) : HasDualWeylFiltration C B ζ V' :=
  HasFiltration.of_linearEquiv e h

/-- Extensions: if a submodule `N` of `V` and the quotient `V / N` have dual Weyl filtrations,
then so does `V`. -/
theorem hasDualWeylFiltration_of_submodule_quotient {V : Type*} [AddCommGroup V]
    [Module (RestrictedUq (RootDatum.rootLattice C) B ζ) V]
    (N : Submodule (RestrictedUq (RootDatum.rootLattice C) B ζ) V)
    (hN : HasDualWeylFiltration C B ζ N) (hQ : HasDualWeylFiltration C B ζ (V ⧸ N)) :
    HasDualWeylFiltration C B ζ V :=
  HasFiltration.of_submodule_quotient N hN hQ

/-- The direct sum of two modules with dual Weyl filtrations has a dual Weyl filtration. -/
theorem hasDualWeylFiltration_prod {V V' : Type*} [AddCommGroup V]
    [Module (RestrictedUq (RootDatum.rootLattice C) B ζ) V] [AddCommGroup V']
    [Module (RestrictedUq (RootDatum.rootLattice C) B ζ) V']
    (h : HasDualWeylFiltration C B ζ V) (h' : HasDualWeylFiltration C B ζ V') :
    HasDualWeylFiltration C B ζ (V × V') :=
  HasFiltration.prod h h'

/-- The zero module is a tilting module. -/
theorem isTilting_of_subsingleton (V : Type*) [AddCommGroup V]
    [Module (RestrictedUq (RootDatum.rootLattice C) B ζ) V] [Subsingleton V] :
    IsTilting C B ζ V :=
  ⟨hasFiltration_of_subsingleton _, hasFiltration_of_subsingleton _⟩

/-- A module isomorphic to a tilting module is a tilting module. -/
theorem isTilting_of_linearEquiv {V V' : Type*} [AddCommGroup V]
    [Module (RestrictedUq (RootDatum.rootLattice C) B ζ) V] [AddCommGroup V']
    [Module (RestrictedUq (RootDatum.rootLattice C) B ζ) V']
    (e : V ≃ₗ[RestrictedUq (RootDatum.rootLattice C) B ζ] V') (h : IsTilting C B ζ V) :
    IsTilting C B ζ V' :=
  ⟨HasFiltration.of_linearEquiv e h.1, HasFiltration.of_linearEquiv e h.2⟩

/-- The direct sum of two tilting modules is a tilting module. -/
theorem isTilting_prod {V V' : Type*} [AddCommGroup V]
    [Module (RestrictedUq (RootDatum.rootLattice C) B ζ) V] [AddCommGroup V']
    [Module (RestrictedUq (RootDatum.rootLattice C) B ζ) V']
    (h : IsTilting C B ζ V) (h' : IsTilting C B ζ V') : IsTilting C B ζ (V × V') :=
  ⟨HasFiltration.prod h.1 h'.1, HasFiltration.prod h.2 h'.2⟩

/-- A tilting module has a Weyl filtration and a dual Weyl filtration, and conversely. -/
theorem isTilting_iff {V : Type*} [AddCommGroup V]
    [Module (RestrictedUq (RootDatum.rootLattice C) B ζ) V] :
    IsTilting C B ζ V ↔ HasWeylFiltration C B ζ V ∧ HasDualWeylFiltration C B ζ V :=
  Iff.rfl

end General

section RankOne

variable {I : Type*} [Unique I] (C : CartanDatum I) (B : Type*) [CommRing B] (ζ : Bˣ)

/-- In rank one a module with a Weyl filtration is finitely generated over the ground ring:
the Weyl module of highest weight `n` is free of rank `n + 1`. -/
theorem finite_of_hasWeylFiltration {V : Type*} [AddCommGroup V] [Module B V]
    [Module (RestrictedUq (RootDatum.rootLattice C) B ζ) V]
    [IsScalarTower B (RestrictedUq (RootDatum.rootLattice C) B ζ) V]
    (h : HasWeylFiltration C B ζ V) : Module.Finite B V := by
  have : ∀ y : {y : I → ℤ // C.IsDominant y}, Module.Finite B (WeylModule C B ζ y.1) :=
    fun y => Module.Finite.equiv
      (WeylModule.rankOneCoord C B ζ y.1 (y.1 default).toNat
        (Int.toNat_of_nonneg (y.2 default)).symm).symm
  exact HasFiltration.finite B h

/-- In rank one a module with a Weyl filtration is free over the ground ring, whatever that ring
is: the Weyl modules are free, and every step of the filtration splits over the ground ring. -/
theorem free_of_hasWeylFiltration {V : Type*} [AddCommGroup V] [Module B V]
    [Module (RestrictedUq (RootDatum.rootLattice C) B ζ) V]
    [IsScalarTower B (RestrictedUq (RootDatum.rootLattice C) B ζ) V]
    (h : HasWeylFiltration C B ζ V) : Module.Free B V := by
  have : ∀ y : {y : I → ℤ // C.IsDominant y}, Module.Free B (WeylModule C B ζ y.1) :=
    fun y => Module.Free.of_equiv
      (WeylModule.rankOneCoord C B ζ y.1 (y.1 default).toNat
        (Int.toNat_of_nonneg (y.2 default)).symm).symm
  exact HasFiltration.free B h

/-- In rank one a module with a dual Weyl filtration is finitely generated over the ground ring:
only dominant highest weights occur, and the dual of a free module of finite rank is free of
finite rank. -/
theorem finite_of_hasDualWeylFiltration [Algebra ℚ B] {V : Type*} [AddCommGroup V] [Module B V]
    [Module (RestrictedUq (RootDatum.rootLattice C) B ζ) V]
    [IsScalarTower B (RestrictedUq (RootDatum.rootLattice C) B ζ) V]
    (h : HasDualWeylFiltration C B ζ V) : Module.Finite B V := by
  have : ∀ y : {y : I → ℤ // C.IsDominant y}, Module.Finite B (DualWeylModule C B ζ y.1) :=
    fun y =>
      let e := WeylModule.rankOneCoord C B ζ y.1 (y.1 default).toNat
        (Int.toNat_of_nonneg (y.2 default)).symm
      Module.Finite.equiv (M := Module.Dual B (Fin ((y.1 default).toNat + 1) → B)) e.dualMap
  exact HasFiltration.finite B h

/-- In rank one a module with a dual Weyl filtration is free over the ground ring. -/
theorem free_of_hasDualWeylFiltration [Algebra ℚ B] {V : Type*} [AddCommGroup V] [Module B V]
    [Module (RestrictedUq (RootDatum.rootLattice C) B ζ) V]
    [IsScalarTower B (RestrictedUq (RootDatum.rootLattice C) B ζ) V]
    (h : HasDualWeylFiltration C B ζ V) : Module.Free B V := by
  have : ∀ y : {y : I → ℤ // C.IsDominant y}, Module.Free B (DualWeylModule C B ζ y.1) :=
    fun y =>
      let e := WeylModule.rankOneCoord C B ζ y.1 (y.1 default).toNat
        (Int.toNat_of_nonneg (y.2 default)).symm
      Module.Free.of_equiv (M := Module.Dual B (Fin ((y.1 default).toNat + 1) → B)) e.dualMap
  exact HasFiltration.free B h

end RankOne

section Sign

variable {I : Type*} [Unique I] (C : CartanDatum I) (k : Type*) [Field k] (ζ : kˣ)

/-- Something without a Weyl filtration, in rank one: a one-dimensional module on which `K_i`
acts by `-1`, the module of the sign character of an additive map `s` that is odd on the simple
root, when `-1` is not a power of `ζ`, as for `ζ = 1` or for a root of unity of odd order.  A
nonzero module with a Weyl filtration maps onto a Weyl module, and `K_i` multiplies the highest
weight vector of a Weyl module by a power of `ζ`. -/
theorem not_hasWeylFiltration_sign (hζ : ∀ m : ℤ, ((ζ ^ m : kˣ) : k) ≠ -1)
    (s : (I →₀ ℤ) →+ ℤ) (hs : Odd (s ((RootDatum.rootLattice C).root default))) :
    letI : Module (RestrictedUq (RootDatum.rootLattice C) k ζ) k :=
      Module.compHom k (RestrictedUq.signHom (RootDatum.rootLattice C) k ζ s).toRingHom
    ¬ HasWeylFiltration C k ζ k := by
  let _ : Module (RestrictedUq (RootDatum.rootLattice C) k ζ) k :=
    Module.compHom k (RestrictedUq.signHom (RootDatum.rootLattice C) k ζ s).toRingHom
  intro h
  obtain ⟨⟨x, hx⟩, f, hf⟩ := HasFiltration.exists_surjective h
  obtain ⟨a, ha⟩ := hf (WeylModule.highestWeightVector C k ζ x)
  have hK := WeylModule.K_root_smul_highestWeightVector C k ζ x default
  have hKa : RestrictedUq.K (RootDatum.rootLattice C) k ζ
      ((RootDatum.rootLattice C).root default) • a = -a := by
    change RestrictedUq.signHom (RootDatum.rootLattice C) k ζ s
      (RestrictedUq.K (RootDatum.rootLattice C) k ζ ((RootDatum.rootLattice C).root default)) *
        a = -a
    rw [RestrictedUq.signHom_K, hs.neg_one_zpow]
    simp
  rw [← ha, ← map_smul, hKa, map_neg, ha] at hK
  have hv : WeylModule.highestWeightVector C k ζ x ≠ 0 := fun h0 => by
    have hc := WeylModule.rankOneCoord_highestWeightVector C k ζ x (x default).toNat
      (Int.toNat_of_nonneg (hx default)).symm
    rw [h0, map_zero] at hc
    have := congrFun hc 0
    simp at this
  have hc : (((ζ ^ C.d default) ^ x default : kˣ) : k) = -1 := by
    have h1 : ((((ζ ^ C.d default) ^ x default : kˣ) : k) + 1) •
        WeylModule.highestWeightVector C k ζ x = 0 := by
      rw [add_smul, one_smul, ← hK, neg_add_cancel]
    rcases smul_eq_zero.1 h1 with h2 | h2
    · exact eq_neg_of_add_eq_zero_left h2
    · exact absurd h2 hv
  refine hζ ((C.d default : ℤ) * x default) ?_
  rw [zpow_mul, zpow_natCast]
  exact hc

end Sign

section Trivial

variable {I : Type*} (C : CartanDatum I) (B : Type*) [CommRing B] [Algebra ℚ B] (ζ : Bˣ)

/-- For every Cartan datum the trivial module, on which the restricted quantum group acts
through its counit, has a Weyl filtration: it is the Weyl module of highest weight `0`. -/
theorem hasWeylFiltration_trivialRep :
    letI : Module (RestrictedUq (RootDatum.rootLattice C) B ζ) B :=
      Module.compHom B (Hopf.trivialRep B (RestrictedUq (RootDatum.rootLattice C) B ζ)).toRingHom
    HasWeylFiltration C B ζ B :=
  Tilting.hasWeylFiltration_trivialRep C B ζ

/-- The trivial module has a dual Weyl filtration: it is the dual of the Weyl module of highest
weight `0`. -/
theorem hasDualWeylFiltration_trivialRep :
    letI : Module (RestrictedUq (RootDatum.rootLattice C) B ζ) B :=
      Module.compHom B (Hopf.trivialRep B (RestrictedUq (RootDatum.rootLattice C) B ζ)).toRingHom
    HasDualWeylFiltration C B ζ B :=
  Tilting.hasDualWeylFiltration_trivialRep C B ζ

/-- The trivial module is a tilting module, for every Cartan datum and at every value of the
parameter. -/
theorem isTilting_trivialRep :
    letI : Module (RestrictedUq (RootDatum.rootLattice C) B ζ) B :=
      Module.compHom B (Hopf.trivialRep B (RestrictedUq (RootDatum.rootLattice C) B ζ)).toRingHom
    IsTilting C B ζ B :=
  Tilting.isTilting_trivialRep C B ζ

end Trivial

section RankOneField

variable {I : Type*} [Unique I] (C : CartanDatum I) (k : Type*) [Field k] [Algebra ℚ k]
  (ζ : kˣ) (x : I → ℤ)

/-- In rank one the natural module, the Weyl module of highest weight `1`, has a dual Weyl
filtration at every value of the parameter: it is isomorphic to its own dual. -/
theorem hasDualWeylFiltration_natural (hx : x default = 1) :
    HasDualWeylFiltration C k ζ (WeylModule C k ζ x) :=
  Tilting.hasDualWeylFiltration_natural C k ζ x hx

/-- In rank one the natural module is a tilting module, at every value of the parameter. -/
theorem isTilting_natural (hx : x default = 1) : IsTilting C k ζ (WeylModule C k ζ x) :=
  Tilting.isTilting_natural C k ζ x hx

/-- In rank one, at a parameter with `ζ_i ^ 2 = -1`, the Weyl module of highest weight `2` has
no dual Weyl filtration. -/
theorem not_hasDualWeylFiltration_weylModule_two (hx : x default = 2)
    (hq : ((ζ ^ C.d default : kˣ) : k) ^ 2 = -1) :
    ¬ HasDualWeylFiltration C k ζ (WeylModule C k ζ x) :=
  Tilting.not_hasDualWeylFiltration_weylModule_two C k ζ x hx hq

/-- In rank one, at a parameter with `ζ_i ^ 2 = -1`, the Weyl module of highest weight `2` is
not a tilting module, although it has a Weyl filtration. -/
theorem not_isTilting_weylModule_two (hx : x default = 2)
    (hq : ((ζ ^ C.d default : kˣ) : k) ^ 2 = -1) :
    HasWeylFiltration C k ζ (WeylModule C k ζ x) ∧ ¬ IsTilting C k ζ (WeylModule C k ζ x) :=
  ⟨hasWeylFiltration_weylModule C k ζ
      (fun i => by rw [Unique.eq_default i, hx]; exact zero_le_two),
    Tilting.not_isTilting_weylModule_two C k ζ x hx hq⟩

/-- The same at the fourth root of unity `i` of the complex numbers, for a Cartan datum of rank
one with symmetrizer `1`: the Weyl module of highest weight `2` has a Weyl filtration, it has
no dual Weyl filtration, and it is not a tilting module. -/
theorem weylModule_two_complex {J : Type*} [Unique J] (D : CartanDatum J)
    (hd : D.d default = 1) (y : J → ℤ) (hy : y default = 2) :
    HasWeylFiltration D ℂ (Units.mk0 Complex.I Complex.I_ne_zero)
        (WeylModule D ℂ (Units.mk0 Complex.I Complex.I_ne_zero) y) ∧
      ¬ HasDualWeylFiltration D ℂ (Units.mk0 Complex.I Complex.I_ne_zero)
        (WeylModule D ℂ (Units.mk0 Complex.I Complex.I_ne_zero) y) ∧
      ¬ IsTilting D ℂ (Units.mk0 Complex.I Complex.I_ne_zero)
        (WeylModule D ℂ (Units.mk0 Complex.I Complex.I_ne_zero) y) := by
  have hq : (((Units.mk0 Complex.I Complex.I_ne_zero) ^ D.d default : ℂˣ) : ℂ) ^ 2 = -1 := by
    rw [hd, pow_one, Units.val_mk0, Complex.I_sq]
  exact ⟨(not_isTilting_weylModule_two D ℂ _ y hy hq).1,
    not_hasDualWeylFiltration_weylModule_two D ℂ _ y hy hq,
    (not_isTilting_weylModule_two D ℂ _ y hy hq).2⟩

end RankOneField

section Dual

variable {I : Type*} (C : CartanDatum I) {k : Type*} [Field k] [Algebra ℚ k] (ζ : kˣ)
  {V : Type*} [AddCommGroup V] [Module k V]
  (ρ : RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k V)

/-- Over a field, the dual of a module with a Weyl filtration has a dual Weyl filtration.  The
module is given by a representation `ρ`, and the restricted quantum group acts on the dual
space through the antipode. -/
theorem hasDualWeylFiltration_dual
    (h : letI : Module (RestrictedUq (RootDatum.rootLattice C) k ζ) V :=
        Module.compHom V ρ.toRingHom
      HasWeylFiltration C k ζ V) :
    letI : Module (RestrictedUq (RootDatum.rootLattice C) k ζ) (Module.Dual k V) :=
      Module.compHom _ (Hopf.dualRep ρ).toRingHom
    HasDualWeylFiltration C k ζ (Module.Dual k V) :=
  hasDualWeylFiltration_dualRep C ζ ρ h

/-- Over a field, for a Cartan datum of finite type, the dual of a finite-dimensional module
with a dual Weyl filtration has a Weyl filtration. -/
theorem hasWeylFiltration_dual [Fintype I] (hC : C.IsFiniteType) [Module.Finite k V]
    (h : letI : Module (RestrictedUq (RootDatum.rootLattice C) k ζ) V :=
        Module.compHom V ρ.toRingHom
      HasDualWeylFiltration C k ζ V) :
    letI : Module (RestrictedUq (RootDatum.rootLattice C) k ζ) (Module.Dual k V) :=
      Module.compHom _ (Hopf.dualRep ρ).toRingHom
    HasWeylFiltration C k ζ (Module.Dual k V) :=
  hasWeylFiltration_dualRep C ζ ρ hC h

/-- Over a field, for a Cartan datum of finite type, the dual of a finite-dimensional tilting
module is a tilting module. -/
theorem isTilting_dual [Fintype I] (hC : C.IsFiniteType) [Module.Finite k V]
    (h : letI : Module (RestrictedUq (RootDatum.rootLattice C) k ζ) V :=
        Module.compHom V ρ.toRingHom
      IsTilting C k ζ V) :
    letI : Module (RestrictedUq (RootDatum.rootLattice C) k ζ) (Module.Dual k V) :=
      Module.compHom _ (Hopf.dualRep ρ).toRingHom
    IsTilting C k ζ (Module.Dual k V) :=
  isTilting_dualRep C ζ ρ hC h

/-- Over a field, for a Cartan datum of finite type, a finite-dimensional module has a dual Weyl
filtration if and only if its dual has a Weyl filtration. -/
theorem hasDualWeylFiltration_iff_hasWeylFiltration_dual [Fintype I] (hC : C.IsFiniteType)
    [Module.Finite k V] :
    (letI : Module (RestrictedUq (RootDatum.rootLattice C) k ζ) V :=
        Module.compHom V ρ.toRingHom;
      HasDualWeylFiltration C k ζ V) ↔
    (letI : Module (RestrictedUq (RootDatum.rootLattice C) k ζ) (Module.Dual k V) :=
        Module.compHom _ (Hopf.dualRep ρ).toRingHom;
      HasWeylFiltration C k ζ (Module.Dual k V)) :=
  hasDualWeylFiltration_iff_hasWeylFiltration_dualRep C ζ ρ hC

/-- Over a field, for a Cartan datum of finite type, a finite-dimensional module has a Weyl
filtration if and only if its dual has a dual Weyl filtration. -/
theorem hasWeylFiltration_iff_hasDualWeylFiltration_dual [Fintype I] (hC : C.IsFiniteType)
    [Module.Finite k V] :
    (letI : Module (RestrictedUq (RootDatum.rootLattice C) k ζ) V :=
        Module.compHom V ρ.toRingHom;
      HasWeylFiltration C k ζ V) ↔
    (letI : Module (RestrictedUq (RootDatum.rootLattice C) k ζ) (Module.Dual k V) :=
        Module.compHom _ (Hopf.dualRep ρ).toRingHom;
      HasDualWeylFiltration C k ζ (Module.Dual k V)) :=
  hasWeylFiltration_iff_hasDualWeylFiltration_dualRep C ζ ρ hC

end Dual

section DualNonExample

variable {I : Type*} [Unique I] (C : CartanDatum I) (k : Type*) [Field k] [Algebra ℚ k]
  (ζ : kˣ) (x : I → ℤ)

/-- In rank one, at a parameter with `ζ_i ^ 2 = -1`, the dual of the Weyl module of highest
weight `2` has a dual Weyl filtration but no Weyl filtration: otherwise the Weyl module, which
is the dual of its dual, would have a dual Weyl filtration. -/
theorem not_hasWeylFiltration_dualWeylModule_two (hx : x default = 2)
    (hq : ((ζ ^ C.d default : kˣ) : k) ^ 2 = -1) :
    HasDualWeylFiltration C k ζ (DualWeylModule C k ζ x) ∧
      ¬ HasWeylFiltration C k ζ (DualWeylModule C k ζ x) := by
  refine ⟨hasDualWeylFiltration_dualWeylModule C k ζ
    (fun i => by rw [Unique.eq_default i, hx]; exact zero_le_two), fun h => ?_⟩
  have hfin : Module.Finite k (WeylModule C k ζ x) :=
    Module.Finite.equiv (WeylModule.rankOneCoord C k ζ x 2 hx).symm
  exact Tilting.not_hasDualWeylFiltration_weylModule_two C k ζ x hx hq
    ((hasDualWeylFiltration_iff_hasWeylFiltration_dualRep C ζ (WeylModule.action C k ζ x)
      (isFiniteType_of_unique C)).2 h)

/-- In rank one, at a parameter with `ζ_i ^ 2 = -1`, the dual of the Weyl module of highest
weight `2` is not a tilting module, although it has a dual Weyl filtration: a dual Weyl
filtration alone does not make a module tilting. -/
theorem not_isTilting_dualWeylModule_two (hx : x default = 2)
    (hq : ((ζ ^ C.d default : kˣ) : k) ^ 2 = -1) :
    HasDualWeylFiltration C k ζ (DualWeylModule C k ζ x) ∧
      ¬ IsTilting C k ζ (DualWeylModule C k ζ x) :=
  ⟨(not_hasWeylFiltration_dualWeylModule_two C k ζ x hx hq).1,
    fun h => (not_hasWeylFiltration_dualWeylModule_two C k ζ x hx hq).2 h.1⟩

end DualNonExample

section Tensor

open scoped TensorProduct

universe u

variable {I : Type*} [Unique I] (C : CartanDatum I) {k : Type u} [Field k] [Algebra ℚ k] (ζ : kˣ)

/-- In rank one, at every value of the parameter, roots of unity included, the tensor product
of two Weyl modules of dominant highest weights, on which the restricted quantum group acts
through its coproduct, has a Weyl filtration. -/
theorem hasWeylFiltration_weylModule_tensor_weylModule {x y : I → ℤ} (hx : C.IsDominant x)
    (hy : C.IsDominant y) :
    letI : Module (RestrictedUq (RootDatum.rootLattice C) k ζ)
        (WeylModule C k ζ x ⊗[k] WeylModule C k ζ y) :=
      Module.compHom _
        (Hopf.tensorRep (WeylModule.action C k ζ x) (WeylModule.action C k ζ y)).toRingHom
    HasWeylFiltration C k ζ (WeylModule C k ζ x ⊗[k] WeylModule C k ζ y) :=
  hasWeylFiltration_tensorRep C ζ _ _ (Tilting.hasWeylFiltration_weylModule C k ζ hx)
    (Tilting.hasWeylFiltration_weylModule C k ζ hy)

variable {V X : Type u} [AddCommGroup V] [Module k V] [AddCommGroup X] [Module k X]
  (ρ : RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k V)
  (σ : RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k X)

/-- In rank one, over a field of characteristic zero and at every value of the parameter,
having a Weyl filtration is preserved by tensor products.  The modules are given by
representations `ρ` and `σ`, and the restricted quantum group acts on the tensor product
through its coproduct. -/
theorem hasWeylFiltration_tensor
    (hV : letI : Module (RestrictedUq (RootDatum.rootLattice C) k ζ) V :=
        Module.compHom V ρ.toRingHom
      HasWeylFiltration C k ζ V)
    (hX : letI : Module (RestrictedUq (RootDatum.rootLattice C) k ζ) X :=
        Module.compHom X σ.toRingHom
      HasWeylFiltration C k ζ X) :
    letI : Module (RestrictedUq (RootDatum.rootLattice C) k ζ) (V ⊗[k] X) :=
      Module.compHom _ (Hopf.tensorRep ρ σ).toRingHom
    HasWeylFiltration C k ζ (V ⊗[k] X) :=
  hasWeylFiltration_tensorRep C ζ ρ σ hV hX

/-- In rank one, over a field of characteristic zero and at every value of the parameter,
having a dual Weyl filtration is preserved by tensor products of finite-dimensional modules. -/
theorem hasDualWeylFiltration_tensor [Module.Finite k V] [Module.Finite k X]
    (hV : letI : Module (RestrictedUq (RootDatum.rootLattice C) k ζ) V :=
        Module.compHom V ρ.toRingHom
      HasDualWeylFiltration C k ζ V)
    (hX : letI : Module (RestrictedUq (RootDatum.rootLattice C) k ζ) X :=
        Module.compHom X σ.toRingHom
      HasDualWeylFiltration C k ζ X) :
    letI : Module (RestrictedUq (RootDatum.rootLattice C) k ζ) (V ⊗[k] X) :=
      Module.compHom _ (Hopf.tensorRep ρ σ).toRingHom
    HasDualWeylFiltration C k ζ (V ⊗[k] X) :=
  hasDualWeylFiltration_tensorRep C ζ ρ σ hV hX

/-- In rank one, over a field of characteristic zero and at every value of the parameter,
the tensor product of two finite-dimensional tilting modules is a tilting module. -/
theorem isTilting_tensor [Module.Finite k V] [Module.Finite k X]
    (hV : letI : Module (RestrictedUq (RootDatum.rootLattice C) k ζ) V :=
        Module.compHom V ρ.toRingHom
      IsTilting C k ζ V)
    (hX : letI : Module (RestrictedUq (RootDatum.rootLattice C) k ζ) X :=
        Module.compHom X σ.toRingHom
      IsTilting C k ζ X) :
    letI : Module (RestrictedUq (RootDatum.rootLattice C) k ζ) (V ⊗[k] X) :=
      Module.compHom _ (Hopf.tensorRep ρ σ).toRingHom
    IsTilting C k ζ (V ⊗[k] X) :=
  isTilting_tensorRep C ζ ρ σ hV hX

/-- In rank one the tensor square of the natural module is a tilting module at every value of
the parameter: also where `ζ_i ^ 2 = -1`, at which the Weyl module of highest weight `2`, of
the same highest weight, is not a tilting module. -/
theorem isTilting_natural_tensor_natural {J : Type} [Unique J] (D : CartanDatum J)
    (x : J → ℤ) (hx : x default = 1) :
    letI : Module (RestrictedUq (RootDatum.rootLattice D) k ζ)
        (WeylModule D k ζ x ⊗[k] WeylModule D k ζ x) :=
      Module.compHom _
        (Hopf.tensorRep (WeylModule.action D k ζ x) (WeylModule.action D k ζ x)).toRingHom
    IsTilting D k ζ (WeylModule D k ζ x ⊗[k] WeylModule D k ζ x) :=
  haveI : Module.Finite k (WeylModule D k ζ x) :=
    Module.Finite.equiv (WeylModule.rankOneCoord D k ζ x 1 hx).symm
  isTilting_tensorRep D ζ _ _ (Tilting.isTilting_natural D k ζ x hx)
    (Tilting.isTilting_natural D k ζ x hx)

end Tensor

section Summand

universe u

variable {I : Type*} [Unique I] (C : CartanDatum I) {k : Type*} [Field k] (ζ : kˣ)
variable {V V' : Type u} [AddCommGroup V] [Module k V]
  [Module (RestrictedUq (RootDatum.rootLattice C) k ζ) V]
  [IsScalarTower k (RestrictedUq (RootDatum.rootLattice C) k ζ) V] [Module.Finite k V]
  [AddCommGroup V'] [Module k V'] [Module (RestrictedUq (RootDatum.rootLattice C) k ζ) V']
  [IsScalarTower k (RestrictedUq (RootDatum.rootLattice C) k ζ) V'] [Module.Finite k V']

/-- Direct summands, in rank one, over every field and at every value of the parameter: the
direct sum of two finite-dimensional modules of type 1 has a Weyl filtration if and only if
both summands have Weyl filtrations. -/
theorem hasWeylFiltration_prod_iff
    (hV : RestrictedUq.IsTypeOne
      (Algebra.lsmul k k V : RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k V))
    (hV' : RestrictedUq.IsTypeOne
      (Algebra.lsmul k k V' : RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k V')) :
    HasWeylFiltration C k ζ (V × V') ↔ HasWeylFiltration C k ζ V ∧ HasWeylFiltration C k ζ V' :=
  Tilting.hasWeylFiltration_prod_iff C ζ hV hV'

variable [Algebra ℚ k]

/-- Direct summands, in rank one, over a field of characteristic zero: the direct sum of two
finite-dimensional modules of type 1 has a dual Weyl filtration if and only if both summands
have dual Weyl filtrations. -/
theorem hasDualWeylFiltration_prod_iff
    (hV : RestrictedUq.IsTypeOne
      (Algebra.lsmul k k V : RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k V))
    (hV' : RestrictedUq.IsTypeOne
      (Algebra.lsmul k k V' : RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k V')) :
    HasDualWeylFiltration C k ζ (V × V') ↔
      HasDualWeylFiltration C k ζ V ∧ HasDualWeylFiltration C k ζ V' :=
  Tilting.hasDualWeylFiltration_prod_iff C ζ hV hV'

/-- Direct summands, in rank one, over a field of characteristic zero: the direct sum of two
finite-dimensional modules of type 1 is a tilting module if and only if both summands are
tilting modules. -/
theorem isTilting_prod_iff
    (hV : RestrictedUq.IsTypeOne
      (Algebra.lsmul k k V : RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k V))
    (hV' : RestrictedUq.IsTypeOne
      (Algebra.lsmul k k V' : RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k V')) :
    IsTilting C k ζ (V × V') ↔ IsTilting C k ζ V ∧ IsTilting C k ζ V' :=
  Tilting.isTilting_prod_iff_of_isTypeOne C ζ hV hV'

end Summand

section SummandNonExample

universe u v

variable {I : Type v} [Unique I] (C : CartanDatum I) {k : Type u} [Field k] [Algebra ℚ k]
  (ζ : kˣ) (x : I → ℤ)
variable {V' : Type (max u v)} [AddCommGroup V'] [Module k V']
  [Module (RestrictedUq (RootDatum.rootLattice C) k ζ) V']
  [IsScalarTower k (RestrictedUq (RootDatum.rootLattice C) k ζ) V'] [Module.Finite k V']

/-- In rank one, at a parameter with `ζ_i ^ 2 = -1`, no direct sum of the Weyl module of highest
weight `2` with a finite-dimensional module of type 1 is a tilting module: a direct summand of
a tilting module is a tilting module. -/
theorem not_isTilting_weylModule_two_prod (hx : x default = 2)
    (hq : ((ζ ^ C.d default : kˣ) : k) ^ 2 = -1)
    (hV' : RestrictedUq.IsTypeOne
      (Algebra.lsmul k k V' : RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k V')) :
    ¬ IsTilting C k ζ (WeylModule C k ζ x × V') := by
  have hfin : Module.Finite k (WeylModule C k ζ x) :=
    Module.Finite.equiv (WeylModule.rankOneCoord C k ζ x 2 hx).symm
  intro h
  exact Tilting.not_isTilting_weylModule_two C k ζ x hx hq
    ((Tilting.isTilting_prod_iff_of_isTypeOne C ζ
      (isTypeOne_weylModule_of_unique C k ζ x 2 hx) hV').1 h).1

end SummandNonExample

section Extension

variable {I : Type*} [Unique I] (C : CartanDatum I) {k : Type*} [Field k] [Algebra ℚ k]
  (ζ : kˣ)
variable {Q S B : Type*} [AddCommGroup Q]
  [Module (RestrictedUq (RootDatum.rootLattice C) k ζ) Q] [AddCommGroup S]
  [Module (RestrictedUq (RootDatum.rootLattice C) k ζ) S]
  [AddCommGroup B] [Module k B] [Module (RestrictedUq (RootDatum.rootLattice C) k ζ) B]
  [IsScalarTower k (RestrictedUq (RootDatum.rootLattice C) k ζ) B] [Module.Finite k B]

/-- Lemma 6 of the source, in rank one, over a field of characteristic zero and at every value
of the parameter: the first extension group of a module with a Weyl filtration by a module with
a dual Weyl filtration vanishes.  Every short exact sequence `0 → S → B → Q → 0` of modules in
which `Q` has a Weyl filtration, `S` has a dual Weyl filtration and `B` is finite-dimensional
of type 1 splits: the surjection `B → Q` has a section. -/
theorem exists_section_of_hasWeylFiltration_of_hasDualWeylFiltration
    (hB : RestrictedUq.IsTypeOne
      (Algebra.lsmul k k B : RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k B))
    (hQ : HasWeylFiltration C k ζ Q) (hS : HasDualWeylFiltration C k ζ S)
    (i : S →ₗ[RestrictedUq (RootDatum.rootLattice C) k ζ] B)
    (p : B →ₗ[RestrictedUq (RootDatum.rootLattice C) k ζ] Q)
    (hi : Function.Injective i) (hp : Function.Surjective p) (hip : Function.Exact i p) :
    ∃ s : Q →ₗ[RestrictedUq (RootDatum.rootLattice C) k ζ] B, p ∘ₗ s = LinearMap.id :=
  Tilting.exists_section_of_hasWeylFiltration_of_hasDualWeylFiltration C ζ hB hQ hS i p hi hp hip

/-- The same sequences split on the other side as well: the injection `S → B` has a
retraction. -/
theorem exists_retraction_of_hasWeylFiltration_of_hasDualWeylFiltration
    (hB : RestrictedUq.IsTypeOne
      (Algebra.lsmul k k B : RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k B))
    (hQ : HasWeylFiltration C k ζ Q) (hS : HasDualWeylFiltration C k ζ S)
    (i : S →ₗ[RestrictedUq (RootDatum.rootLattice C) k ζ] B)
    (p : B →ₗ[RestrictedUq (RootDatum.rootLattice C) k ζ] Q)
    (hi : Function.Injective i) (hp : Function.Surjective p) (hip : Function.Exact i p) :
    ∃ r : B →ₗ[RestrictedUq (RootDatum.rootLattice C) k ζ] S, r ∘ₗ i = LinearMap.id :=
  ((hip.split_tfae hi hp).out 0 1 rfl rfl).1
    (Tilting.exists_section_of_hasWeylFiltration_of_hasDualWeylFiltration C ζ hB hQ hS i p hi hp
      hip)

/-- In rank one, an extension of a tilting module by a tilting module, with finite-dimensional
middle term of type 1, is isomorphic to their direct sum. -/
theorem nonempty_linearEquiv_prod_of_isTilting
    (hB : RestrictedUq.IsTypeOne
      (Algebra.lsmul k k B : RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k B))
    (hQ : IsTilting C k ζ Q) (hS : IsTilting C k ζ S)
    (i : S →ₗ[RestrictedUq (RootDatum.rootLattice C) k ζ] B)
    (p : B →ₗ[RestrictedUq (RootDatum.rootLattice C) k ζ] Q)
    (hi : Function.Injective i) (hp : Function.Surjective p) (hip : Function.Exact i p) :
    Nonempty (B ≃ₗ[RestrictedUq (RootDatum.rootLattice C) k ζ] S × Q) := by
  obtain ⟨e, -, -⟩ := Tilting.exists_linearEquiv_prod_of_hasWeylFiltration_of_hasDualWeylFiltration
    C ζ hB hQ.1 hS.2 i p hi hp hip
  exact ⟨e⟩

end Extension

section ExtensionNonExample

variable {I : Type*} [Unique I] (C : CartanDatum I) (k : Type*) [Field k] [Algebra ℚ k]
  (ζ : kˣ) (x : I → ℤ)

/-- The hypotheses of Lemma 6 cannot be dropped.  In rank one, at a parameter with
`ζ_i ^ 2 = -1`, the Weyl module `W` of highest weight `2`, a finite-dimensional module of
type 1, has a submodule `N` such that the sequence `0 → N → W → W / N → 0` does not split;
in it `N` has no dual Weyl filtration or `W / N` has no Weyl filtration. -/
theorem exists_submodule_not_exists_section_weylModule_two (hx : x default = 2)
    (hq : ((ζ ^ C.d default : kˣ) : k) ^ 2 = -1) :
    ∃ N : Submodule (RestrictedUq (RootDatum.rootLattice C) k ζ) (WeylModule C k ζ x),
      (¬ ∃ s : (WeylModule C k ζ x ⧸ N) →ₗ[RestrictedUq (RootDatum.rootLattice C) k ζ]
        WeylModule C k ζ x, N.mkQ ∘ₗ s = LinearMap.id) ∧
      (¬ HasDualWeylFiltration C k ζ N ∨
        ¬ HasWeylFiltration C k ζ (WeylModule C k ζ x ⧸ N)) := by
  have hfin : Module.Finite k (WeylModule C k ζ x) :=
    Module.Finite.equiv (WeylModule.rankOneCoord C k ζ x 2 hx).symm
  obtain ⟨N, hN⟩ := Tilting.exists_submodule_not_exists_section_weylModule_two C k ζ x hx hq
  refine ⟨N, hN, not_and_or.1 fun h => hN ?_⟩
  exact Tilting.exists_section_of_hasWeylFiltration_of_hasDualWeylFiltration C ζ
    (isTypeOne_weylModule_of_unique C k ζ x 2 hx) h.2 h.1 N.subtype N.mkQ N.injective_subtype
    (Submodule.mkQ_surjective N) (LinearMap.exact_subtype_mkQ N)

end ExtensionNonExample

end Tilting.BasicSanity
