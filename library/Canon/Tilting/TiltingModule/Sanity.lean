/-
Tests for tilting modules over the restricted quantum group.
-/
import Canon.Tilting.TiltingModule
import Canon.Tilting.Basic
import Canon.Lemmas.Tilting.ChainFiltration
import Canon.Lemmas.Tilting.TrivialModule
import Canon.Lemmas.Tilting.RankOneTilting
import Canon.Lemmas.Tilting.DualTilting
import Canon.Lemmas.Tilting.RankOneMonoidal
import Canon.Lemmas.Tilting.RankOneSummandDual
import Canon.Lemmas.Tilting.RankOneExt
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Data.Complex.Basic
import Mathlib.Data.ZMod.Basic

/-!
# Tests for tilting modules

Over every commutative ring `B`, at every unit `ζ` and for every Cartan datum: the zero module
and the Weyl module of highest weight `0`, the trivial module, which is isomorphic to its dual,
are tilting modules, for instance over `ℚ(q)` and over `ℤ[q, q⁻¹]` at `ζ = q` and over `ℤ / 2`;
tilting modules are closed under isomorphisms, direct sums and extensions; on the dual of a Weyl
module `u` acts by the transpose of `S u`, so that `K_μ` acts by the transpose of `K_(-μ)` and
`E_i` by minus the transpose of `E_i K_i⁻¹`.  In rank one a tilting module is finitely generated
over `B`, so that an infinite direct sum of nonzero tilting modules is not one.

When `B` is an algebra over the rational numbers, the restricted quantum group is a Hopf
algebra; the dual of a Weyl module is then its dual for the antipode of the Hopf algebra, and the
tilting modules are those of `Tilting.IsTilting`: the modules with two chains
`0 = V_0 ≤ ⋯ ≤ V_n = V` of submodules, one with Weyl modules of dominant highest weights as
quotients and one with their duals.  In finite type the choice of the antipode rather than its
inverse is harmless: composition with `K_{2ρ}` carries one action on the dual to the other.

In rank one over a field of characteristic zero: the natural module is a tilting module; a
direct sum of finite-dimensional modules of type 1 is tilting exactly when both summands are; an
extension of a tilting module by a tilting module splits.  At a parameter with `ζ_i ^ 2 = -1`,
for instance at the fourth root of unity `i` of the complex numbers, the Weyl module of highest
weight `2` has a Weyl filtration and its dual has a dual Weyl filtration, but neither is a
tilting module.
-/

namespace Tilting.TiltingModuleSanity

open QuantumGroup

section AnyRing

variable {I : Type*} (C : CartanDatum I) (B : Type*) [CommRing B] (ζ : Bˣ)
variable {V : Type*} [AddCommGroup V] [Module (RestrictedUq (RootDatum.rootLattice C) B ζ) V]

/-- The zero module is a tilting module: both chains have no step. -/
theorem isTiltingModule_of_subsingleton [Subsingleton V] : IsTiltingModule C B ζ V :=
  (isTiltingModule_iff_hasFiltration C B ζ).2
    ⟨hasFiltration_of_subsingleton _, hasFiltration_of_subsingleton _⟩

/-- A module isomorphic to a tilting module is a tilting module. -/
theorem isTiltingModule_of_linearEquiv {V' : Type*} [AddCommGroup V']
    [Module (RestrictedUq (RootDatum.rootLattice C) B ζ) V']
    (e : V ≃ₗ[RestrictedUq (RootDatum.rootLattice C) B ζ] V') (h : IsTiltingModule C B ζ V) :
    IsTiltingModule C B ζ V' := by
  rw [isTiltingModule_iff_hasFiltration] at h ⊢
  exact ⟨HasFiltration.of_linearEquiv e h.1, HasFiltration.of_linearEquiv e h.2⟩

/-- The direct sum of two tilting modules is a tilting module. -/
theorem isTiltingModule_prod {V' : Type*} [AddCommGroup V']
    [Module (RestrictedUq (RootDatum.rootLattice C) B ζ) V'] (h : IsTiltingModule C B ζ V)
    (h' : IsTiltingModule C B ζ V') : IsTiltingModule C B ζ (V × V') := by
  rw [isTiltingModule_iff_hasFiltration] at h h' ⊢
  exact ⟨HasFiltration.prod h.1 h'.1, HasFiltration.prod h.2 h'.2⟩

/-- Extensions: a module with a submodule `N` such that `N` and the quotient by `N` are tilting
modules is a tilting module. -/
theorem isTiltingModule_of_submodule_quotient
    (N : Submodule (RestrictedUq (RootDatum.rootLattice C) B ζ) V) (hN : IsTiltingModule C B ζ N)
    (hQ : IsTiltingModule C B ζ (V ⧸ N)) : IsTiltingModule C B ζ V := by
  rw [isTiltingModule_iff_hasFiltration] at hN hQ ⊢
  exact ⟨HasFiltration.of_submodule_quotient N hN.1 hQ.1,
    HasFiltration.of_submodule_quotient N hN.2 hQ.2⟩

/-- Over every commutative ring, at every unit and for every Cartan datum, the Weyl module of
highest weight `0` is a tilting module: it is isomorphic to its dual. -/
theorem isTiltingModule_weylModule_zero : IsTiltingModule C B ζ (WeylModule C B ζ 0) :=
  (isTiltingModule_iff_hasFiltration C B ζ).2
    ⟨hasFiltration_apply (fun y : {y : I → ℤ // C.IsDominant y} => WeylModule C B ζ y.1)
        ⟨0, fun _ => le_rfl⟩,
      hasFiltration_of_linearEquiv_apply
        (fun y : {y : I → ℤ // C.IsDominant y} => IsTiltingModule.DualWeyl C B ζ y.1)
        (i := ⟨0, fun _ => le_rfl⟩) (weylZeroDualEquiv C B ζ)⟩

/-- The Weyl module of highest weight `0` is isomorphic to its dual, over every commutative
ring. -/
theorem nonempty_weylModule_zero_linearEquiv_dualWeyl :
    Nonempty (WeylModule C B ζ 0 ≃ₗ[RestrictedUq (RootDatum.rootLattice C) B ζ]
      IsTiltingModule.DualWeyl C B ζ 0) :=
  ⟨weylZeroDualEquiv C B ζ⟩

/-- Over every commutative ring the tilting module of highest weight `0` is the trivial module:
every `K_μ` fixes its vectors, and the divided powers `E_i^(r)` and `F_i^(r)` with `r ≠ 0` kill
them. -/
theorem isTiltingModule_weylModule_zero_trivial :
    IsTiltingModule C B ζ (WeylModule C B ζ 0) ∧
      ∀ w : WeylModule C B ζ 0,
        (∀ μ : I →₀ ℤ, RestrictedUq.K (RootDatum.rootLattice C) B ζ μ • w = w) ∧
          ∀ (i : I) (r : ℕ), r ≠ 0 →
            RestrictedUq.E (RootDatum.rootLattice C) B ζ i r • w = 0 ∧
              RestrictedUq.F (RootDatum.rootLattice C) B ζ i r • w = 0 := by
  refine ⟨isTiltingModule_weylModule_zero C B ζ, fun w => ⟨fun μ => K_smul_weylZero C B ζ μ w,
    fun i r hr => ⟨?_, ?_⟩⟩⟩
  · apply (weylZeroEquiv C B ζ).injective
    rw [weylZeroEquiv_E_smul, if_neg hr, zero_mul, map_zero]
  · apply (weylZeroEquiv C B ζ).injective
    rw [weylZeroEquiv_F_smul, if_neg hr, zero_mul, map_zero]

/-- The generic version: over the field `ℚ(q)` of rational functions, at `ζ = q`, the Weyl
module of highest weight `0` is a tilting module. -/
theorem isTiltingModule_weylModule_zero_ratFunc :
    ∃ ζ : (RatFunc ℚ)ˣ, (ζ : RatFunc ℚ) = RatFunc.X ∧
      IsTiltingModule C (RatFunc ℚ) ζ (WeylModule C (RatFunc ℚ) ζ 0) :=
  ⟨Units.mk0 RatFunc.X RatFunc.X_ne_zero, rfl, isTiltingModule_weylModule_zero C _ _⟩

/-- The integral version: over the ring `ℤ[q, q⁻¹]` of Laurent polynomials, at `ζ = q`, the
Weyl module of highest weight `0` is a tilting module. -/
theorem isTiltingModule_weylModule_zero_laurentPolynomial :
    ∃ ζ : (LaurentPolynomial ℤ)ˣ, (ζ : LaurentPolynomial ℤ) = LaurentPolynomial.T 1 ∧
      IsTiltingModule C (LaurentPolynomial ℤ) ζ (WeylModule C (LaurentPolynomial ℤ) ζ 0) :=
  ⟨⟨LaurentPolynomial.T 1, LaurentPolynomial.T (-1),
      by rw [← LaurentPolynomial.T_add, add_neg_cancel, LaurentPolynomial.T_zero],
      by rw [← LaurentPolynomial.T_add, neg_add_cancel, LaurentPolynomial.T_zero]⟩, rfl,
    isTiltingModule_weylModule_zero C _ _⟩

/-- In characteristic `2`: over `ℤ / 2`, at `ζ = 1`, the Weyl module of highest weight `0` is a
tilting module. -/
theorem isTiltingModule_weylModule_zero_zmod_two :
    IsTiltingModule C (ZMod 2) 1 (WeylModule C (ZMod 2) 1 0) :=
  isTiltingModule_weylModule_zero C _ _

variable (x : I → ℤ)

/-- The action on the dual of a Weyl module, through the module structure of the Weyl module:
an element `u` of the restricted quantum group sends `φ` to `w ↦ φ (S u • w)`, for the antipode
`S` of the restricted quantum group. -/
theorem dualWeyl_smul_apply (u : RestrictedUq (RootDatum.rootLattice C) B ζ)
    (φ : IsTiltingModule.DualWeyl C B ζ x) (w : WeylModule C B ζ x) :
    (u • φ) w =
      φ ((RestrictedUq.antipodeHom (RootDatum.rootLattice C) B ζ u).unop • w) :=
  IsTiltingModule.DualWeyl.smul_apply C B ζ x u φ w

/-- The action on the dual of a Weyl module: `K_μ` acts by the transpose of `K_(-μ)`. -/
theorem dualWeyl_K_smul_apply (μ : I →₀ ℤ) (φ : IsTiltingModule.DualWeyl C B ζ x)
    (w : WeylModule C B ζ x) :
    (RestrictedUq.K (RootDatum.rootLattice C) B ζ μ • φ) w =
      φ (RestrictedUq.K (RootDatum.rootLattice C) B ζ (-μ) • w) := by
  rw [IsTiltingModule.DualWeyl.smul_apply, RestrictedUq.antipodeHom_K, MulOpposite.unop_op]

/-- The action on the dual of a Weyl module: `E_i` acts by minus the transpose of
`E_i K_i⁻¹`, the antipode of `E_i`; with the inverse of the antipode it would be
`K_i⁻¹ E_i`. -/
theorem dualWeyl_E_smul_apply (i : I) (φ : IsTiltingModule.DualWeyl C B ζ x)
    (w : WeylModule C B ζ x) :
    (RestrictedUq.E (RootDatum.rootLattice C) B ζ i 1 • φ) w =
      -φ (RestrictedUq.E (RootDatum.rootLattice C) B ζ i 1 •
        RestrictedUq.K (RootDatum.rootLattice C) B ζ (-(RootDatum.rootLattice C).root i) •
          w) := by
  rw [IsTiltingModule.DualWeyl.smul_apply, RestrictedUq.antipodeHom_E, MulOpposite.unop_op,
    Nat.sub_self, mul_zero, pow_zero, mul_one, pow_one, pow_one, smul_assoc, neg_smul, one_smul]
  exact (map_neg (show Module.Dual B (WeylModule C B ζ x) from φ) _).trans
    (congrArg (fun v => -φ v) (smul_smul _ _ w).symm)

/-- The action on the dual of a Weyl module: `F_i` acts by minus the transpose of `K_i F_i`,
the antipode of `F_i`. -/
theorem dualWeyl_F_smul_apply (i : I) (φ : IsTiltingModule.DualWeyl C B ζ x)
    (w : WeylModule C B ζ x) :
    (RestrictedUq.F (RootDatum.rootLattice C) B ζ i 1 • φ) w =
      -φ (RestrictedUq.K (RootDatum.rootLattice C) B ζ ((RootDatum.rootLattice C).root i) •
        RestrictedUq.F (RootDatum.rootLattice C) B ζ i 1 • w) := by
  rw [IsTiltingModule.DualWeyl.smul_apply, RestrictedUq.antipodeHom_F, MulOpposite.unop_op,
    Nat.sub_self, mul_zero, pow_zero, mul_one, pow_one, pow_one, smul_assoc, neg_smul, one_smul]
  exact (map_neg (show Module.Dual B (WeylModule C B ζ x) from φ) _).trans
    (congrArg (fun v => -φ v) (smul_smul _ _ w).symm)

end AnyRing

section Rational

variable {I : Type*} (C : CartanDatum I) (B : Type*) [CommRing B] [Algebra ℚ B] (ζ : Bˣ)
variable {V : Type*} [AddCommGroup V] [Module (RestrictedUq (RootDatum.rootLattice C) B ζ) V]

/-- Over an algebra over the rational numbers, where the restricted quantum group is a Hopf
algebra, the dual of a Weyl module is its dual as a module over the Hopf algebra: `u` sends `φ`
to `w ↦ φ (S u • w)` for the antipode `S` of the Hopf algebra. -/
theorem dualWeyl_smul_apply_antipode (x : I → ℤ)
    (u : RestrictedUq (RootDatum.rootLattice C) B ζ) (φ : IsTiltingModule.DualWeyl C B ζ x)
    (w : WeylModule C B ζ x) : (u • φ) w = φ (HopfAlgebra.antipode B u • w) := by
  rw [IsTiltingModule.DualWeyl.smul_apply, RestrictedUq.antipodeHom_eq_antipode,
    MulOpposite.unop_op]

/-- Over an algebra over the rational numbers the tilting modules are the modules that have a
Weyl filtration and a dual Weyl filtration, the tilting modules of `Tilting.IsTilting`. -/
theorem isTiltingModule_iff_isTilting : IsTiltingModule C B ζ V ↔ IsTilting C B ζ V :=
  _root_.Tilting.isTiltingModule_iff_isTilting C B ζ

/-- The form of the source: there are two chains of submodules `0 = F 0 ≤ F 1 ≤ ⋯ ≤ F n = V`,
of lengths that may differ; in the first every quotient `F (j + 1) / F j` is a Weyl module of
dominant highest weight, and in the second every quotient is the dual of such a Weyl module. -/
theorem isTiltingModule_iff_exists_chains :
    IsTiltingModule C B ζ V ↔
      (∃ (n : ℕ) (F : Fin (n + 1) → Submodule (RestrictedUq (RootDatum.rootLattice C) B ζ) V),
        F 0 = ⊥ ∧ F (Fin.last n) = ⊤ ∧ (∀ j : Fin n, F j.castSucc ≤ F j.succ) ∧
          ∀ j : Fin n, ∃ x : I → ℤ, C.IsDominant x ∧
            Nonempty ((F j.succ ⧸ (F j.castSucc).submoduleOf (F j.succ))
              ≃ₗ[RestrictedUq (RootDatum.rootLattice C) B ζ] WeylModule C B ζ x)) ∧
        ∃ (n : ℕ) (F : Fin (n + 1) → Submodule (RestrictedUq (RootDatum.rootLattice C) B ζ) V),
          F 0 = ⊥ ∧ F (Fin.last n) = ⊤ ∧ (∀ j : Fin n, F j.castSucc ≤ F j.succ) ∧
            ∀ j : Fin n, ∃ x : I → ℤ, C.IsDominant x ∧
              Nonempty ((F j.succ ⧸ (F j.castSucc).submoduleOf (F j.succ))
                ≃ₗ[RestrictedUq (RootDatum.rootLattice C) B ζ] DualWeylModule C B ζ x) := by
  rw [isTiltingModule_iff_isTilting]
  refine and_congr (hasWeylFiltration_iff_exists_chain C B ζ) ?_
  constructor
  · rintro ⟨n, F, h0, hn, hle, hq⟩
    exact ⟨n, F, h0, hn, hle, fun j => by
      obtain ⟨x, hx⟩ := hq j
      exact ⟨x.1, x.2, hx⟩⟩
  · rintro ⟨n, F, h0, hn, hle, hq⟩
    exact ⟨n, F, h0, hn, hle, fun j => by
      obtain ⟨x, hx, he⟩ := hq j
      exact ⟨⟨x, hx⟩, he⟩⟩

/-- Over an algebra over the rational numbers the Weyl module of highest weight `0`, a tilting
module, is the trivial module: the restricted quantum group acts on it through the counit. -/
theorem isTiltingModule_weylModule_zero_counit :
    IsTiltingModule C B ζ (WeylModule C B ζ 0) ∧
      ∀ (a : RestrictedUq (RootDatum.rootLattice C) B ζ) (w : WeylModule C B ζ 0),
        a • w = Coalgebra.counit (R := B) a • w :=
  ⟨isTiltingModule_weylModule_zero C B ζ, fun a w => action_weylZero_apply C B ζ a w⟩

end Rational

section Harmless

variable {I : Type*} [Fintype I] (C : CartanDatum I) (B : Type*) [CommRing B] [Algebra ℚ B]
  (ζ : Bˣ)

/-- The choice of the antipode `S` rather than its inverse is harmless.  For a Cartan datum of
finite type, over an algebra over the rational numbers, let `T` invert `S`, in the sense that
`S (T u) = u` for every `u`, so that `u` acts on the dual through `S⁻¹` by `φ ↦ φ ∘ T u`.  The
bijection `φ ↦ φ ∘ K_{2ρ}` of the linear maps on a Weyl module, for the sum `2ρ` of the positive
roots, carries the action through `S` to the action through `T`:
`(u • φ) (K_{2ρ} • w) = φ (K_{2ρ} • T u • w)`. -/
theorem dualWeyl_smul_apply_K_twoRho (hC : C.IsFiniteType) (x : I → ℤ)
    (T : RestrictedUq (RootDatum.rootLattice C) B ζ → RestrictedUq (RootDatum.rootLattice C) B ζ)
    (hT : ∀ u, HopfAlgebra.antipode B (T u) = u)
    (u : RestrictedUq (RootDatum.rootLattice C) B ζ) (φ : IsTiltingModule.DualWeyl C B ζ x)
    (w : WeylModule C B ζ x) :
    (u • φ) (RestrictedUq.K (RootDatum.rootLattice C) B ζ C.twoRho • w) =
      φ (RestrictedUq.K (RootDatum.rootLattice C) B ζ C.twoRho • T u • w) := by
  have hS : HopfAlgebra.antipode B u =
      RestrictedUq.K (RootDatum.rootLattice C) B ζ C.twoRho * T u *
        RestrictedUq.K (RootDatum.rootLattice C) B ζ (-C.twoRho) := by
    conv_lhs => rw [← hT u]
    exact RestrictedUq.antipode_antipode_eq_conj (RootDatum.rootLattice C) B ζ C.twoRho
      (RestrictedUq.pairing_twoRho C hC) (T u)
  have key : HopfAlgebra.antipode B u * RestrictedUq.K (RootDatum.rootLattice C) B ζ C.twoRho =
      RestrictedUq.K (RootDatum.rootLattice C) B ζ C.twoRho * T u := by
    rw [hS, mul_assoc, RestrictedUq.K_mul_K, neg_add_cancel, RestrictedUq.K_zero, mul_one]
  rw [dualWeyl_smul_apply_antipode, smul_smul, key, ← smul_smul]

end Harmless

section RankOneAnyRing

variable {I : Type*} [Unique I] (C : CartanDatum I) (B : Type*) [CommRing B] (ζ : Bˣ)

/-- In rank one a tilting module is finitely generated over the base ring: the Weyl module of
highest weight `n` is free of rank `n + 1`. -/
theorem finite_of_isTiltingModule {V : Type*} [AddCommGroup V] [Module B V]
    [Module (RestrictedUq (RootDatum.rootLattice C) B ζ) V]
    [IsScalarTower B (RestrictedUq (RootDatum.rootLattice C) B ζ) V]
    (h : IsTiltingModule C B ζ V) : Module.Finite B V := by
  have : ∀ y : {y : I → ℤ // C.IsDominant y}, Module.Finite B (WeylModule C B ζ y.1) :=
    fun y => Module.Finite.equiv
      (WeylModule.rankOneCoord C B ζ y.1 (y.1 default).toNat
        (Int.toNat_of_nonneg (y.2 default)).symm).symm
  exact HasFiltration.finite B ((isTiltingModule_iff_hasFiltration C B ζ).1 h).1

/-- In rank one, over a commutative ring that is not zero, the direct sum of infinitely many
copies of the Weyl module of highest weight `0`, a tilting module, is not a tilting module. -/
theorem not_isTiltingModule_finsupp_weylModule_zero [Nontrivial B] :
    ¬ IsTiltingModule C B ζ (ℕ →₀ WeylModule C B ζ 0) := by
  intro h
  have hfin : Module.Finite B (ℕ →₀ WeylModule C B ζ 0) := finite_of_isTiltingModule C B ζ h
  have hfin' : Module.Finite B (ℕ →₀ B) :=
    Module.Finite.equiv (Finsupp.mapRange.linearEquiv (weylZeroEquiv C B ζ))
  have hlt := Module.rank_lt_aleph0 B (ℕ →₀ B)
  rw [rank_finsupp_self, Cardinal.mk_nat, Cardinal.lift_aleph0] at hlt
  exact lt_irrefl _ hlt

end RankOneAnyRing

section RankOne

variable {I : Type*} [Unique I] (C : CartanDatum I) (k : Type*) [Field k] [Algebra ℚ k]
  (ζ : kˣ) (x : I → ℤ)

/-- In rank one the natural module, the Weyl module of highest weight `1`, is a tilting module
at every value of the parameter. -/
theorem isTiltingModule_natural (hx : x default = 1) :
    IsTiltingModule C k ζ (WeylModule C k ζ x) :=
  (isTiltingModule_iff_isTilting C k ζ).2 (isTilting_natural C k ζ x hx)

/-- In rank one, at a parameter with `ζ_i ^ 2 = -1`, the Weyl module of highest weight `2` is
not a tilting module, although the chain `0 ≤ W` is a Weyl filtration of it: a Weyl filtration
alone does not make a module tilting. -/
theorem not_isTiltingModule_weylModule_two (hx : x default = 2)
    (hq : ((ζ ^ C.d default : kˣ) : k) ^ 2 = -1) :
    (∃ (n : ℕ)
        (F : Fin (n + 1) → Submodule (RestrictedUq (RootDatum.rootLattice C) k ζ)
          (WeylModule C k ζ x)), IsWeylFiltration C k ζ F) ∧
      ¬ IsTiltingModule C k ζ (WeylModule C k ζ x) :=
  ⟨(hasWeylFiltration_iff_exists_chain C k ζ).1 (hasWeylFiltration_weylModule C k ζ
      (fun i => by rw [Unique.eq_default i, hx]; exact zero_le_two)),
    fun h => not_isTilting_weylModule_two C k ζ x hx hq
      ((isTiltingModule_iff_isTilting C k ζ).1 h)⟩

/-- In rank one, at a parameter with `ζ_i ^ 2 = -1`, the dual of the Weyl module of highest
weight `2` is not a tilting module: it has no Weyl filtration. -/
theorem not_isTiltingModule_dualWeyl_two (hx : x default = 2)
    (hq : ((ζ ^ C.d default : kˣ) : k) ^ 2 = -1) :
    ¬ IsTiltingModule C k ζ (IsTiltingModule.DualWeyl C k ζ x) := by
  intro h
  have h' : IsTilting C k ζ (DualWeylModule C k ζ x) :=
    (isTiltingModule_iff_isTilting C k ζ).1 (isTiltingModule_of_linearEquiv C k ζ
      (IsTiltingModule.DualWeyl.equivDualWeylModule C k ζ x) h)
  have hfin : Module.Finite k (WeylModule C k ζ x) :=
    Module.Finite.equiv (WeylModule.rankOneCoord C k ζ x 2 hx).symm
  exact not_hasDualWeylFiltration_weylModule_two C k ζ x hx hq
    ((hasDualWeylFiltration_iff_hasWeylFiltration_dualRep C ζ (WeylModule.action C k ζ x)
      (isFiniteType_of_unique C)).2 h'.1)

/-- The same at the fourth root of unity `i` of the complex numbers, for a Cartan datum of rank
one with symmetrizer `1`: the Weyl module of highest weight `2` is not a tilting module. -/
theorem not_isTiltingModule_weylModule_two_complex {J : Type*} [Unique J] (D : CartanDatum J)
    (hd : D.d default = 1) (y : J → ℤ) (hy : y default = 2) :
    ¬ IsTiltingModule D ℂ (Units.mk0 Complex.I Complex.I_ne_zero)
      (WeylModule D ℂ (Units.mk0 Complex.I Complex.I_ne_zero) y) := by
  have hq : (((Units.mk0 Complex.I Complex.I_ne_zero) ^ D.d default : ℂˣ) : ℂ) ^ 2 = -1 := by
    rw [hd, pow_one, Units.val_mk0, Complex.I_sq]
  exact (not_isTiltingModule_weylModule_two D ℂ _ y hy hq).2

end RankOne

section Summand

universe u

variable {I : Type*} [Unique I] (C : CartanDatum I) {k : Type*} [Field k] [Algebra ℚ k] (ζ : kˣ)
variable {V V' : Type u} [AddCommGroup V] [Module k V]
  [Module (RestrictedUq (RootDatum.rootLattice C) k ζ) V]
  [IsScalarTower k (RestrictedUq (RootDatum.rootLattice C) k ζ) V] [Module.Finite k V]
  [AddCommGroup V'] [Module k V'] [Module (RestrictedUq (RootDatum.rootLattice C) k ζ) V']
  [IsScalarTower k (RestrictedUq (RootDatum.rootLattice C) k ζ) V'] [Module.Finite k V']

/-- Direct summands, in rank one over a field of characteristic zero: the direct sum of two
finite-dimensional modules of type 1 is a tilting module if and only if both summands are
tilting modules. -/
theorem isTiltingModule_prod_iff
    (hV : RestrictedUq.IsTypeOne
      (Algebra.lsmul k k V : RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k V))
    (hV' : RestrictedUq.IsTypeOne
      (Algebra.lsmul k k V' : RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k V')) :
    IsTiltingModule C k ζ (V × V') ↔ IsTiltingModule C k ζ V ∧ IsTiltingModule C k ζ V' := by
  simp only [isTiltingModule_iff_isTilting]
  exact isTilting_prod_iff_of_isTypeOne C ζ hV hV'

end Summand

section Extension

variable {I : Type*} [Unique I] (C : CartanDatum I) {k : Type*} [Field k] [Algebra ℚ k]
  (ζ : kˣ)
variable {Q S M : Type*} [AddCommGroup Q]
  [Module (RestrictedUq (RootDatum.rootLattice C) k ζ) Q] [AddCommGroup S]
  [Module (RestrictedUq (RootDatum.rootLattice C) k ζ) S]
  [AddCommGroup M] [Module k M] [Module (RestrictedUq (RootDatum.rootLattice C) k ζ) M]
  [IsScalarTower k (RestrictedUq (RootDatum.rootLattice C) k ζ) M] [Module.Finite k M]

/-- In rank one, an extension of a tilting module by a tilting module, with finite-dimensional
middle term of type 1, is isomorphic to their direct sum: extensions between tilting modules
split. -/
theorem nonempty_linearEquiv_prod_of_isTiltingModule
    (hM : RestrictedUq.IsTypeOne
      (Algebra.lsmul k k M : RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k M))
    (hQ : IsTiltingModule C k ζ Q) (hS : IsTiltingModule C k ζ S)
    (i : S →ₗ[RestrictedUq (RootDatum.rootLattice C) k ζ] M)
    (p : M →ₗ[RestrictedUq (RootDatum.rootLattice C) k ζ] Q)
    (hi : Function.Injective i) (hp : Function.Surjective p) (hip : Function.Exact i p) :
    Nonempty (M ≃ₗ[RestrictedUq (RootDatum.rootLattice C) k ζ] S × Q) := by
  rw [isTiltingModule_iff_isTilting] at hQ hS
  obtain ⟨e, -, -⟩ := exists_linearEquiv_prod_of_hasWeylFiltration_of_hasDualWeylFiltration
    C ζ hM hQ.1 hS.2 i p hi hp hip
  exact ⟨e⟩

end Extension

end Tilting.TiltingModuleSanity
