/-
Tests for Weyl filtrations as chains of submodules.
-/
import Canon.Tilting.WeylFiltration
import Canon.Tilting.Basic.Sanity

/-!
# Tests for Weyl filtrations as chains of submodules

At every value of the parameter: a module has a Weyl filtration in the sense of
`Tilting.HasWeylFiltration` exactly when one of its chains of submodules is a Weyl filtration;
the chain `0 ≤ W` is a Weyl filtration of a Weyl module `W` of dominant highest weight; a chain
with no step is a Weyl filtration exactly of the zero module; a Weyl filtration is an increasing
chain; the image of a Weyl filtration under an isomorphism of modules is a Weyl filtration; the
direct sum of two modules with Weyl filtrations has one.

In rank one: a module with a chain that is a Weyl filtration is finitely generated over the
ground ring; over a field, no chain of submodules of the one-dimensional module on which `K_i`
acts by `-1` is a Weyl filtration when `-1` is not a power of the parameter; the chain
`0 ≤ W ≤ W` of a Weyl module `W` is not a Weyl filtration, since its last quotient is zero; and
on a nonzero module the chain `0 ≤ 0` is not one, since it does not reach the module.
-/

namespace Tilting.WeylFiltrationSanity

open QuantumGroup

section General

variable {I : Type*} (C : CartanDatum I) (B : Type*) [CommRing B] (ζ : Bˣ)
variable {V : Type*} [AddCommGroup V] [Module (RestrictedUq (RootDatum.rootLattice C) B ζ) V]

/-- A module has a Weyl filtration, in the sense of `HasWeylFiltration`, exactly when some finite
chain of its submodules is a Weyl filtration. -/
theorem hasWeylFiltration_iff_exists_isWeylFiltration :
    HasWeylFiltration C B ζ V ↔
      ∃ (n : ℕ) (F : Fin (n + 1) → Submodule (RestrictedUq (RootDatum.rootLattice C) B ζ) V),
        IsWeylFiltration C B ζ F := by
  constructor
  · rintro ⟨n, F, h0, hn, hle, hq⟩
    exact ⟨n, F, h0, hn, hle, fun j => by
      obtain ⟨x, hx⟩ := hq j
      exact ⟨x.1, x.2, hx⟩⟩
  · rintro ⟨n, F, h0, hn, hle, hq⟩
    exact ⟨n, F, h0, hn, hle, fun j => by
      obtain ⟨x, hx, he⟩ := hq j
      exact ⟨⟨x, hx⟩, he⟩⟩

/-- The chain `0 ≤ W` is a Weyl filtration of the Weyl module `W` of a dominant highest weight:
it has one step, with quotient `W`. -/
theorem isWeylFiltration_weylModule {x : I → ℤ} (hx : C.IsDominant x) :
    IsWeylFiltration C B ζ (![⊥, ⊤] : Fin 2 →
      Submodule (RestrictedUq (RootDatum.rootLattice C) B ζ) (WeylModule C B ζ x)) := by
  refine ⟨rfl, rfl, fun j => ?_, fun j => ⟨x, hx, ?_⟩⟩
  · fin_cases j
    exact bot_le
  · fin_cases j
    obtain ⟨_, y, ⟨e⟩⟩ := (isFiltrationStep_top_iff
      (fun _ : Unit => WeylModule C B ζ x)
      (⊥ : Submodule (RestrictedUq (RootDatum.rootLattice C) B ζ) (WeylModule C B ζ x))).2
      ⟨(), ⟨Submodule.quotEquivOfEqBot ⊥ rfl⟩⟩
    exact ⟨e⟩

/-- A chain with no step is a Weyl filtration exactly of the zero module. -/
theorem isWeylFiltration_zero_iff
    (F : Fin 1 → Submodule (RestrictedUq (RootDatum.rootLattice C) B ζ) V) :
    IsWeylFiltration C B ζ F ↔ Subsingleton V := by
  constructor
  · rintro ⟨h0, hn, -, -⟩
    have h : (⊥ : Submodule (RestrictedUq (RootDatum.rootLattice C) B ζ) V) = ⊤ := by
      rw [← h0, ← hn]
      rfl
    exact (Submodule.subsingleton_iff _).1 (subsingleton_iff_bot_eq_top.1 h)
  · intro h
    exact ⟨Subsingleton.elim _ _, Subsingleton.elim _ _, fun j => j.elim0, fun j => j.elim0⟩

/-- A Weyl filtration is an increasing chain of submodules. -/
theorem monotone_of_isWeylFiltration {n : ℕ}
    {F : Fin (n + 1) → Submodule (RestrictedUq (RootDatum.rootLattice C) B ζ) V}
    (h : IsWeylFiltration C B ζ F) : Monotone F :=
  Fin.monotone_iff_le_succ.2 h.2.2.1

/-- The first and the last member of a Weyl filtration of `V` are `0` and `V`. -/
theorem isWeylFiltration_zero_last {n : ℕ}
    {F : Fin (n + 1) → Submodule (RestrictedUq (RootDatum.rootLattice C) B ζ) V}
    (h : IsWeylFiltration C B ζ F) : F 0 = ⊥ ∧ F (Fin.last n) = ⊤ :=
  ⟨h.1, h.2.1⟩

/-- The image of a Weyl filtration under an isomorphism of modules is a Weyl filtration. -/
theorem isWeylFiltration_map {V' : Type*} [AddCommGroup V']
    [Module (RestrictedUq (RootDatum.rootLattice C) B ζ) V']
    (e : V ≃ₗ[RestrictedUq (RootDatum.rootLattice C) B ζ] V') {n : ℕ}
    {F : Fin (n + 1) → Submodule (RestrictedUq (RootDatum.rootLattice C) B ζ) V}
    (h : IsWeylFiltration C B ζ F) :
    IsWeylFiltration C B ζ fun j => (F j).map e.toLinearMap := by
  obtain ⟨h0, hn, hle, hq⟩ := h
  refine ⟨by simp [h0], by simp [hn], fun j => Submodule.map_mono (hle j), fun j => ?_⟩
  obtain ⟨x, hx, ⟨g⟩⟩ := hq j
  refine ⟨x, hx, ⟨(subquotientEquiv e.toLinearMap (F j.castSucc) (F j.succ)
    ((F j.castSucc).map e.toLinearMap) ((F j.succ).map e.toLinearMap) rfl
    (fun y _ => ?_)).symm.trans g⟩⟩
  constructor
  · rintro ⟨z, hz, hzy⟩
    rwa [← e.injective hzy]
  · intro hy
    exact ⟨y, hy, rfl⟩

/-- The direct sum of two modules that have Weyl filtrations has a Weyl filtration. -/
theorem exists_isWeylFiltration_prod {V' : Type*} [AddCommGroup V']
    [Module (RestrictedUq (RootDatum.rootLattice C) B ζ) V'] {n n' : ℕ}
    {F : Fin (n + 1) → Submodule (RestrictedUq (RootDatum.rootLattice C) B ζ) V}
    {F' : Fin (n' + 1) → Submodule (RestrictedUq (RootDatum.rootLattice C) B ζ) V'}
    (h : IsWeylFiltration C B ζ F) (h' : IsWeylFiltration C B ζ F') :
    ∃ (m : ℕ) (G : Fin (m + 1) →
        Submodule (RestrictedUq (RootDatum.rootLattice C) B ζ) (V × V')),
      IsWeylFiltration C B ζ G :=
  (hasWeylFiltration_iff_exists_isWeylFiltration C B ζ).1
    (BasicSanity.hasWeylFiltration_prod C B ζ
      ((hasWeylFiltration_iff_exists_isWeylFiltration C B ζ).2 ⟨n, F, h⟩)
      ((hasWeylFiltration_iff_exists_isWeylFiltration C B ζ).2 ⟨n', F', h'⟩))

/-- On a nonzero module the chain `0 ≤ 0` is not a Weyl filtration: it does not reach the
module. -/
theorem not_isWeylFiltration_bot_bot [Nontrivial V] :
    ¬ IsWeylFiltration C B ζ (![⊥, ⊥] : Fin 2 →
      Submodule (RestrictedUq (RootDatum.rootLattice C) B ζ) V) := by
  rintro ⟨-, hn, -, -⟩
  exact bot_ne_top hn

end General

section RankOne

variable {I : Type*} [Unique I] (C : CartanDatum I) (B : Type*) [CommRing B] (ζ : Bˣ)

/-- In rank one a module with a Weyl filtration is finitely generated over the ground ring. -/
theorem finite_of_isWeylFiltration {V : Type*} [AddCommGroup V] [Module B V]
    [Module (RestrictedUq (RootDatum.rootLattice C) B ζ) V]
    [IsScalarTower B (RestrictedUq (RootDatum.rootLattice C) B ζ) V] {n : ℕ}
    {F : Fin (n + 1) → Submodule (RestrictedUq (RootDatum.rootLattice C) B ζ) V}
    (h : IsWeylFiltration C B ζ F) : Module.Finite B V :=
  BasicSanity.finite_of_hasWeylFiltration C B ζ
    ((hasWeylFiltration_iff_exists_isWeylFiltration C B ζ).2 ⟨n, F, h⟩)

end RankOne

section Field

variable {I : Type*} [Unique I] (C : CartanDatum I) (k : Type*) [Field k] (ζ : kˣ)

/-- Something without a Weyl filtration, in rank one: no chain of submodules of the
one-dimensional module on which `K_i` acts by `-1` (the module of the sign character of an
additive map `s` that is odd on the simple root) is a Weyl filtration, when `-1` is not a power
of `ζ`. -/
theorem not_isWeylFiltration_sign (hζ : ∀ m : ℤ, ((ζ ^ m : kˣ) : k) ≠ -1)
    (s : (I →₀ ℤ) →+ ℤ) (hs : Odd (s ((RootDatum.rootLattice C).root default))) :
    letI : Module (RestrictedUq (RootDatum.rootLattice C) k ζ) k :=
      Module.compHom k (RestrictedUq.signHom (RootDatum.rootLattice C) k ζ s).toRingHom
    ∀ (n : ℕ) (F : Fin (n + 1) → Submodule (RestrictedUq (RootDatum.rootLattice C) k ζ) k),
      ¬ IsWeylFiltration C k ζ F := by
  let _ : Module (RestrictedUq (RootDatum.rootLattice C) k ζ) k :=
    Module.compHom k (RestrictedUq.signHom (RootDatum.rootLattice C) k ζ s).toRingHom
  intro n F h
  exact BasicSanity.not_hasWeylFiltration_sign C k ζ hζ s hs
    ((hasWeylFiltration_iff_exists_isWeylFiltration C k ζ).2 ⟨n, F, h⟩)

/-- In rank one over a field the Weyl module of a dominant highest weight is not zero. -/
theorem nontrivial_weylModule {x : I → ℤ} (hx : C.IsDominant x) :
    Nontrivial (WeylModule C k ζ x) := by
  refine ⟨⟨WeylModule.highestWeightVector C k ζ x, 0, fun h0 => ?_⟩⟩
  have hc := WeylModule.rankOneCoord_highestWeightVector C k ζ x (x default).toNat
    (Int.toNat_of_nonneg (hx default)).symm
  rw [h0, map_zero] at hc
  have := congrFun hc 0
  simp at this

/-- The subquotients count: in rank one over a field the chain `0 ≤ W ≤ W` of a Weyl module `W`
is not a Weyl filtration, although each of its members is `0` or `W`, because the quotient of
its last step is zero and a Weyl module of dominant highest weight is not. -/
theorem not_isWeylFiltration_repeat (x : I → ℤ) :
    ¬ IsWeylFiltration C k ζ (![⊥, ⊤, ⊤] : Fin 3 →
      Submodule (RestrictedUq (RootDatum.rootLattice C) k ζ) (WeylModule C k ζ x)) := by
  rintro ⟨-, -, -, hq⟩
  obtain ⟨y, hy, ⟨e⟩⟩ := hq 1
  have : Nontrivial (WeylModule C k ζ y) := nontrivial_weylModule C k ζ hy
  obtain ⟨a, b, hab⟩ := exists_pair_ne (WeylModule C k ζ y)
  apply hab
  have hsub : ∀ c : (⊤ : Submodule (RestrictedUq (RootDatum.rootLattice C) k ζ)
      (WeylModule C k ζ x)) ⧸ (⊤ : Submodule (RestrictedUq (RootDatum.rootLattice C) k ζ)
        (WeylModule C k ζ x)).submoduleOf ⊤, c = 0 := fun c => by
    induction c using Submodule.Quotient.induction_on with
    | H c => exact (Submodule.Quotient.mk_eq_zero _).2 (by simp [Submodule.submoduleOf])
  rw [← e.apply_symm_apply a, ← e.apply_symm_apply b]
  exact congrArg e ((hsub (e.symm a)).trans (hsub (e.symm b)).symm)

end Field

end Tilting.WeylFiltrationSanity
