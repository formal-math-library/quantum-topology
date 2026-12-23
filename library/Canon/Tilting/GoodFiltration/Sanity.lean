/-
Tests for good filtrations of modules over the restricted quantum group.
-/
import Canon.Tilting.GoodFiltration
import Canon.Lemmas.Tilting.GoodFiltrationLayers
import Canon.Lemmas.Tilting.RankOneTilting
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Tests for good filtrations

The form of the source: a good filtration with a natural number `m` of steps is a chain
`0 = F 0 ≤ ⋯ ≤ F m = V` with dual Weyl quotients, and one with `⊤` steps is a chain with a member
for every natural number, with union `V` and dual Weyl quotients.

Examples, for every Cartan datum, over every commutative ring and at every value of the
parameter: a dual Weyl module with the chain `0 ≤ V`; the sum of two dual Weyl modules with the
chain `0 ≤ ∇ × 0 ≤ ∇ × ∇`; the zero module with no steps; the countable direct sum of copies of a
dual Weyl module with the chain of the finite partial sums, which has infinitely many steps.
Over a ring that is not zero, the integers included, the dual Weyl module of highest weight `0`
is not zero, so its good filtration has one step and not none.

In rank one over a field of characteristic zero the dual Weyl module of a dominant weight is the
dual of the Weyl module of that highest weight, and the modules with a good filtration of
finitely many steps are those with a dual Weyl filtration in the sense of duals of Weyl modules.
There the steps of a good filtration are strict, so the number of steps is determined by the
chain; a finite-dimensional module has no good filtration with infinitely many steps, and the
countable direct sum of copies of a dual Weyl module has none with finitely many; the Weyl module
of highest weight `2` at a parameter with `ζ_i ^ 2 = -1` has no good filtration at all, and a
chain that repeats a member before its end is not a good filtration.
-/

namespace Tilting.GoodFiltrationSanity

open QuantumGroup

section General

variable {I : Type*} (C : CartanDatum I) (B : Type*) [CommRing B] (ζ : Bˣ)
variable {V : Type*} [AddCommGroup V] [Module (RestrictedUq (RootDatum.rootLattice C) B ζ) V]

/-- A good filtration is a filtration by a sequence of submodules whose subquotients are in the
family of the dual Weyl modules of dominant highest weights. -/
theorem isGoodFiltration_iff_isSequenceFiltration (n : ℕ∞)
    (F : ℕ → Submodule (RestrictedUq (RootDatum.rootLattice C) B ζ) V) :
    IsGoodFiltration C B ζ n F ↔
      IsSequenceFiltration
        (fun x : {x : I → ℤ // C.IsDominant x} => RestrictedUq.DualWeylModule C B ζ x.1) n F := by
  constructor
  · rintro ⟨h0, hle, hsup, htop, hq⟩
    refine ⟨h0, hle, hsup, htop, fun i hi => ?_⟩
    obtain ⟨x, hx, e⟩ := hq i hi
    exact ⟨⟨x, hx⟩, e⟩
  · rintro ⟨h0, hle, hsup, htop, hq⟩
    refine ⟨h0, hle, hsup, htop, fun i hi => ?_⟩
    obtain ⟨⟨x, hx⟩, e⟩ := hq i hi
    exact ⟨x, hx, e⟩

/-- The form of the source for a chain indexed by `0, …, m`: the chain starts at `0`, ends at
the whole module, increases, and each quotient `F (i + 1) / F i` with `i < m` is a dual Weyl
module of dominant highest weight.  The members after `F m` are the whole module. -/
theorem isGoodFiltration_natCast_iff (m : ℕ)
    (F : ℕ → Submodule (RestrictedUq (RootDatum.rootLattice C) B ζ) V) :
    IsGoodFiltration C B ζ (m : ℕ∞) F ↔
      F 0 = ⊥ ∧ F m = ⊤ ∧ (∀ i, m ≤ i → F i = ⊤) ∧ (∀ i, i < m → F i ≤ F (i + 1)) ∧
        ∀ i, i < m → ∃ x : I → ℤ, C.IsDominant x ∧
          Nonempty ((F (i + 1) ⧸ (F i).submoduleOf (F (i + 1)))
            ≃ₗ[RestrictedUq (RootDatum.rootLattice C) B ζ]
              RestrictedUq.DualWeylModule C B ζ x) := by
  constructor
  · rintro ⟨h0, hle, -, htop, hq⟩
    exact ⟨h0, htop m le_rfl, fun i hi => htop i (Nat.cast_le.2 hi), fun i _ => hle i,
      fun i hi => hq i (Nat.cast_lt.2 hi)⟩
  · rintro ⟨h0, hm, htop, hle, hq⟩
    refine ⟨h0, fun i => ?_, ?_, fun i hi => htop i (Nat.cast_le.1 hi),
      fun i hi => hq i (Nat.cast_lt.1 hi)⟩
    · rcases lt_or_ge i m with hi | hi
      · exact hle i hi
      · rw [htop (i + 1) (hi.trans (Nat.le_succ i))]
        exact le_top
    · exact eq_top_iff.2 (hm.ge.trans (le_iSup F m))

/-- The form of the source for a chain indexed by all natural numbers: the chain starts at `0`,
increases, every vector lies in one of its members, and every quotient `F (i + 1) / F i` is a
dual Weyl module of dominant highest weight. -/
theorem isGoodFiltration_top_iff
    (F : ℕ → Submodule (RestrictedUq (RootDatum.rootLattice C) B ζ) V) :
    IsGoodFiltration C B ζ ⊤ F ↔
      F 0 = ⊥ ∧ (∀ i, F i ≤ F (i + 1)) ∧ (∀ v : V, ∃ i, v ∈ F i) ∧
        ∀ i, ∃ x : I → ℤ, C.IsDominant x ∧
          Nonempty ((F (i + 1) ⧸ (F i).submoduleOf (F (i + 1)))
            ≃ₗ[RestrictedUq (RootDatum.rootLattice C) B ζ]
              RestrictedUq.DualWeylModule C B ζ x) := by
  constructor
  · rintro ⟨h0, hle, hsup, -, hq⟩
    refine ⟨h0, hle, fun v => ?_, fun i => hq i (ENat.natCast_lt_top i)⟩
    have hv : v ∈ ⨆ i, F i := hsup ▸ Submodule.mem_top
    exact (Submodule.mem_iSup_of_directed F (monotone_nat_of_le_succ hle).directed_le).1 hv
  · rintro ⟨h0, hle, hmem, hq⟩
    refine ⟨h0, hle, eq_top_iff.2 fun v _ => ?_,
      fun i hi => absurd hi (not_le.2 (ENat.natCast_lt_top i)), fun i _ => hq i⟩
    obtain ⟨i, hi⟩ := hmem v
    exact Submodule.mem_iSup_of_mem i hi

/-- The members of a good filtration increase. -/
theorem monotone_of_isGoodFiltration {n : ℕ∞}
    {F : ℕ → Submodule (RestrictedUq (RootDatum.rootLattice C) B ζ) V}
    (h : IsGoodFiltration C B ζ n F) : Monotone F :=
  monotone_nat_of_le_succ h.2.1

/-- A dual Weyl module of dominant highest weight has the good filtration `0 ≤ V` with one
step. -/
theorem isGoodFiltration_dualWeylModule {x : I → ℤ} (hx : C.IsDominant x) :
    IsGoodFiltration C B ζ 1 fun i => if i = 0 then
      (⊥ : Submodule (RestrictedUq (RootDatum.rootLattice C) B ζ)
        (RestrictedUq.DualWeylModule C B ζ x))
      else ⊤ :=
  (isGoodFiltration_iff_isSequenceFiltration C B ζ 1 _).2
    (isSequenceFiltration_one
      (fun y : {y : I → ℤ // C.IsDominant y} => RestrictedUq.DualWeylModule C B ζ y.1)
      (j := ⟨x, hx⟩) (LinearEquiv.refl _ _))

/-- The sum of two dual Weyl modules `∇ x` and `∇ y` of dominant highest weights has the good
filtration `0 ≤ ∇ x × 0 ≤ ∇ x × ∇ y` with two steps. -/
theorem isGoodFiltration_prod {x y : I → ℤ} (hx : C.IsDominant x) (hy : C.IsDominant y) :
    IsGoodFiltration C B ζ 2 fun i => if i = 0 then ⊥ else if i = 1 then
      LinearMap.range (LinearMap.inl (RestrictedUq (RootDatum.rootLattice C) B ζ)
        (RestrictedUq.DualWeylModule C B ζ x) (RestrictedUq.DualWeylModule C B ζ y))
      else ⊤ := by
  refine (isGoodFiltration_iff_isSequenceFiltration C B ζ 2 _).2
    (isSequenceFiltration_two
      (fun z : {z : I → ℤ // C.IsDominant z} => RestrictedUq.DualWeylModule C B ζ z.1) _
      (j₁ := ⟨x, hx⟩) (j₂ := ⟨y, hy⟩)
      (LinearEquiv.ofInjective _ LinearMap.inl_injective).symm ?_)
  exact (Submodule.quotEquivOfEq _ _ (LinearMap.range_inl _ _ _)).trans
    ((LinearMap.snd (RestrictedUq (RootDatum.rootLattice C) B ζ)
      (RestrictedUq.DualWeylModule C B ζ x)
      (RestrictedUq.DualWeylModule C B ζ y)).quotKerEquivOfSurjective LinearMap.snd_surjective)

/-- The case of no steps: a chain is a good filtration with no steps exactly when the module is
zero. -/
theorem isGoodFiltration_zero_iff
    (F : ℕ → Submodule (RestrictedUq (RootDatum.rootLattice C) B ζ) V) :
    IsGoodFiltration C B ζ 0 F ↔ Subsingleton V := by
  rw [isGoodFiltration_iff_isSequenceFiltration]
  exact ⟨fun h => h.subsingleton_of_zero, fun _ => isSequenceFiltration_zero_of_subsingleton _ F⟩

/-- Over a commutative ring that is not zero, the integers or a finite field included, the dual
Weyl module of highest weight `0` has the good filtration `0 ≤ V` with one step, and the same
chain is not a good filtration with no steps: the module is not zero. -/
theorem isGoodFiltration_dualWeylModule_zero [Nontrivial B] :
    IsGoodFiltration C B ζ 1 (fun i => if i = 0 then
        (⊥ : Submodule (RestrictedUq (RootDatum.rootLattice C) B ζ)
          (RestrictedUq.DualWeylModule C B ζ 0))
        else ⊤) ∧
      ¬ IsGoodFiltration C B ζ 0 (fun i => if i = 0 then
        (⊥ : Submodule (RestrictedUq (RootDatum.rootLattice C) B ζ)
          (RestrictedUq.DualWeylModule C B ζ 0))
        else ⊤) := by
  refine ⟨isGoodFiltration_dualWeylModule C B ζ (fun _ => le_rfl), fun h => ?_⟩
  have := RestrictedUq.nontrivial_dualWeylModule_zero C B ζ
  exact not_subsingleton _ ((isGoodFiltration_zero_iff C B ζ _).1 h)

/-- A chain with infinitely many steps: the countable direct sum of copies of a dual Weyl module
of dominant highest weight has the good filtration whose `k`-th member consists of the families
that vanish from `k` on. -/
theorem isGoodFiltration_finsupp {x : I → ℤ} (hx : C.IsDominant x) :
    IsGoodFiltration C B ζ ⊤ fun k =>
      Finsupp.supported (RestrictedUq.DualWeylModule C B ζ x)
        (RestrictedUq (RootDatum.rootLattice C) B ζ) (Set.Iio k) :=
  (isGoodFiltration_iff_isSequenceFiltration C B ζ ⊤ _).2
    (isSequenceFiltration_supported
      (fun y : {y : I → ℤ // C.IsDominant y} => RestrictedUq.DualWeylModule C B ζ y.1) ⟨x, hx⟩)

/-- The image of a good filtration under an isomorphism of modules is a good filtration with the
same number of steps. -/
theorem isGoodFiltration_map {V' : Type*} [AddCommGroup V']
    [Module (RestrictedUq (RootDatum.rootLattice C) B ζ) V']
    (e : V ≃ₗ[RestrictedUq (RootDatum.rootLattice C) B ζ] V') {n : ℕ∞}
    {F : ℕ → Submodule (RestrictedUq (RootDatum.rootLattice C) B ζ) V}
    (h : IsGoodFiltration C B ζ n F) :
    IsGoodFiltration C B ζ n fun i =>
      (F i).map (e : V →ₗ[RestrictedUq (RootDatum.rootLattice C) B ζ] V') :=
  (isGoodFiltration_iff_isSequenceFiltration C B ζ n _).2
    (((isGoodFiltration_iff_isSequenceFiltration C B ζ n F).1 h).map e)

/-- The chain must start at `0` and exhaust the module: on a module that is not zero neither the
constant chain `0` nor the constant chain `V` is a good filtration, whatever the number of
steps. -/
theorem not_isGoodFiltration_const [Nontrivial V] (n : ℕ∞) :
    ¬ IsGoodFiltration C B ζ n
        (fun _ => (⊥ : Submodule (RestrictedUq (RootDatum.rootLattice C) B ζ) V)) ∧
      ¬ IsGoodFiltration C B ζ n
        (fun _ => (⊤ : Submodule (RestrictedUq (RootDatum.rootLattice C) B ζ) V)) := by
  constructor
  · rintro ⟨-, -, hsup, -, -⟩
    rw [iSup_const] at hsup
    exact bot_ne_top hsup
  · rintro ⟨h0, -, -, -, -⟩
    exact bot_ne_top h0.symm

end General

section RankOne

variable {I : Type*} [Unique I] (C : CartanDatum I) (k : Type*) [Field k] [Algebra ℚ k] (ζ : kˣ)
variable {V : Type*} [AddCommGroup V] [Module (RestrictedUq (RootDatum.rootLattice C) k ζ) V]

/-- In rank one over a field of characteristic zero the dual Weyl module of a dominant weight
`x` is the dual of the Weyl module of highest weight `x`, on which the restricted quantum group
acts through the antipode. -/
theorem nonempty_linearEquiv_dual_weylModule {x : I → ℤ} (hx : C.IsDominant x) :
    Nonempty (Tilting.DualWeylModule C k ζ x ≃ₗ[RestrictedUq (RootDatum.rootLattice C) k ζ]
      RestrictedUq.DualWeylModule C k ζ x) :=
  RestrictedUq.nonempty_linearEquiv_dualWeylModule_of_unique hx

/-- In rank one over a field of characteristic zero the modules with a dual Weyl filtration, a
finite chain whose quotients are duals of Weyl modules of dominant highest weights, are the
modules with a good filtration of finitely many steps. -/
theorem hasDualWeylFiltration_iff_exists_isGoodFiltration :
    HasDualWeylFiltration C k ζ V ↔
      ∃ (m : ℕ) (F : ℕ → Submodule (RestrictedUq (RootDatum.rootLattice C) k ζ) V),
        IsGoodFiltration C k ζ (m : ℕ∞) F := by
  refine (hasFiltration_iff_exists_isSequenceFiltration
    (fun x : {x : I → ℤ // C.IsDominant x} => Tilting.DualWeylModule C k ζ x.1)).trans ?_
  refine exists_congr fun m => exists_congr fun F => ⟨fun h => ?_, fun h => ?_⟩
  · exact (isGoodFiltration_iff_isSequenceFiltration C k ζ (m : ℕ∞) F).2
      (h.of_family _ fun y => ⟨y, nonempty_linearEquiv_dual_weylModule C k ζ y.2⟩)
  · refine ((isGoodFiltration_iff_isSequenceFiltration C k ζ (m : ℕ∞) F).1 h).of_family _
      fun y => ⟨y, ?_⟩
    obtain ⟨e⟩ := nonempty_linearEquiv_dual_weylModule C k ζ y.2
    exact ⟨e.symm⟩

/-- In rank one over a field of characteristic zero the dual Weyl module of a dominant highest
weight is finite-dimensional. -/
theorem finite_dualWeylModule {x : I → ℤ} (hx : C.IsDominant x) :
    Module.Finite k (RestrictedUq.DualWeylModule C k ζ x) :=
  RestrictedUq.finite_dualWeylModule_of_unique C k ζ hx

/-- In rank one over a field of characteristic zero the dual Weyl module of a dominant highest
weight is not zero. -/
theorem nontrivial_dualWeylModule {x : I → ℤ} (hx : C.IsDominant x) :
    Nontrivial (RestrictedUq.DualWeylModule C k ζ x) :=
  RestrictedUq.nontrivial_dualWeylModule_of_unique C k ζ hx

/-- In rank one over a field of characteristic zero the steps of a good filtration are
strict. -/
theorem lt_succ_of_isGoodFiltration {n : ℕ∞}
    {F : ℕ → Submodule (RestrictedUq (RootDatum.rootLattice C) k ζ) V}
    (h : IsGoodFiltration C k ζ n F) {i : ℕ} (hi : (i : ℕ∞) < n) : F i < F (i + 1) :=
  ((isGoodFiltration_iff_isSequenceFiltration C k ζ n F).1 h).lt_succ
    (fun y => nontrivial_dualWeylModule C k ζ y.2) hi

/-- In rank one over a field of characteristic zero the number of steps of a good filtration is
determined by the chain. -/
theorem isGoodFiltration_steps_unique {n n' : ℕ∞}
    {F : ℕ → Submodule (RestrictedUq (RootDatum.rootLattice C) k ζ) V}
    (h : IsGoodFiltration C k ζ n F) (h' : IsGoodFiltration C k ζ n' F) : n = n' := by
  have key : ∀ {a b : ℕ∞}, IsGoodFiltration C k ζ a F → IsGoodFiltration C k ζ b F → ¬ a < b := by
    intro a b ha hb hab
    obtain ⟨m, rfl⟩ := ENat.ne_top_iff_exists.1 hab.ne_top
    have h1 := lt_succ_of_isGoodFiltration C k ζ hb hab
    rw [ha.2.2.2.1 m le_rfl] at h1
    exact not_top_lt h1
  exact le_antisymm (not_lt.1 (key h' h)) (not_lt.1 (key h h'))

/-- In rank one over a field of characteristic zero a finite-dimensional module has no good
filtration with infinitely many steps. -/
theorem isGoodFiltration_ne_top_of_finite [Module k V]
    [IsScalarTower k (RestrictedUq (RootDatum.rootLattice C) k ζ) V] [Module.Finite k V] {n : ℕ∞}
    {F : ℕ → Submodule (RestrictedUq (RootDatum.rootLattice C) k ζ) V}
    (h : IsGoodFiltration C k ζ n F) : n ≠ ⊤ := by
  have : IsNoetherian (RestrictedUq (RootDatum.rootLattice C) k ζ) V :=
    isNoetherian_of_tower k inferInstance
  exact ((isGoodFiltration_iff_isSequenceFiltration C k ζ n F).1 h).ne_top_of_isNoetherian
    fun y => nontrivial_dualWeylModule C k ζ y.2

/-- In rank one over a field of characteristic zero the countable direct sum of copies of a dual
Weyl module of dominant highest weight has no good filtration with finitely many steps: a module
with such a filtration is finite-dimensional. -/
theorem not_isGoodFiltration_natCast_finsupp {x : I → ℤ} (hx : C.IsDominant x) (m : ℕ)
    (F : ℕ → Submodule (RestrictedUq (RootDatum.rootLattice C) k ζ)
      (ℕ →₀ RestrictedUq.DualWeylModule C k ζ x)) :
    ¬ IsGoodFiltration C k ζ (m : ℕ∞) F := by
  intro h
  have hfin : ∀ y : {y : I → ℤ // C.IsDominant y},
      Module.Finite k (RestrictedUq.DualWeylModule C k ζ y.1) :=
    fun y => finite_dualWeylModule C k ζ y.2
  have h1 : HasFiltration (RestrictedUq (RootDatum.rootLattice C) k ζ)
      (fun y : {y : I → ℤ // C.IsDominant y} => RestrictedUq.DualWeylModule C k ζ y.1)
      (ℕ →₀ RestrictedUq.DualWeylModule C k ζ x) :=
    (hasFiltration_iff_exists_isSequenceFiltration _).2
      ⟨m, F, (isGoodFiltration_iff_isSequenceFiltration C k ζ (m : ℕ∞) F).1 h⟩
  have : Module.Finite k (ℕ →₀ RestrictedUq.DualWeylModule C k ζ x) := HasFiltration.finite k h1
  exact isGoodFiltration_ne_top_of_finite C k ζ (isGoodFiltration_finsupp C k ζ hx) rfl

omit [Algebra ℚ k] in
/-- In rank one over a field the Weyl module of a dominant highest weight is finite-dimensional:
it is free of rank one more than the weight. -/
theorem finite_weylModule {x : I → ℤ} (hx : C.IsDominant x) :
    Module.Finite k (WeylModule C k ζ x) :=
  Module.Finite.equiv (WeylModule.rankOneCoord C k ζ x (x default).toNat
    (Int.toNat_of_nonneg (hx default)).symm).symm

/-- In rank one over a field of characteristic zero, at a parameter with `ζ_i ^ 2 = -1`, the
Weyl module of highest weight `2` has no good filtration, with any number of steps: it has no
dual Weyl filtration, and it is finite-dimensional. -/
theorem not_isGoodFiltration_weylModule_two (x : I → ℤ) (hx : x default = 2)
    (hq : ((ζ ^ C.d default : kˣ) : k) ^ 2 = -1) (n : ℕ∞)
    (F : ℕ → Submodule (RestrictedUq (RootDatum.rootLattice C) k ζ) (WeylModule C k ζ x)) :
    ¬ IsGoodFiltration C k ζ n F := by
  intro h
  have hdom : C.IsDominant x := fun i => by
    rw [Unique.eq_default i, hx]
    exact zero_le_two
  have := finite_weylModule C k ζ hdom
  obtain ⟨m, rfl⟩ := ENat.ne_top_iff_exists.1 (isGoodFiltration_ne_top_of_finite C k ζ h)
  exact Tilting.not_hasDualWeylFiltration_weylModule_two C k ζ x hx hq
    ((hasDualWeylFiltration_iff_exists_isGoodFiltration C k ζ).2 ⟨m, F, h⟩)

/-- The subquotients count: in rank one over a field of characteristic zero the chain
`0 ≤ V ≤ V` of a dual Weyl module `V`, taken with two steps, is not a good filtration, because
the quotient of its second step is zero. -/
theorem not_isGoodFiltration_repeat (x : I → ℤ) :
    ¬ IsGoodFiltration C k ζ 2 fun i => if i = 0 then
      (⊥ : Submodule (RestrictedUq (RootDatum.rootLattice C) k ζ)
        (RestrictedUq.DualWeylModule C k ζ x))
      else ⊤ := by
  intro h
  have h1 := lt_succ_of_isGoodFiltration C k ζ h (i := 1) (by norm_num)
  simp at h1

end RankOne

end Tilting.GoodFiltrationSanity
