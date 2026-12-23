/-
Tests for syzygy classes.
-/
import Canon.Lemmas.Links3.Cohomology.GroupOfOrderTwo
import Canon.Lemmas.FurtherProofs.UnitExt.StableIso
import Canon.Published3.Cohomology.SyzygyClass
import Canon.RingTheory.Bialgebra.ExtAlgebra.Sanity
import Mathlib.Algebra.Category.ModuleCat.Biproducts

/-!
# Tests for `Published3.IsSyzygyClass`

* In degree zero the syzygy classes are the isomorphisms, in degree one the classes of the exact
  sequences with a projective middle term of finite dimension.
* Every class of a module is the product of a syzygy class and a class of the syzygy, which is
  unique in positive degree.
* Syzygies exist over algebras of finite dimension, have finite dimension, and are determined up to
  projective summands.
* For the group of order two in characteristic two the syzygy classes in `Ext^n(k, k)` are the
  nonzero classes.
-/

noncomputable section

universe u v

open CategoryTheory Abelian Limits
open scoped ModuleCat

namespace Published3
namespace SyzygyClassSanity

section General

variable {k : Type v} [Field k] {A : Type u} [Ring A] [Algebra k A] {X Y Z : ModuleCat.{u} A}

/-- **Every class comes from a syzygy class.** If `ω` in `Ext^n(X, Y)` is a syzygy class, then every
class of degree `n + m` of `X` is the product of `ω` and a class of degree `m` of the syzygy `Y`. -/
theorem exists_comp_eq {n : ℕ} {ω : Ext X Y n} (h : IsSyzygyClass k ω) {m d : ℕ} (hd : n + m = d)
    (y : Ext X Z d) : ∃ z : Ext Y Z m, ω.comp z hd = y := by
  induction h generalizing m d with
  | iso e =>
    obtain rfl : m = d := by omega
    exact ⟨(Ext.mk₀ e.inv).comp y (zero_add _), by simp⟩
  | splice hS hω hP _ ih =>
    obtain ⟨z, hz⟩ := ih (m := m + 1) (by omega) y
    obtain ⟨w, hw⟩ := Ext.contravariant_sequence_exact₃ hS Z z
      (Ext.eq_zero_of_projective _) (add_comm 1 m)
    refine ⟨w, ?_⟩
    rw [← hz, ← hw, Ext.comp_assoc]
    omega

/-- In positive degrees the product with a syzygy class is injective: `Ext^m(Y, Z)` is
`Ext^(n+m)(X, Z)` for `m > 0`. -/
theorem eq_zero_of_comp_eq_zero {n : ℕ} {ω : Ext X Y n} (h : IsSyzygyClass k ω) {m d : ℕ}
    (hm : m ≠ 0) (hd : n + m = d) (z : Ext Y Z m) (hz : ω.comp z hd = 0) : z = 0 := by
  induction h generalizing m d with
  | iso e =>
    obtain rfl : m = d := by omega
    simpa using congrArg (fun y => (Ext.mk₀ e.inv).comp y (zero_add _)) hz
  | splice hS hω hP _ ih =>
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
    obtain ⟨w, rfl⟩ := Ext.contravariant_sequence_exact₁ hS Z z (add_comm 1 (m + 1))
      (ih (Nat.succ_ne_zero _) (by omega) _ ((Ext.comp_assoc _ _ _ _ _ (by omega)).symm.trans hz))
    rw [Ext.eq_zero_of_projective w, Ext.comp_zero]

/-- A syzygy of a module of finite dimension has finite dimension. -/
theorem finite_right {n : ℕ} {ω : Ext X Y n} (h : IsSyzygyClass k ω) [Module.Finite k X] :
    Module.Finite k Y := by
  induction h with
  | iso e => exact Module.Finite.equiv (e.toLinearEquiv.restrictScalars k)
  | @splice S hS _ _ _ _ hfin _ =>
    exact Module.Finite.of_injective (S.f.hom.restrictScalars k) hS.moduleCat_injective_f

/-- A finitely generated module over an algebra of finite dimension has finite dimension. -/
theorem finite_of_finite [Module.Finite k A] (M : ModuleCat.{u} A) [Module.Finite A M] :
    Module.Finite k M :=
  Module.Finite.trans A M

/-- Over an algebra of finite dimension every module of finite dimension has syzygies of every
degree. -/
theorem exists_isSyzygyClass [Module.Finite k A] (X : ModuleCat.{u} A) [Module.Finite k X] (n : ℕ) :
    ∃ (Y : ModuleCat.{u} A) (ω : Ext X Y n), IsSyzygyClass k ω := by
  induction n with
  | zero => exact ⟨X, _, .iso (Iso.refl X)⟩
  | succ n ih =>
    obtain ⟨Y, ω, hω⟩ := ih
    have := finite_right hω
    have : Module.Finite A Y := Module.Finite.of_restrictScalars_finite k A Y
    obtain ⟨m, f, hf⟩ := Module.Finite.exists_fin' A Y
    have hP : Projective (ModuleCat.of A (Fin m → A)) :=
      (IsProjective.iff_projective (R := A) (Fin m → A)).1 inferInstance
    have : Module.Finite A (ModuleCat.of A (Fin m → A)) :=
      inferInstanceAs (Module.Finite A (Fin m → A))
    exact ⟨_, _, .splice (LinearMap.shortExact_shortComplexKer hf) hω hP (finite_of_finite _)⟩

/-- Adding a module to the last two terms of a short exact sequence. -/
theorem shortExact_add {S : ShortComplex (ModuleCat.{u} A)} (hS : S.ShortExact)
    (P : ModuleCat.{u} A) :
    (ShortComplex.mk (S.f ≫ biprod.inl) (biprod.map S.g (𝟙 P)) (by simp)).ShortExact := by
  have := hS.mono_f
  have := hS.epi_g
  refine ShortComplex.ShortExact.mk' ?_ inferInstance inferInstance
  refine ShortComplex.exact_of_f_is_kernel _ (KernelFork.IsLimit.ofι' _ _ fun φ hφ => ?_)
  have h1 : (φ ≫ biprod.fst) ≫ S.g = 0 := by simpa using congrArg (· ≫ biprod.fst) hφ
  have h2 : φ ≫ biprod.snd = 0 := by simpa using congrArg (· ≫ biprod.snd) hφ
  refine ⟨hS.exact.lift _ h1, biprod.hom_ext _ _ ?_ ?_⟩
  · simp
  · simp [h2]

/-- A syzygy is determined up to projective summands. -/
theorem stable_unique {n : ℕ} {ω : Ext X Y n} {ω' : Ext X Z n} (h : IsSyzygyClass k ω)
    (h' : IsSyzygyClass k ω') :
    ∃ P Q : ModuleCat.{u} A, Projective P ∧ Projective Q ∧ Nonempty (Y ⊞ P ≅ Z ⊞ Q) := by
  induction h generalizing Z with
  | iso e =>
    cases h' with
    | iso e' => exact FurtherProofs.UnitExt.StableIso.of_iso (e.symm ≪≫ e')
  | splice hS hω hP _ ih =>
    cases h' with
    | splice hS' hω' hP' _ =>
      obtain ⟨P, Q, _, _, ⟨e⟩⟩ := ih hω'
      have hst := FurtherProofs.UnitExt.stableIso_of_shortExact (shortExact_add hS P)
        (shortExact_add hS' Q) e inferInstance inferInstance
      exact hst

/-- The sum of two modules of finite dimension has finite dimension. -/
theorem finite_biprod (X Y : ModuleCat.{u} A) [Module.Finite k X] [Module.Finite k Y] :
    Module.Finite k ↑(X ⊞ Y) :=
  Module.Finite.equiv ((ModuleCat.biprodIsoProd X Y).toLinearEquiv.restrictScalars k).symm

/-- In positive degree a projective summand of finite dimension can be added to a syzygy. -/
theorem add_projective {n : ℕ} {ω : Ext X Y (n + 1)} (h : IsSyzygyClass k ω) (P : ModuleCat.{u} A)
    [Projective P] [Module.Finite k P] :
    IsSyzygyClass k (ω.comp (Ext.mk₀ (biprod.inl : Y ⟶ Y ⊞ P)) (add_zero (n + 1))) := by
  cases h with
  | @splice S hS _ _ hω hP hfin =>
    have := hS.mono_f
    have := hS.epi_g
    let T := ShortComplex.mk (biprod.map S.f (𝟙 P)) (biprod.fst ≫ S.g) (by simp)
    have hT : T.ShortExact := by
      refine ShortComplex.ShortExact.mk' ?_ inferInstance inferInstance
      refine ShortComplex.exact_of_f_is_kernel _ (KernelFork.IsLimit.ofι' _ _ fun φ hφ =>
        ⟨biprod.lift (hS.exact.lift (φ ≫ biprod.fst) (by simpa using hφ)) (φ ≫ biprod.snd), ?_⟩)
      exact biprod.hom_ext _ _ (by simp [T]) (by simp [T])
    let ψ : S ⟶ T := { τ₁ := biprod.inl, τ₂ := biprod.inl, τ₃ := 𝟙 _ }
    have hψ : hS.extClass.comp (Ext.mk₀ biprod.inl) (add_zero 1) = hT.extClass :=
      (ShortComplex.ShortExact.extClass_naturality hS hT ψ).trans (Ext.mk₀_id_comp _)
    rw [Ext.comp_assoc _ _ _ _ (add_zero 1) (by omega), hψ]
    exact .splice hT hω (inferInstanceAs (Projective (S.X₂ ⊞ P))) (finite_biprod S.X₂ P)

/-- In degree `0` the syzygy classes are the isomorphisms. -/
theorem degree_zero_iff (ω : Ext X Y 0) :
    IsSyzygyClass k ω ↔ ∃ e : X ≅ Y, Ext.mk₀ e.hom = ω := by
  refine ⟨fun h => ?_, ?_⟩
  · cases h with
    | iso e => exact ⟨e, rfl⟩
  · rintro ⟨e, rfl⟩
    exact .iso e

/-- In degree `1` the syzygy classes are the classes of the exact sequences `0 → Y → P → X → 0`
with `P` projective and of finite dimension. -/
theorem degree_one_iff (ω : Ext X Y 1) :
    IsSyzygyClass k ω ↔ ∃ (P : ModuleCat.{u} A) (i : Y ⟶ P) (p : P ⟶ X) (w : i ≫ p = 0)
      (hS : (ShortComplex.mk i p w).ShortExact),
      Projective P ∧ Module.Finite k P ∧ hS.extClass = ω := by
  constructor
  · intro h
    cases h with
    | @splice S hS _ _ hω hP hfin =>
      obtain ⟨e, rfl⟩ := (degree_zero_iff _).1 hω
      have w : S.f ≫ S.g ≫ e.inv = 0 := by simp
      let ψ : ShortComplex.mk S.f (S.g ≫ e.inv) w ≅ S :=
        ShortComplex.isoMk (Iso.refl _) (Iso.refl _) e (by simp) (by simp)
      refine ⟨S.X₂, S.f, S.g ≫ e.inv, w, ShortComplex.shortExact_of_iso ψ.symm hS, hP, hfin, ?_⟩
      simpa [ψ] using ShortComplex.ShortExact.extClass_naturality
        (ShortComplex.shortExact_of_iso ψ.symm hS) hS ψ.hom
  · rintro ⟨P, i, p, w, hS, hP, hfin, rfl⟩
    simpa using IsSyzygyClass.splice (k := k) hS (.iso (Iso.refl X)) hP hfin

end General

section GroupOfOrderTwo

open Bialgebra GroupOfOrderTwo
open Bialgebra.ExtAlgebraSanity (exists_degree_one_ne_zero bijective_smul_id_trivialModule)

/-- In every degree `n` the trivial module of the group of order two is an `n`-th syzygy of
itself. -/
theorem exists_two (n : ℕ) :
    ∃ ω : Ext (trivialModule (ZMod 2) A) (trivialModule (ZMod 2) A) n, IsSyzygyClass (ZMod 2) ω := by
  obtain ⟨i, p, w, hS⟩ := exists_shortExact
  induction n with
  | zero => exact ⟨_, .iso (Iso.refl _)⟩
  | succ n ih =>
    obtain ⟨ω, hω⟩ := ih
    exact ⟨_, .splice hS hω inferInstance (finite_of_finite _)⟩

/-- **Value.** For the group of order two over the field with two elements, the syzygy classes among
the classes of `Ext^n(k, k)` are the nonzero ones. -/
theorem two_iff (n : ℕ) (ω : Ext (trivialModule (ZMod 2) A) (trivialModule (ZMod 2) A) n) :
    IsSyzygyClass (ZMod 2) ω ↔ ω ≠ 0 := by
  constructor
  · rintro h rfl
    obtain ⟨x, hx, -⟩ := exists_degree_one_ne_zero
    have h0 : x = 0 := eq_zero_of_comp_eq_zero h one_ne_zero rfl x (by simp)
    exact hx (by rw [h0, map_zero])
  · intro hω
    obtain ⟨ω', hω'⟩ := exists_two n
    obtain ⟨z, rfl⟩ := exists_comp_eq hω' (add_zero n) ω
    obtain ⟨f, rfl⟩ := (Ext.mk₀_bijective _ _).2 z
    obtain ⟨r, rfl⟩ := bijective_smul_id_trivialModule.2 f
    obtain rfl | rfl := (by decide : ∀ r : ZMod 2, r = 0 ∨ r = 1) r
    · simp at hω
    · simpa using hω'

/-- The zero class is none, in any degree. -/
theorem not_isSyzygyClass_zero (n : ℕ) : ¬ IsSyzygyClass (ZMod 2)
    (0 : Ext (trivialModule (ZMod 2) A) (trivialModule (ZMod 2) A) n) :=
  fun h => (two_iff n 0).1 h rfl

end GroupOfOrderTwo

/-- A vector space of infinite dimension is no syzygy of the space `0`. -/
theorem not_isSyzygyClass_finsupp
    (ω : Ext (ModuleCat.of ℚ PUnit.{1}) (ModuleCat.of ℚ (ℕ →₀ ℚ)) 1) : ¬ IsSyzygyClass ℚ ω := by
  intro h
  have h0 : Module.Finite ℚ (ModuleCat.of ℚ PUnit.{1}) := finite_of_finite _
  have h1 := finite_right h
  have h2 : Module.Finite ℚ (ℕ →₀ ℚ) :=
    Module.Finite.of_restrictScalars_finite ℚ ℚ (ModuleCat.of ℚ (ℕ →₀ ℚ))
  have := Module.Finite.finite_basis (Finsupp.basisSingleOne (R := ℚ) (ι := ℕ))
  exact not_finite ℕ

end SyzygyClassSanity
end Published3

end
