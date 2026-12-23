/-
Tests for Carlson's modules.
-/
import Canon.Published3.Cohomology.CarlsonModule
import Canon.Published3.Cohomology.CarlsonModule.Witnesses.KernelModule

/-!
# Tests for `Published3.IsCarlsonModule`

* Over a bialgebra of finite dimension every class has a Carlson module, unique up to isomorphism.
* If a surjective map out of another syzygy represents the class, then its kernel is the sum of the
  Carlson module and a projective module.
* If the Carlson module of `ψ` is projective, then the product with `ψ` is bijective in degrees at
  least two.
* For the group of order two in characteristic two, the Carlson module is `0` for the nonzero
  classes, and has dimension two for the class `0`.
-/

noncomputable section

universe u

open CategoryTheory Abelian Limits Bialgebra
open scoped ModuleCat

namespace Published3
namespace CarlsonModuleSanity

open SyzygyClassSanity MinimalSyzygy KernelModule

section General

variable {k H : Type u} [Field k] [Ring H] [Bialgebra k H] {L L' Y : ModuleCat.{u} H} {n : ℕ}
  {ψ : Ext (trivialModule k H) (trivialModule k H) n}

/-- The exact sequence `0 → L → Ωⁿ k → k → 0` of the Carlson module of a nonzero class. -/
theorem exists_shortExact (h : IsCarlsonModule ψ L) (hψ : ψ ≠ 0) :
    ∃ (Ω : ModuleCat.{u} H) (ω : Ext (trivialModule k H) Ω n) (i : L ⟶ Ω)
      (f : Ω ⟶ trivialModule k H) (w : i ≫ f = 0),
      IsSyzygyClass k ω ∧ (ShortComplex.mk i f w).ShortExact ∧
        ω.comp (Ext.mk₀ f) (add_zero n) = ψ := by
  obtain ⟨Ω, ω, f, -, -, hω, hf, ⟨-, ⟨e⟩⟩ | h⟩ := h
  · have : Epi f := epi_of_nonzero_to_simple fun h => hψ (by rw [← hf, h]; simp)
    exact ⟨Ω n, ω, _, f, _, hω, SyzygySanity.shortExact_of_iso_kernel f e, hf⟩
  · exact absurd h.1 hψ

/-- An inclusion of a summand between isomorphic modules of finite dimension is an isomorphism. -/
theorem isIso_of_comp_eq_id {M N : ModuleCat.{u} H} [Module.Finite k N] (e : M ≅ N) {s : M ⟶ N}
    {g : N ⟶ M} (h : s ≫ g = 𝟙 M) : IsIso s := by
  have : Mono s := mono_of_mono_fac h
  have h1 : Function.Injective ((e.inv ≫ s).hom.restrictScalars k) :=
    (ModuleCat.mono_iff_injective (e.inv ≫ s)).1 inferInstance
  have h2 : Epi (e.inv ≫ s) :=
    (ModuleCat.epi_iff_surjective _).2 (LinearMap.injective_iff_surjective.1 h1)
  have := epi_of_epi e.inv s
  exact isIso_of_mono_of_epi s

/-- **Uniqueness.**  The Carlson module of a class is unique up to isomorphism. -/
theorem nonempty_iso [Module.Finite k H] (h : IsCarlsonModule ψ L) (h' : IsCarlsonModule ψ L') :
    Nonempty (L ≅ L') := by
  obtain ⟨Ω, ω, f, h₀, hΩ, hω, hf, h⟩ := h
  obtain ⟨Ω', ω', f', h₀', hΩ', hω', hf', h'⟩ := h'
  have key : ∀ i, Nonempty (Ω i ≅ Ω' i) := fun i => by
    induction i with
    | zero => exact ⟨eqToIso (h₀.trans h₀'.symm)⟩
    | succ i ih =>
      obtain ⟨e⟩ := ih
      exact SyzygySanity.nonempty_iso (SyzygySanity.of_iso_left (hΩ i) e) (hΩ' i)
  obtain ⟨e⟩ := key n
  obtain ⟨e₁⟩ := key 1
  rcases h with ⟨hψ, ⟨i⟩⟩ | ⟨hψ, ⟨i⟩⟩
  · obtain ⟨i'⟩ := (h'.resolve_right fun h => hψ h.1).2
    obtain ⟨μ, hμ, hs, hV⟩ := exists_minimal (k := k) h₀ hΩ n
    have := finite_right hω
    have := finite_right hω'
    obtain ⟨s, g, hsg, -, rfl⟩ := hs hω
    obtain ⟨s', g', hsg', -, rfl⟩ := hs hω'
    have := isIso_of_comp_eq_id (k := k) (Iso.refl _) hsg
    have := isIso_of_comp_eq_id (k := k) e hsg'
    have h1 : s ≫ f = s' ≫ f' := by
      rw [← sub_eq_zero]
      refine hV _ ?_
      rw [Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀] at hf hf'
      rw [sub_eq_add_neg, Ext.mk₀_add, Ext.mk₀_neg, Ext.comp_add, Ext.comp_neg, hf, hf',
        add_neg_cancel]
    exact ⟨i ≪≫ (kernelIsIsoComp s f).symm ≪≫ kernelIsoOfEq h1 ≪≫ kernelIsIsoComp s' f' ≪≫ i'.symm⟩
  · obtain ⟨i'⟩ := (h'.resolve_left fun h => h.1 hψ).2
    exact ⟨i ≪≫ biprod.mapIso e e₁ ≪≫ i'.symm⟩

/-- Over a bialgebra of finite dimension every class has a Carlson module, the class `0` too. -/
theorem exists_isCarlsonModule [Module.Finite k H]
    (ψ : Ext (trivialModule k H) (trivialModule k H) n) :
    ∃ L : ModuleCat.{u} H, IsCarlsonModule ψ L := by
  obtain ⟨Ω, h₀, hΩ⟩ := exists_syzygies (k := k) (trivialModule k H)
  obtain ⟨μ, hμ, -⟩ := exists_minimal (k := k) h₀ hΩ n
  obtain ⟨z, hz⟩ := exists_comp_eq hμ (add_zero n) ψ
  obtain ⟨f, rfl⟩ := (Ext.mk₀_bijective _ _).2 z
  by_cases hψ : ψ = 0
  · exact ⟨_, Ω, μ, f, h₀, hΩ, hμ, hz, .inr ⟨hψ, ⟨Iso.refl _⟩⟩⟩
  · exact ⟨_, Ω, μ, f, h₀, hΩ, hμ, hz, .inl ⟨hψ, ⟨Iso.refl _⟩⟩⟩

/-- **Other syzygies.**  A class of positive degree is also represented by surjective maps `Y → k`
out of syzygies `Y` that are not minimal.  Their kernels are the sums of the Carlson module and a
projective module. -/
theorem exists_kernel_iff [Module.Finite k H]
    {ψ : Ext (trivialModule k H) (trivialModule k H) (n + 1)} :
    (∃ (Y : ModuleCat.{u} H) (ω : Ext (trivialModule k H) Y (n + 1)) (f : Y ⟶ trivialModule k H),
      IsSyzygyClass k ω ∧ Epi f ∧ ω.comp (Ext.mk₀ f) (add_zero _) = ψ ∧ Nonempty (L ≅ kernel f)) ↔
    ∃ L' Q : ModuleCat.{u} H, IsCarlsonModule ψ L' ∧ Projective Q ∧ Module.Finite k Q ∧
      Nonempty (L ≅ L' ⊞ Q) :=
  KernelModule.exists_kernel_iff

/-- **Periodicity.**  If the Carlson module of `ψ` is projective, then the product with `ψ` is
bijective on the cohomology in degrees at least two. -/
theorem bijective_comp [Projective L] (h : IsCarlsonModule ψ L) {m d : ℕ} (hm : 2 ≤ m)
    (hd : n + m = d) :
    Function.Bijective fun z : Ext (trivialModule k H) Y m => ψ.comp z hd := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hm
  by_cases hψ : ψ = 0
  · -- the first syzygy is projective, so there is no cohomology in these degrees
    obtain ⟨Ω, ω, f, h₀, hΩ, -, -, h | ⟨-, ⟨e⟩⟩⟩ := h
    · exact absurd hψ h.1
    have h1 : Projective (Ω 1) := Retract.projective (Y := L)
      ⟨biprod.inr ≫ e.inv, e.hom ≫ biprod.snd, by simp⟩
    obtain ⟨P, i, p, w, hp, hT⟩ := SyzygySanity.isSyzygy_iff_shortExact.1 (h₀ ▸ hΩ 0)
    have := hp.1
    have h2 (j : ℕ) (x : Ext (trivialModule k H) Y (j + 2)) : x = 0 := by
      obtain ⟨z, rfl⟩ := Ext.contravariant_sequence_exact₃ hT Y x (Ext.eq_zero_of_projective _)
        (add_comm 1 (j + 1))
      rw [Ext.eq_zero_of_projective z, Ext.comp_zero]
    obtain ⟨j, rfl⟩ : ∃ j, d = j + 2 := ⟨n + m, by omega⟩
    exact ⟨fun x y _ => (h2 m x).trans (h2 m y).symm, fun y => ⟨0, (h2 j _).trans (h2 j y).symm⟩⟩
  obtain ⟨Ω, ω, i, f, w, hω, hS, rfl⟩ := exists_shortExact h hψ
  have hassoc : ∀ z : Ext (trivialModule k H) Y (m + 2),
      (ω.comp (Ext.mk₀ f) (add_zero n)).comp z hd = ω.comp ((Ext.mk₀ f).comp z (zero_add _)) hd :=
    fun z => Ext.comp_assoc _ _ _ _ _ (by omega)
  constructor
  · refine (injective_iff_map_eq_zero (Ext.bilinearComp _ _ _ _ _ _ hd
      (ω.comp (Ext.mk₀ f) (add_zero n)))).2 fun z hz => ?_
    obtain ⟨w, rfl⟩ := Ext.contravariant_sequence_exact₃ hS Y z
      (eq_zero_of_comp_eq_zero hω (by omega) hd _ ((hassoc z).symm.trans hz)) (add_comm 1 (m + 1))
    rw [Ext.eq_zero_of_projective (P := L) w, Ext.comp_zero]
  · intro y
    obtain ⟨z, rfl⟩ := exists_comp_eq hω hd y
    obtain ⟨z', rfl⟩ := Ext.contravariant_sequence_exact₂ hS Y z
      (Ext.eq_zero_of_projective (P := L) _)
    exact ⟨z', hassoc z'⟩

end General

section GroupOfOrderTwo

open GroupOfOrderTwo

variable {n : ℕ} {ψ : Ext (trivialModule (ZMod 2) A) (trivialModule (ZMod 2) A) n}
  {L : ModuleCat.{0} A}

/-- **Value.**  For the group of order two in characteristic two, `0` is the Carlson module of the
nonzero classes. -/
theorem punit_of_ne_zero (hψ : ψ ≠ 0) : IsCarlsonModule ψ (ModuleCat.of A PUnit) :=
  ⟨fun _ => trivialModule (ZMod 2) A, ψ, 𝟙 _, rfl, fun _ => SyzygySanity.isSyzygy_trivialModule,
    (SyzygyClassSanity.two_iff n ψ).2 hψ, by simp,
    .inl ⟨hψ, ⟨(ModuleCat.isZero_of_subsingleton _).iso (isZero_kernel_of_mono _)⟩⟩⟩

/-- **Value.**  The Carlson module of the class `0` is the sum of two trivial modules. -/
theorem zero_biprod (n : ℕ) :
    IsCarlsonModule (0 : Ext (trivialModule (ZMod 2) A) (trivialModule (ZMod 2) A) n)
      (trivialModule (ZMod 2) A ⊞ trivialModule (ZMod 2) A) := by
  obtain ⟨ω, hω⟩ := exists_two n
  exact ⟨fun _ => trivialModule (ZMod 2) A, ω, 0, rfl, fun _ => SyzygySanity.isSyzygy_trivialModule,
    hω, by simp, .inr ⟨rfl, ⟨Iso.refl _⟩⟩⟩

/-- So the Carlson module of a nonzero class has dimension zero, that of the class `0` has dimension
two. -/
theorem finrank_eq (h : IsCarlsonModule ψ L) :
    (ψ ≠ 0 → Module.finrank (ZMod 2) L = 0) ∧ (ψ = 0 → Module.finrank (ZMod 2) L = 2) := by
  have := finite_of_finite (ModuleCat.of A A)
  constructor
  · intro hψ
    obtain ⟨e⟩ := nonempty_iso h (punit_of_ne_zero hψ)
    rw [(e.toLinearEquiv.restrictScalars (ZMod 2)).finrank_eq]
    exact Module.finrank_zero_of_subsingleton
  · rintro rfl
    obtain ⟨e⟩ := nonempty_iso h (zero_biprod n)
    rw [((e ≪≫ ModuleCat.biprodIsoProd _ _).toLinearEquiv.restrictScalars (ZMod 2)).finrank_eq,
      Module.finrank_prod, (trivialModuleEquiv (ZMod 2) A).finrank_eq, Module.finrank_self]

/-- The module `0` is no Carlson module of the class `0`. -/
theorem not_isCarlsonModule_punit : ¬ IsCarlsonModule
    (0 : Ext (trivialModule (ZMod 2) A) (trivialModule (ZMod 2) A) 1) (ModuleCat.of A PUnit) := by
  intro h
  have h1 := (finrank_eq h).2 rfl
  rw [Module.finrank_zero_of_subsingleton] at h1
  exact absurd h1 (by decide)

/-- The free module of rank one is no Carlson module of a nonzero class, although it is the kernel
of a surjective map out of a syzygy, the projection `k ⊕ A → k`. -/
theorem not_isCarlsonModule_free (hψ : ψ ≠ 0) : ¬ IsCarlsonModule ψ (ModuleCat.of A A) := by
  intro h
  have := finite_of_finite (ModuleCat.of A A)
  obtain ⟨e⟩ := nonempty_iso h (punit_of_ne_zero hψ)
  exact not_subsingleton A e.toLinearEquiv.toEquiv.subsingleton

/-- The trivial module is a Carlson module of no class. -/
theorem not_isCarlsonModule_trivialModule : ¬ IsCarlsonModule ψ (trivialModule (ZMod 2) A) := by
  intro h
  have h1 : Module.finrank (ZMod 2) (trivialModule (ZMod 2) A) = 1 := by
    rw [(trivialModuleEquiv (ZMod 2) A).finrank_eq, Module.finrank_self]
  by_cases hψ : ψ = 0
  · exact absurd (h1.symm.trans ((finrank_eq h).2 hψ)) (by decide)
  · exact absurd (h1.symm.trans ((finrank_eq h).1 hψ)) (by decide)

end GroupOfOrderTwo

end CarlsonModuleSanity
end Published3

end
