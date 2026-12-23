/-
Syzygies compared with the iterated kernels of projective covers.
-/
import Canon.Published3.Algebra.Syzygy.Sanity
import Canon.Published3.Cohomology.SyzygyClass.Sanity

/-!
# Minimal syzygies

The iterated kernels of projective covers are summands of all other syzygies.

## Main results

* `Published3.MinimalSyzygy.exists_retract`: the comparison of an exact sequence with a projective
  middle term and the sequence of a projective cover.
* `Published3.MinimalSyzygy.exists_minimal`: the comparison of all syzygy classes with the class of
  the sequence of projective covers.
* `Published3.MinimalSyzygy.exists_syzygies`: the iterated syzygies exist.
-/

noncomputable section

universe w v u

open CategoryTheory Abelian Limits
open scoped ModuleCat

namespace Published3.MinimalSyzygy

section Abelian

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- An endomorphism of a projective cover over its target is an isomorphism. -/
theorem isIso_of_comp_eq {P M : C} {p : P ⟶ M} (hp : IsProjectiveCover p) (f : P ⟶ P)
    (hf : f ≫ p = p) : IsIso f := by
  have := hp.1
  have := hp.2.1
  have : Epi f := hp.2.2 f (hf.symm ▸ inferInstance)
  let s := Projective.factorThru (𝟙 P) f
  have hs : s ≫ f = 𝟙 _ := Projective.factorThru_comp _ _
  have : Epi s := hp.2.2 s (by
    rw [← hf, reassoc_of% hs]
    infer_instance)
  have : Mono s := mono_of_mono_fac hs
  have : IsIso s := isIso_of_mono_of_epi s
  exact ⟨s, by rw [← cancel_epi s, reassoc_of% hs, Category.comp_id], hs⟩

/-- Let `0 → Y → P → Z → 0` be exact with `P` projective, and `0 → N → Q → M → 0` with a projective
cover `Q → M`.  If `M` is a summand of `Z` with a projective complement, then `N` is one of `Y`, and
the inclusions are compatible with the classes of the two sequences. -/
theorem exists_retract [HasExt.{w} C] {S T : ShortComplex C} (hS : S.ShortExact)
    (hP : Projective S.X₂) (hT : T.ShortExact) (hc : IsProjectiveCover T.g) {s₁ : T.X₃ ⟶ S.X₃}
    {g₁ : S.X₃ ⟶ T.X₃} (h₁ : s₁ ≫ g₁ = 𝟙 _) (hg₁ : Projective (kernel g₁)) :
    ∃ (s : T.X₁ ⟶ S.X₁) (g : S.X₁ ⟶ T.X₁), s ≫ g = 𝟙 _ ∧ Projective (kernel g) ∧
      hT.extClass.comp (Ext.mk₀ s) (add_zero 1) = (Ext.mk₀ s₁).comp hS.extClass (zero_add 1) := by
  have := hS.mono_f
  have := hS.epi_g
  have := hT.mono_f
  have := hT.epi_g
  have := hc.1
  -- the map of sequences over `s₁`
  let σ : T.X₂ ⟶ S.X₂ := Projective.factorThru (T.g ≫ s₁) S.g
  have hσ : σ ≫ S.g = T.g ≫ s₁ := Projective.factorThru_comp _ _
  let s : T.X₁ ⟶ S.X₁ := hS.exact.lift (T.f ≫ σ) (by simp [hσ])
  have hs : s ≫ S.f = T.f ≫ σ := hS.exact.lift_f _ _
  let φ : T ⟶ S := { τ₁ := s, τ₂ := σ, τ₃ := s₁, comm₁₂ := hs, comm₂₃ := hσ }
  -- a map back over `g₁`, corrected to be a retraction
  let ρ₀ : S.X₂ ⟶ T.X₂ := Projective.factorThru (S.g ≫ g₁) T.g
  have hρ₀ : ρ₀ ≫ T.g = S.g ≫ g₁ := Projective.factorThru_comp _ _
  have hiso : IsIso (σ ≫ ρ₀) := isIso_of_comp_eq hc _ (by
    rw [Category.assoc, hρ₀, reassoc_of% hσ, h₁, Category.comp_id])
  let ρ : S.X₂ ⟶ T.X₂ := ρ₀ ≫ inv (σ ≫ ρ₀)
  have hσρ : σ ≫ ρ = 𝟙 _ := by simp [ρ, ← Category.assoc]
  have hρ : ρ ≫ T.g = S.g ≫ g₁ := by
    have h : inv (σ ≫ ρ₀) ≫ T.g = T.g := by
      rw [IsIso.inv_comp_eq, Category.assoc, hρ₀, reassoc_of% hσ, h₁, Category.comp_id]
    rw [Category.assoc, h, hρ₀]
  let g : S.X₁ ⟶ T.X₁ := hT.exact.lift (S.f ≫ ρ) (by simp [hρ])
  have hg : g ≫ T.f = S.f ≫ ρ := hT.exact.lift_f _ _
  refine ⟨s, g, ?_, ?_, ?_⟩
  · rw [← cancel_mono T.f, Category.assoc, hg, reassoc_of% hs, hσρ, Category.comp_id,
      Category.id_comp]
  · -- the kernel of `g` is a summand of the middle term
    let q : S.X₃ ⟶ kernel g₁ := kernel.lift g₁ (𝟙 _ - g₁ ≫ s₁) (by simp [h₁])
    have hq : q ≫ kernel.ι g₁ = 𝟙 _ - g₁ ≫ s₁ := kernel.lift_ι _ _ _
    let t₀ : kernel g₁ ⟶ S.X₂ := Projective.factorThru (kernel.ι g₁) S.g
    have ht₀ : t₀ ≫ S.g = kernel.ι g₁ := Projective.factorThru_comp _ _
    let t : kernel g₁ ⟶ S.X₂ := t₀ - t₀ ≫ ρ ≫ σ
    have ht : t ≫ S.g = kernel.ι g₁ := by
      simp [t, hσ, reassoc_of% hρ, reassoc_of% ht₀, ht₀]
    have htρ : t ≫ ρ = 0 := by simp [t, hσρ]
    let e : S.X₂ ⟶ S.X₂ := 𝟙 _ - ρ ≫ σ
    have heρ : e ≫ ρ = 0 := by simp [e, hσρ]
    have heg : e ≫ S.g ≫ g₁ = 0 := by rw [← hρ, reassoc_of% heρ, zero_comp]
    let r : S.X₂ ⟶ S.X₁ := hS.exact.lift (e - e ≫ S.g ≫ q ≫ t) (by
      simp [ht, hq, reassoc_of% heg])
    have hr : r ≫ S.f = e - e ≫ S.g ≫ q ≫ t := hS.exact.lift_f _ _
    have hκ : kernel.ι g ≫ S.f ≫ ρ = 0 := by rw [← hg, kernel.condition_assoc, zero_comp]
    refine Retract.projective (Y := S.X₂) ⟨kernel.ι g ≫ S.f, kernel.lift g r ?_, ?_⟩
    · rw [← cancel_mono T.f, Category.assoc, hg, reassoc_of% hr]
      simp [heρ, htρ]
    · rw [← cancel_mono (kernel.ι g), ← cancel_mono S.f]
      simp [hr, e, reassoc_of% hκ]
  · exact ShortComplex.ShortExact.extClass_naturality hT hS φ

/-- A map from a projective cover to a simple object vanishes on the kernel. -/
theorem comp_eq_zero_of_simple {T : ShortComplex C} (hT : T.ShortExact)
    (hc : IsProjectiveCover T.g) {V : C} [Simple V] (h : T.X₂ ⟶ V) : T.f ≫ h = 0 := by
  by_contra hne
  have := hT.epi_g
  have : Epi (T.f ≫ h) := epi_of_nonzero_to_simple hne
  have : Epi h := epi_of_epi T.f h
  have : Epi (kernel.ι h) := hc.2.2 _ (Preadditive.epi_of_cancel_zero _ fun z hz => by
    have h1 : h ≫ Abelian.epiDesc h (T.g ≫ z) (by simpa using hz) = T.g ≫ z :=
      Abelian.comp_epiDesc _ _ _
    have h2 : (T.f ≫ h) ≫ Abelian.epiDesc h (T.g ≫ z) (by simpa using hz) = 0 := by
      rw [Category.assoc, h1, T.zero_assoc, zero_comp]
    exact zero_of_epi_comp T.g (by rw [← h1, zero_of_epi_comp _ h2, comp_zero]))
  exact hne (by rw [zero_of_epi_comp (kernel.ι h) (kernel.condition h), comp_zero])

end Abelian

section Module

variable {k : Type v} [Field k] {A : Type u} [Ring A] [Algebra k A] [Module.Finite k A]

open SyzygyClassSanity

/-- A projective cover of a module of finite dimension has finite dimension. -/
theorem finite_of_isProjectiveCover {P M : ModuleCat.{u} A} {p : P ⟶ M} (hp : IsProjectiveCover p)
    [Module.Finite k M] : Module.Finite k P := by
  have : Module.Finite A M := Module.Finite.of_restrictScalars_finite k A M
  obtain ⟨m, f, hf⟩ := Module.Finite.exists_fin' A M
  have hF : Projective (ModuleCat.of A (Fin m → A)) :=
    (IsProjective.iff_projective (R := A) (Fin m → A)).1 inferInstance
  have : Module.Finite A (ModuleCat.of A (Fin m → A)) :=
    inferInstanceAs (Module.Finite A (Fin m → A))
  have := finite_of_finite (k := k) (ModuleCat.of A (Fin m → A))
  have := hp.2.1
  let g : ModuleCat.of A (Fin m → A) ⟶ P := Projective.factorThru (ModuleCat.ofHom f) p
  have hg : g ≫ p = ModuleCat.ofHom f := Projective.factorThru_comp _ _
  have : Epi g := hp.2.2 g (by
    rw [hg]
    exact (ModuleCat.epi_iff_surjective _).2 hf)
  exact Module.Finite.of_surjective (g.hom.restrictScalars k)
    ((ModuleCat.epi_iff_surjective g).1 this)

/-- **Minimal syzygies.**  Let `X` have finite dimension, let `Ω 0 = X`, and let each `Ω (i + 1)` be
the kernel of the projective cover of `Ω i`.  The class `μ` of the sequence of these covers gives
every other syzygy class: the syzygy is the sum of `Ω n` and a projective module, and the class is
the image of `μ`.  A map from `Ω n` to a simple module is determined by the image of `μ`. -/
theorem exists_minimal {X : ModuleCat.{u} A} [hX : Module.Finite k X] {Ω : ℕ → ModuleCat.{u} A}
    (h₀ : Ω 0 = X) (hΩ : ∀ i, IsSyzygy (Ω i) (Ω (i + 1))) (n : ℕ) :
    ∃ μ : Ext X (Ω n) n, IsSyzygyClass k μ ∧
      (∀ {Y : ModuleCat.{u} A} {ω : Ext X Y n}, IsSyzygyClass k ω →
        ∃ (s : Ω n ⟶ Y) (g : Y ⟶ Ω n), s ≫ g = 𝟙 _ ∧ Projective (kernel g) ∧
          μ.comp (Ext.mk₀ s) (add_zero n) = ω) ∧
      ∀ {V : ModuleCat.{u} A} [Simple V] (h : Ω n ⟶ V), μ.comp (Ext.mk₀ h) (add_zero n) = 0 →
        h = 0 := by
  subst h₀
  induction n with
  | zero =>
    refine ⟨Ext.mk₀ (𝟙 _), .iso (Iso.refl _), fun hω => ?_, fun h hh => ?_⟩
    · obtain ⟨e, rfl⟩ := (degree_zero_iff _).1 hω
      exact ⟨e.hom, e.inv, e.hom_inv_id, (isZero_kernel_of_mono e.inv).projective, by simp⟩
    · simpa using hh
  | succ n ih =>
    obtain ⟨μ, hμ, hs, h0⟩ := ih
    obtain ⟨P, i, p, w, hp, hT⟩ := SyzygySanity.isSyzygy_iff_shortExact.1 (hΩ n)
    have := finite_right hμ
    have := finite_of_isProjectiveCover (k := k) hp
    refine ⟨μ.comp hT.extClass rfl, .splice hT hμ hp.1 this, fun hω => ?_, fun h hh => ?_⟩
    · cases hω with
      | @splice S hS _ _ hω hP hfin =>
        obtain ⟨s₁, g₁, h₁, hg₁, rfl⟩ := hs hω
        obtain ⟨s, g, h, hg, h2⟩ := exists_retract hS hP hT hp h₁ hg₁
        refine ⟨s, g, h, hg, ?_⟩
        rw [Ext.comp_assoc _ _ _ _ (add_zero 1) (by omega), h2,
          Ext.comp_assoc _ _ _ _ (zero_add 1) (by omega)]
    · have h1 : hT.extClass.comp (Ext.mk₀ h) (add_zero 1) = 0 :=
        eq_zero_of_comp_eq_zero hμ one_ne_zero rfl _
          ((Ext.comp_assoc _ _ _ _ _ (by omega)).symm.trans hh)
      obtain ⟨x, hx⟩ := Ext.contravariant_sequence_exact₁ hT _ _ (add_zero 1) h1
      obtain ⟨y, rfl⟩ := (Ext.mk₀_bijective _ _).2 x
      have h3 := comp_eq_zero_of_simple hT hp y
      rw [Ext.mk₀_comp_mk₀] at hx
      rw [← (Ext.mk₀_bijective _ _).1 hx]
      exact h3

/-- Over an algebra of finite dimension every module of finite dimension has iterated syzygies. -/
theorem exists_syzygies (X : ModuleCat.{u} A) [hX : Module.Finite k X] :
    ∃ Ω : ℕ → ModuleCat.{u} A, Ω 0 = X ∧ ∀ i, IsSyzygy (Ω i) (Ω (i + 1)) := by
  have : IsArtinianRing A := isArtinian_of_tower k inferInstance
  have key : ∀ M : {M : ModuleCat.{u} A // Module.Finite k M},
      ∃ N : {M : ModuleCat.{u} A // Module.Finite k M}, IsSyzygy M.1 N.1 := by
    rintro ⟨M, hM⟩
    have : Module.Finite A M := Module.Finite.of_restrictScalars_finite k A M
    obtain ⟨c⟩ := Links.ProjectiveCover.nonempty_projectiveCover M
    have := finite_of_isProjectiveCover (k := k) c.isProjectiveCover
    exact ⟨⟨c.heller, Module.Finite.of_injective ((kernel.ι c.π).hom.restrictScalars k)
      ((ModuleCat.mono_iff_injective (kernel.ι c.π)).1 inferInstance)⟩, c, ⟨Iso.refl _⟩⟩
  choose F hF using key
  refine ⟨fun i => (F^[i] ⟨X, hX⟩).1, rfl, fun i => ?_⟩
  beta_reduce
  rw [Function.iterate_succ_apply']
  exact hF _

end Module

end Published3.MinimalSyzygy

end
