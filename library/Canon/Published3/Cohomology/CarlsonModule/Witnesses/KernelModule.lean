/-
The kernels of the maps that represent a cohomology class.
-/
import Canon.Published3.Cohomology.CarlsonModule
import Canon.Published3.Cohomology.CarlsonModule.Witnesses.MinimalSyzygy
import Mathlib.Algebra.Category.ModuleCat.Simple

/-!
# Kernel modules of a cohomology class

A class `ψ` of positive degree of a finite-dimensional bialgebra is also represented by surjective
maps `Y → k` out of syzygies `Y` that are not minimal.  Their kernels are the sums of the Carlson
module `L_ψ` and a projective module.

## Main results

* `Published3.KernelModule.exists_kernel_iff`: the kernels of these maps.
-/

noncomputable section

universe u

open CategoryTheory Abelian Limits Bialgebra
open scoped ModuleCat

namespace Published3.KernelModule

open SyzygyClassSanity MinimalSyzygy Links.ProjectiveCover

variable {k H : Type u} [Field k] [Ring H] [Bialgebra k H]

/-- The trivial module has dimension one, so it is simple. -/
instance simple_trivialModule : Simple (trivialModule k H) := by
  rw [simple_iff_isSimpleModule', isSimpleModule_iff_toSpanSingleton_surjective]
  have h := (trivialModuleEquiv k H).toEquiv.nontrivial
  let e := trivialModuleEquiv k H
  refine ⟨h, fun m hm x => ⟨algebraMap k H (e x / e m), e.injective ?_⟩⟩
  refine (trivialModuleEquiv_smul _ _).trans ?_
  have h1 : e m ≠ 0 := (LinearEquiv.map_ne_zero_iff _).2 hm
  simp [e, h1]

instance finite_trivialModule : Module.Finite k (trivialModule k H) :=
  Module.Finite.equiv (trivialModuleEquiv k H).symm

/-- The kernel of a map that vanishes on a summand. -/
def kernelDescZero {C : Type*} [Category* C] [Abelian C] (X : C) {Q M : C} (q : Q ⟶ M) :
    kernel (biprod.desc (0 : X ⟶ M) q) ≅ X ⊞ kernel q :=
  have h : (biprod.braiding X Q).hom ≫ biprod.desc q 0 = biprod.desc (0 : X ⟶ M) q := by
    ext <;> simp
  (kernelIsoOfEq h).symm ≪≫ kernelIsIsoComp _ _ ≪≫ kernelDesc q 0 0 (by simp) ≪≫
    biprod.braiding _ _

/-- An object `Y` with the summand `M` is the sum of `M` and the kernel of the projection. -/
@[simps hom]
def retractIso {C : Type*} [Category* C] [Abelian C] {M Y : C} {s : M ⟶ Y} {g : Y ⟶ M}
    (h : s ≫ g = 𝟙 M) : M ⊞ kernel g ≅ Y where
  hom := biprod.desc s (kernel.ι g)
  inv := biprod.lift g (kernel.lift g (𝟙 _ - g ≫ s) (by simp [h]))
  hom_inv_id := by ext <;> simp [h, reassoc_of% h]
  inv_hom_id := by simp

/-- The kernel of a map out of an object `Y` with the summand `M`. -/
def kernelOfRetract {C : Type*} [Category* C] [Abelian C] {M Y T : C} {s : M ⟶ Y} {g : Y ⟶ M}
    (h : s ≫ g = 𝟙 M) (f : Y ⟶ T) :
    kernel f ≅ kernel (biprod.desc (s ≫ f) (kernel.ι g ≫ f)) :=
  (kernelIsIsoComp (retractIso h).hom f).symm ≪≫ kernelIsoOfEq (by ext <;> simp)

/-- The second summand of a module of finite dimension has finite dimension. -/
theorem finite_snd {X Y Z : ModuleCat.{u} H} (e : X ≅ Y ⊞ Z) [Module.Finite k X] :
    Module.Finite k Z :=
  Module.Finite.of_surjective ((e.hom ≫ biprod.snd).hom.restrictScalars k)
    ((ModuleCat.epi_iff_surjective (e.hom ≫ biprod.snd)).1 inferInstance)

variable [Module.Finite k H]

/-- The kernels of the surjective maps out of the syzygies that represent a class of positive degree
are the sums of its Carlson module and a projective module. -/
theorem exists_kernel_iff {n : ℕ} {ψ : Ext (trivialModule k H) (trivialModule k H) (n + 1)}
    {L : ModuleCat.{u} H} :
    (∃ (Y : ModuleCat.{u} H) (ω : Ext (trivialModule k H) Y (n + 1)) (f : Y ⟶ trivialModule k H),
      IsSyzygyClass k ω ∧ Epi f ∧ ω.comp (Ext.mk₀ f) (add_zero _) = ψ ∧ Nonempty (L ≅ kernel f)) ↔
    ∃ L' Q : ModuleCat.{u} H, IsCarlsonModule ψ L' ∧ Projective Q ∧ Module.Finite k Q ∧
      Nonempty (L ≅ L' ⊞ Q) := by
  constructor
  · rintro ⟨Y, ω, f, hω, hf, rfl, ⟨e⟩⟩
    obtain ⟨Ω, h₀, hΩ⟩ := exists_syzygies (k := k) (trivialModule k H)
    obtain ⟨μ, hμ, hs, hV⟩ := exists_minimal (k := k) h₀ hΩ (n + 1)
    have hY := finite_right hω
    obtain ⟨s, g, hsg, hg, rfl⟩ := hs hω
    have hQ : Module.Finite k (kernel g : ModuleCat.{u} H) :=
      Module.Finite.of_injective ((kernel.ι g).hom.restrictScalars k)
        ((ModuleCat.mono_iff_injective (kernel.ι g)).1 inferInstance)
    have hψ : (μ.comp (Ext.mk₀ s) (add_zero _)).comp (Ext.mk₀ f) (add_zero _) =
        μ.comp (Ext.mk₀ (s ≫ f)) (add_zero _) := by
      rw [Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀]
    rw [hψ]
    by_cases h : s ≫ f = 0
    · -- the class is zero, so the other summand is mapped onto the trivial module
      have hq : Epi (kernel.ι g ≫ f) := by
        have h1 : biprod.snd ≫ kernel.ι g ≫ f = (retractIso hsg).hom ≫ f :=
          biprod.hom_ext' _ _ (by simp [h]) (by simp)
        have h2 : Epi (biprod.snd ≫ kernel.ι g ≫ f : Ω (n + 1) ⊞ kernel g ⟶ _) :=
          h1 ▸ inferInstance
        exact epi_of_epi (biprod.snd : Ω (n + 1) ⊞ kernel g ⟶ _) _
      obtain ⟨Q, hQ', ⟨e'⟩⟩ := SyzygySanity.exists_kernel_iso (h₀ ▸ hΩ 0) (kernel.ι g ≫ f)
      have hq' : Module.Finite k (kernel (kernel.ι g ≫ f) : ModuleCat.{u} H) :=
        Module.Finite.of_injective ((kernel.ι (kernel.ι g ≫ f)).hom.restrictScalars k)
          ((ModuleCat.mono_iff_injective (kernel.ι (kernel.ι g ≫ f))).1 inferInstance)
      refine ⟨Ω (n + 1) ⊞ Ω 1, Q, ⟨Ω, μ, s ≫ f, h₀, hΩ, hμ, rfl, .inr ⟨by simp [h], ⟨Iso.refl _⟩⟩⟩,
        hQ', finite_snd e', ⟨e ≪≫ kernelOfRetract hsg f ≪≫ kernelIsoOfEq (by rw [h]) ≪≫
          kernelDescZero _ _ ≪≫ biprod.mapIso (Iso.refl _) e' ≪≫ (biprod.associator _ _ _).symm⟩⟩
    · have := epi_of_nonzero_to_simple h
      exact ⟨kernel (s ≫ f), kernel g, ⟨Ω, μ, s ≫ f, h₀, hΩ, hμ, rfl, .inl ⟨fun h' => h (hV _ h'),
        ⟨Iso.refl _⟩⟩⟩, hg, hQ, ⟨e ≪≫ kernelOfRetract hsg f ≪≫
          kernelDesc _ _ (Projective.factorThru (kernel.ι g ≫ f) (s ≫ f))
            (Projective.factorThru_comp _ _)⟩⟩
  · rintro ⟨L', Q, ⟨Ω, ω, f, h₀, hΩ, hω, rfl, ⟨hψ, ⟨e'⟩⟩ | ⟨hψ, ⟨e'⟩⟩⟩, hQ, hQ', ⟨e⟩⟩
    · have hf : f ≠ 0 := fun h => hψ (by simp [h])
      have := epi_of_nonzero_to_simple hf
      refine ⟨_, _, biprod.desc f 0, add_projective hω Q,
        epi_of_epi_fac (biprod.inl_desc f (0 : Q ⟶ _)), ?_,
        ⟨e ≪≫ biprod.mapIso e' (Iso.refl Q) ≪≫ (kernelDesc f 0 0 (by simp)).symm⟩⟩
      rw [Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀, biprod.inl_desc]
    · obtain ⟨c, ⟨e₁⟩⟩ : IsSyzygy (trivialModule k H) (Ω 1) := h₀ ▸ hΩ 0
      have := c.isProjectiveCover.1
      have := c.isProjectiveCover.2.1
      have := finite_of_isProjectiveCover (k := k) c.isProjectiveCover
      have := finite_biprod (k := k) c.P Q
      have hq : Epi (biprod.desc c.π (0 : Q ⟶ _)) := epi_of_epi_fac (biprod.inl_desc c.π _)
      refine ⟨_, _, biprod.desc 0 (biprod.desc c.π 0), add_projective hω (c.P ⊞ Q),
        epi_of_epi_fac (biprod.inr_desc _ (biprod.desc c.π (0 : Q ⟶ _))), ?_,
        ⟨e ≪≫ biprod.mapIso e' (Iso.refl Q) ≪≫ biprod.associator _ _ _ ≪≫
          biprod.mapIso (Iso.refl _) (biprod.mapIso e₁ (Iso.refl Q) ≪≫
            (kernelDesc c.π 0 0 (by simp)).symm) ≪≫ (kernelDescZero _ _).symm⟩⟩
      rw [Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀, biprod.inl_desc, hψ]
      simp

end Published3.KernelModule

end
