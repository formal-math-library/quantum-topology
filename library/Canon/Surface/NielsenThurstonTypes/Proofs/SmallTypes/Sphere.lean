/-
The trichotomy for spheres with at most two punctures.
-/
import Canon.Lemmas.Surface.GenusReduction
import Canon.Lemmas.Surface.PuncturedType
import Canon.Lemmas.Surface.SphereType
import Canon.Lemmas.Surface.TypeCompact
import Canon.Lemmas.Topology.SphereMappingClass.Model
import Canon.Lemmas.Topology.SphereMarkedInvolution
import Canon.Surface.NielsenThurstonTypes.Proofs.SmallTypes.StageOrientation
import Canon.Surface.NielsenThurstonTypes
import Canon.Surface.Punctured
import Mathlib.LinearAlgebra.Complex.Module

/-!
# Spheres with at most two punctures

A homeomorphism of a sphere less at most two points extends over them, is isotopic there to an
involution keeping them, and restricts again: all mapping classes are periodic.

## Main results

* `Surface.isPeriodicClass_of_sphere`: all classes are periodic.
-/

open OnePoint Set Topology
open scoped Manifold

noncomputable section

namespace Surface

/-- A homeomorphism of the sphere less some points, read in an embedding, extends to the
sphere. -/
theorem exists_extension_onePoint {S : Type*} [TopologicalSpace S] {j : S → OnePoint ℂ}
    (hj : IsOpenEmbedding j) (hfin : (range j)ᶜ.Finite) (φ : S ≃ₜ S) :
    ∃ H : OnePoint ℂ ≃ₜ OnePoint ℂ, (∀ x, H (j x) = j (φ x)) ∧
      H '' (range j)ᶜ = (range j)ᶜ := by
  let r : S ≃ₜ ↥((range j)ᶜᶜ) :=
    hj.toHomeomorph.trans (Homeomorph.setCongr (compl_compl _).symm)
  have hE : 1 < Module.rank ℝ ℂ := by
    rw [Complex.rank_real_complex]
    exact Nat.one_lt_ofNat
  have hch : ∀ q ∈ (range j)ᶜ, ∃ e : OpenPartialHomeomorph (OnePoint ℂ) ℂ, q ∈ e.source :=
    fun q _ => by
      induction q using OnePoint.rec with
      | infty =>
        refine ⟨MarkedSurface.sphereInv.transOpenPartialHomeomorph MarkedSurface.finiteChart, ?_⟩
        show MarkedSurface.sphereInv ∞ ∈ MarkedSurface.finiteChart.source
        rw [MarkedSurface.sphereInv_infty]
        exact MarkedSurface.coe_mem_finiteChart_source 0
      | coe z => exact ⟨_, MarkedSurface.coe_mem_finiteChart_source z⟩
  obtain ⟨H, hH, himg⟩ := PunctureExtension.exists_homeomorph_extending_of_charts hE hE hfin hfin
    hch hch (r.symm.trans (φ.trans r))
  refine ⟨H, fun x => (hH (r x)).trans ?_, himg⟩
  show (r (φ (r.symm (r x))) : OnePoint ℂ) = j (φ x)
  rw [r.symm_apply_apply]
  rfl

/-- An isotopy of the sphere keeping the missing points restricts to the surface. -/
theorem exists_isotopicThrough_of_extension {S : Type*} [TopologicalSpace S] {j : S → OnePoint ℂ}
    (hj : IsOpenEmbedding j) {φ : S ≃ₜ S} {H ρ : OnePoint ℂ ≃ₜ OnePoint ℂ}
    (hH : ∀ x, H (j x) = j (φ x))
    (h : Homeomorph.IsotopicThrough (Homeomorph.preserving (range j)ᶜ) H ρ) :
    ∃ ψ : S ≃ₜ S, (∀ x, ρ (j x) = j (ψ x)) ∧ Homeomorph.IsotopicThrough ⊤ φ ψ := by
  obtain ⟨F, h0, h1, hF⟩ := Homeomorph.isotopicThrough_iff.1 h
  choose k hk hkF using hF
  have hmem : ∀ p : unitInterval × S, F (p.1, j p.2) ∈ range j := fun p => by
    by_contra hn
    obtain ⟨y, hy, he⟩ : F (p.1, j p.2) ∈ k p.1 '' (range j)ᶜ := by
      rw [(hk p.1 : k p.1 '' (range j)ᶜ = _)]
      exact hn
    rw [← hkF] at he
    exact hy ⟨p.2, ((k p.1).injective he).symm⟩
  let r : S ≃ₜ ↥(range j) := hj.toHomeomorph
  have hiff : ∀ (t : unitInterval) (x : OnePoint ℂ), x ∈ range j ↔ k t x ∈ range j := fun t x => by
    conv_rhs => rw [← compl_compl (range j), ← (hk t : k t '' (range j)ᶜ = _), mem_compl_iff,
      (k t).injective.mem_set_image, mem_compl_iff, not_not]
  let res : unitInterval → (S ≃ₜ S) := fun t => r.trans (((k t).subtype (hiff t)).trans r.symm)
  have hres : ∀ t x, j (res t x) = F (t, j x) := fun t x => by
    show j (r.symm ((k t).subtype (hiff t) (r x))) = _
    rw [← hkF]
    exact congrArg Subtype.val (r.apply_symm_apply _)
  refine ⟨res 1, fun x => ((hres 1 x).trans (h1 _)).symm,
    Homeomorph.isotopicThrough_iff.2 ⟨⟨fun p => r.symm ⟨F (p.1, j p.2), hmem p⟩,
      r.symm.continuous.comp ((F.continuous.comp (continuous_fst.prodMk
        (hj.continuous.comp continuous_snd))).subtype_mk _)⟩,
      fun x => hj.injective ?_, fun x => hj.injective ?_,
      fun t => ⟨res t, Subgroup.mem_top _, fun x => hj.injective ?_⟩⟩⟩
  · exact ((congrArg Subtype.val (r.apply_symm_apply _)).trans (h0 _)).trans (hH x)
  · exact (congrArg Subtype.val (r.apply_symm_apply _)).trans (hres 1 x).symm
  · exact (hres t x).trans
      (congrArg Subtype.val (r.apply_symm_apply ⟨F (t, j x), hmem (t, x)⟩)).symm

variable {S Sbar : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) 1 S] [TopologicalSpace Sbar] {o : Manifold.Orientation (𝓡 2) S}

/-- All mapping classes of a sphere with at most two punctures are periodic. -/
theorem isPeriodicClass_of_sphere {ι : S → Sbar} {n : ℕ} (hS : IsPuncturedSurface ι 0 n)
    (hn : n ≤ 2) (f : HomeoMod o (∅ : Set S)) : IsPeriodicClass f := by
  obtain ⟨φ, rfl⟩ := QuotientGroup.mk_surjective f
  obtain ⟨k⟩ := hS.1.nonempty_homeomorph_sphere
  obtain ⟨e, -⟩ := SphereMappingClass.exists_homeomorph_sphere_onePoint
  obtain ⟨m, hm⟩ := Homeomorph.exists_homeomorph_image_onePoint
    (hS.2.2.1.image (k.trans e))
    (by rwa [ncard_image_of_injective _ (k.trans e).injective, hS.2.2.2])
  let j : S → OnePoint ℂ := m ∘ k.trans e ∘ ι
  have hj : IsOpenEmbedding j :=
    m.isOpenEmbedding.comp ((k.trans e).isOpenEmbedding.comp hS.2.1)
  have hR : (range j)ᶜ = m '' (k.trans e '' (range ι)ᶜ) := by
    rw [image_compl_eq (k.trans e).bijective, image_compl_eq m.bijective, ← range_comp,
      ← range_comp]
  rw [← hR] at hm
  have hfin : (range j)ᶜ.Finite := hR ▸ (hS.2.2.1.image _).image _
  obtain ⟨H, hH, himg⟩ := exists_extension_onePoint hj hfin φ.1
  obtain ⟨ρ, hρ, hiso⟩ :=
    Homeomorph.exists_involution_isotopicThrough_preserving hm himg
  obtain ⟨ψ, hψj, hψiso⟩ := exists_isotopicThrough_of_extension hj hH hiso
  have := hS.1.t2Space
  have : ConnectedSpace S := hS.isOfType.connectedSpace
  obtain ⟨hψ, hcl⟩ := exists_mem_homeoGroup_of_isotopic φ hψiso
  refine ⟨⟨ψ, hψ⟩, hcl, 2, one_le_two, Subtype.ext (Homeomorph.ext fun x => hj.injective ?_)⟩
  rw [SubgroupClass.coe_pow, pow_two]
  show j (ψ (ψ x)) = j x
  rw [← hψj, ← hψj]
  exact congrFun (congrArg DFunLike.coe hρ) (j x)

end Surface

end
