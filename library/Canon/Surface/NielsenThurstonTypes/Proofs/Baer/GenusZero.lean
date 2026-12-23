/-
Homeomorphisms of the sphere.
-/
import Canon.Bridge.Proofs.Surface.ModelOther
import Canon.Bridge.Proofs.Surface.ToHomeoMod
import Canon.Other.Proofs.Lemmas.Manifold.Surface.GenusZeroMappingClass

/-!
# Homeomorphisms of a closed surface of genus zero

The mapping class group of a closed surface of genus zero is trivial, so each of its
orientation-preserving homeomorphisms is isotopic to the identity.
-/

open Set
open scoped Manifold ContDiff unitInterval
open Homeomorph (IsotopicThrough)

noncomputable section

namespace Surface

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M]
  [IsManifold (𝓡 2) ∞ M]

/-- An orientation-preserving homeomorphism of a closed surface of genus zero is isotopic to the
identity. -/
theorem ClosedOriented.isotopicThrough_one_of_genus_zero (Sg : ClosedOriented M 0) {f : M ≃ₜ M}
    (hf : Sg.orientation.HomeomorphPreserves Sg.orientation f) : IsotopicThrough ⊤ f 1 := by
  have := Sg.isOfType.t2Space
  have := Sg.isOfType.compactSpace
  have := Sg.isOfType.connectedSpace
  obtain ⟨d, hd, hfd⟩ := exists_mem_diffeoGroup_isotopicThrough Sg.orientation
    (mem_homeoGroup_empty hf)
  obtain ⟨T, Φ, hΦ, hT⟩ := Sg.exists_model_other
  have := Canon.MappingClassGroup.subsingleton_of_genus_zero T.orientation hT
  have hd1 : (QuotientGroup.mk ⟨d, hd⟩ : Mod Sg.orientation (∅ : Set M)) = 1 :=
    (modEquivOtherOfDiffeomorph Φ hΦ).injective (Subsingleton.elim _ _)
  have h1 := congrArg (toHomeoMod Sg.orientation) hd1
  rw [toHomeoMod_mk, map_one] at h1
  obtain ⟨K, hK0, hK1, hK⟩ := Homeomorph.isotopicThrough_iff.1
    (hfd.trans (Homeomorph.mem_isotopicToOne.1 ((QuotientGroup.eq_one_iff _).1 h1)))
  exact Homeomorph.isotopicThrough_iff.2
    ⟨K, hK0, hK1, fun t => (hK t).imp fun _ hk => ⟨trivial, hk.2⟩⟩

end Surface
