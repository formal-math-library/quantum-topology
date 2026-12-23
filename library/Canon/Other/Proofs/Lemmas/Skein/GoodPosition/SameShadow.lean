import Canon.Other.Proofs.Lemmas.Skein.GoodPosition.Slab

/-!
# Admissibility of strands with other vectors

Crossing a line transversally and at different heights only depends on the points of the strands,
so strands through the same points that are upright on the line are admissible there as well.
-/

noncomputable section

open Set Filter
open scoped Manifold ContDiff Topology

namespace Canon.Skein

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] {n m : ℕ} {γ δ : Strands F n m} {b : LevelBand F} {r : ℝ}

/-- Strands through the points of admissible ones, upright on the line, are admissible there. -/
theorem IsAdmissibleAt.of_proj_eq (h : IsAdmissibleAt b r γ) (hT : IsTangle γ)
    (hp : ∀ c, ∀ s ∈ times c, (δ c s).proj = (γ c s).proj)
    (hu : ∀ c, ∀ s ∈ times c, (γ c s).proj.1 ∈ b.strip r r → IsUpright (δ c s)) :
    IsAdmissibleAt b r δ := by
  refine ⟨fun c s hs hm => ?_, fun c s hs hm => hu c s hs (hp c s hs ▸ hm),
    fun c c' s hs s' hs' hm hm' e => ?_⟩
  · rw [hp c s hs] at hm
    have hi := hT.mem_innerTimes hs (b.isInteriorPoint (b.strip_subset_range _ _ hm))
    have hev : (fun u => (b.coords (δ c u)).1) =ᶠ[𝓝 s] fun u => (b.coords (γ c u)).1 := by
      filter_upwards [(isOpen_innerTimes c).mem_nhds hi] with u hu
      exact congrArg b.thickInv (hp c u (innerTimes_subset_times c hu))
    rw [coordVelocity, hev.deriv_eq]
    exact h.transverse c s hs hm
  · rw [hp c s hs] at hm e
    rw [hp c' s' hs'] at hm' e
    exact h.heights c c' s hs s' hs' hm hm' e

end Canon.Skein

end
