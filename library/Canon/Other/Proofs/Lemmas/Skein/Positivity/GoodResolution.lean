import Canon.Other.Proofs.Lemmas.Skein.Positivity.ResolutionSegments
import Canon.Other.Proofs.Lemmas.Skein.Positivity.Selection

/-!
# A resolution without null segments

A diagram without null segments and singular bigons whose crossings are not cyclic has a crossing
both resolutions of which are again without null segments.

## Main results

* `Canon.MarkedSurface.CurveDiagram.exists_good_resolution`.
-/

noncomputable section

open Set Filter
open scoped Manifold ContDiff Topology

namespace Canon.MarkedSurface.CurveDiagram

variable {S : MarkedSurface} {D : CurveDiagram S}

/-- **A diagram without null segments and singular bigons, with crossings that are not cyclic,
has a resolution into two diagrams without null segments.** -/
theorem exists_good_resolution (hns : D.HasNoNullSegment) (hB : ¬D.HasSingularBigon)
    (hnc : ¬D.HasCyclicCrossings) :
    ∃ φ DA DB, IsResolution φ D DA DB ∧ DA.HasNoNullSegment ∧ DB.HasNoNullSegment := by
  obtain ⟨x, hx, x₀, ⟨hfree, hj⟩, hself, htwo⟩ := exists_crossing_good hns hnc
  obtain ⟨φ, k, a, ρ, hF, rfl, -⟩ := exists_crossingFrame hx (univ_mem (f := 𝓝 x))
  obtain ⟨DA, DB, -, -, h, -⟩ := (hF.eventually_resolution
    (fun i => (D.isTransverse.contMDiffOn i).comp contMDiff_snd.contMDiffOn fun _ hq => hq.2)
    (fun _ => D.isTransverse) (s₀ := 0) univ_mem).self_of_nhds
  refine ⟨φ, DA, DB, h, HasNoNullSegment.resolution hF hj hns (fun c p q hp hq hpq he => ?_)
    htwo hB h⟩
  obtain ⟨h₁, h₂⟩ := hself c p q hp hq hpq he
  refine ⟨fun hc => ⟨(h₁ hc).1, fun u v hu huv hv e => ((h₁ hc).2.2 u v hu huv hv e).1⟩, h₂⟩

end Canon.MarkedSurface.CurveDiagram
