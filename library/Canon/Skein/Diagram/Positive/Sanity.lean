import Canon.Skein.Diagram.Taut
import Canon.Skein.Diagram.Taut.Sanity

open Set Topology
open scoped Manifold ContDiff

namespace CurveDiagram

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fact (Module.finrank ℝ E = 2)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S]
  [ChartedSpace H S] {P : Finset S}

/-- A resolution of `D` at `x` sits at a crossing of `D`. -/
theorem IsResolution.mem_cross {D D' : CurveDiagram I S P} {x : S} (h : D.IsResolution x D') :
    x ∈ D.cross := by
  obtain ⟨K, -, -, -, -, hx, -⟩ := h
  have : x ∈ D.cross ∩ K := hx ▸ mem_singleton x
  exact this.1

end CurveDiagram
