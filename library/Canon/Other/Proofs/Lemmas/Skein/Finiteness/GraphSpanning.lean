import Canon.Other.Proofs.Lemmas.Skein.BandModel.SkeinStep
import Canon.Other.Proofs.Lemmas.Skein.Finiteness.CurveWord
import Canon.Other.Proofs.Lemmas.Skein.Finiteness.LinkSpanning
import Canon.Other.Proofs.Lemmas.Skein.Finiteness.Spanning

/-!
# States of connected graph models span

The band graph of the middle surface obeys the rules of the chord calculus, curves crossing the
levels of the edges are combinations of diagrams with proportionally many chords and so are links
of bounded variation. So in a connected graph model the states span.
-/

noncomputable section

open scoped Manifold ContDiff

namespace Canon.Skein.GraphModel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {o : ManifoldOrientation I M} (Γ : GraphModel o) {K : Type*} [Field K] (A : Kˣ)

/-- In a connected graph model the states span. -/
theorem hasStateSpanning (hc : Γ.IsConnectedGraph) : Γ.HasStateSpanning A := by
  obtain ⟨C, -, hdisc, hval⟩ :=
    Γ.isBandGraph_bandGraph.exists_rules (o := Γ.middleOrientation) K A (by simp)
  exact Γ.hasStateSpanning_of_rules A hc C hdisc hval
    (Γ.exists_mk_mem_weightSpan K A fun _ hle γ => Γ.mk_flatLift_mem_weightSpan K A hle γ)

end Canon.Skein.GraphModel

end
