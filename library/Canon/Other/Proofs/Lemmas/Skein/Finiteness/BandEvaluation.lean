import Canon.Other.Proofs.Lemmas.Skein.Finiteness.BandEvaluation.Count
import Canon.Other.Proofs.Lemmas.Skein.Finiteness.BandEvaluation.Straightening

/-!
# The value of states joined by split tangles

Two states drawn on the two sides of the pillow and joined in the boxes of the bands by split
tangles are a power of the loop value times the empty link. The exponent counts the circles of the
tangles and the cycles that the states close up with the matchings of the tangles.
-/

noncomputable section

open scoped Manifold ContDiff

namespace Canon.Skein.GraphModel

open Encircling (SplitTangle HoldsInBoxes)
open TL (GraphState rowSize)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {o : ManifoldOrientation I M} {Γ : GraphModel o} {c : ℝ} {R : Type*} [CommRing R] {A : Rˣ}

/-- **The value of split tangles in the bands.** -/
theorem mk_eq_pow_smul_empty_of_splitTangles (hc : Γ.IsNarrow c) (hcw : 32 * c ≤ Γ.width) {N : ℕ}
    (s t : GraphState Γ.endPoint Γ.portOrder N)
    (T : ∀ e, SplitTangle (rowPos (Γ.stateColours t e) (Γ.stateColours s e)))
    (L : FramedLink I Γ.regionOpens)
    (hL : HoldsInBoxes (fun e => Γ.rowChart c (rowSize s t e) e)
      (Γ.outerSupport c (Γ.stateDiagram t) (Γ.stateDiagram s)) (fun e => (T e).framedPoints)
      (pieceLink L)) :
    SkeinModule.mk (o.restrict Γ.regionOpens) R A L =
      (-((A : R) ^ 2 + (↑A⁻¹ : R) ^ 2)) ^ ((∑ e, (T e).circles) +
        TL.probeCycles s t (fun e => (T e).lowerMatching) fun e => (T e).upperMatching) •
        SkeinModule.mk (o.restrict Γ.regionOpens) R A (.emptyLink I Γ.regionOpens) := by
  rw [← numComponents_eq_circles_add_probeCycles hc hcw s t T L hL]
  exact mk_eq_pow_numComponents hc hcw (Γ.stateDiagram t) (Γ.stateDiagram s) A T L hL

end Canon.Skein.GraphModel

end
