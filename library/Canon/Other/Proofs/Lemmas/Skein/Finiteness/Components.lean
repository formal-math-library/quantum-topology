import Canon.Other.Proofs.Lemmas.Manifold.ConnectedComponents
import Canon.Other.Proofs.Lemmas.Skein.ClopenPieces

/-!
# Finiteness of skein modules reduces to connected manifolds

A compact manifold without boundary is the disjoint union of finitely many components, each a
compact connected manifold, so finiteness for connected manifolds gives it for all.
-/

noncomputable section

open TopologicalSpace
open scoped Manifold ContDiff

namespace Canon.SkeinModule

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] [LocallyConnectedSpace H] {I : ModelWithCorners ℝ E H}
  {R : Type*} [CommRing R] {A : Rˣ}

/-- The skein module of a compact manifold is finitely generated if those of compact connected
manifolds of the same model are. -/
theorem finite_of_connected {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] (o : ManifoldOrientation I M)
    (h : ∀ U : Opens M, CompactSpace U → ConnectedSpace U →
      Module.Finite R (SkeinModule (o.restrict U) R A)) :
    Module.Finite R (SkeinModule o R A) := by
  have := ChartedSpace.locallyConnectedSpace H M
  obtain ⟨ι, _, U, hcover, hdisj, hU⟩ := exists_connected_opens M
  exact finite_of_finite_pieces U hcover hdisj fun i => h _ (hU i).1 (hU i).2

end Canon.SkeinModule

end
