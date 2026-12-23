import Canon.Other.Proofs.Manifold.PL.Basic

/-!
# Piecewise-linear surfaces in a manifold

The subsets of a piecewise-linear manifold which are surfaces in it, with or without boundary.
-/

open Set Topology
open scoped Manifold

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- A piecewise-linear surface in a manifold, possibly with boundary: every point of the subset
has a neighbourhood in it which is a piecewise-linearly embedded square. The changes of charts of
the manifold are piecewise linear. The surface need not be connected, compact or closed, and no
flatness in the manifold is asked.

-/
def IsPLSurface [HasGroupoid M (plGroupoid I)] (F : Set M) : Prop :=
  ∀ x ∈ F, ∃ f : (Fin 2 → ℝ) → M,
    IsPLEmbeddingOn I f (plBall 2) ∧ f '' plBall 2 ⊆ F ∧ f '' plBall 2 ∈ 𝓝[F] x

end Canon
