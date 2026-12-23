/-
Submanifolds of a piecewise-linear manifold.
-/
import Canon.Published2.Polyhedra.Ball
import Canon.Published2.Polyhedra.Embedding

/-!
# Piecewise-linear submanifolds

## Main definitions

* `Published2.Polyhedra.IsSubmanifold I k F`: the subset `F` of a piecewise-linear manifold is a
  piecewise-linear submanifold of dimension `k`.
-/

open scoped Topology

namespace Published2.Polyhedra

/-- The subset `F` of a piecewise-linear manifold `M` modelled on `I` is a *piecewise-linear
submanifold* of dimension `k`, with or without boundary, if each of its points has a neighbourhood
in `F` that is the image of the cube `[-1, 1]ᵏ` under a piecewise-linear embedding.  In dimension
`2` it is a *piecewise-linear surface* in `M`.

See more: standard textbooks
Convention: the submanifold need not be closed in `M`, compact or connected, and it need not be locally flat. -/
def IsSubmanifold {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    [TopologicalSpace M] [ChartedSpace H M] (I : ModelWithCorners ℝ E H)
    [HasGroupoid M (PL.plGroupoid I)] (k : ℕ) (F : Set M) : Prop :=
  ∀ x ∈ F, ∃ g : ball k → M, IsEmbedding I g ∧ Set.range g ⊆ F ∧ Set.range g ∈ 𝓝[F] x

end Published2.Polyhedra
