/-
Piecewise-linear embeddings.
-/
import Canon.PL.Map

/-!
# Piecewise-linear embeddings

Polyhedra are subsets of real normed spaces, and the maps from them to a piecewise-linear manifold
are those of `PL.IsPLMap`.

## Main definitions

* `Published2.Polyhedra.IsEmbedding I g`: the map `g` from a polyhedron to a piecewise-linear
  manifold is a piecewise-linear embedding.
-/

namespace Published2.Polyhedra

/-- A map `g : P → M` from a polyhedron `P`, a subset of a real normed space, to a piecewise-linear
manifold `M` modelled on `I` is a *piecewise-linear embedding* if it is piecewise linear and a
homeomorphism onto its image.

See more: standard textbooks
Convention: meant for polyhedra `P` in finite dimension, as the piecewise-linear maps of `PL.IsPLMap`; for any other set `P` the formula is only a default. -/
def IsEmbedding {E H M V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    [TopologicalSpace M] [ChartedSpace H M] [NormedAddCommGroup V] [NormedSpace ℝ V]
    (I : ModelWithCorners ℝ E H) [HasGroupoid M (PL.plGroupoid I)] {P : Set V} (g : P → M) : Prop :=
  PL.IsPLMap I g ∧ Topology.IsEmbedding g

end Published2.Polyhedra
