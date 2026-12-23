/-
Straight-line embeddings of graphs.
-/
import Mathlib.Analysis.Convex.Segment
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Data.Real.Basic

/-!
# Straight-line embeddings

A graph is drawn in a real vector space by straight segments once its vertices are placed there. The
drawing is an embedding when vertices and edges meet only where they have to.

## Main definitions

* `Published3.IsStraightLineEmbedding G f`: the segments between the points `f v` embed `G`.
-/

namespace Published3

/-- The points `f v` of a real vector space are the vertices of a *straight-line embedding* of the
graph `G`, whose edges are drawn as the segments between the points of their ends: different
vertices are different points, no edge passes through a vertex that is not one of its ends, and two
different edges meet at most in a common end.

See more: standard textbooks -/
structure IsStraightLineEmbedding {V E : Type*} [AddCommGroup E] [Module ℝ E] (G : SimpleGraph V)
    (f : V → E) : Prop where
  /-- Different vertices are different points. -/
  injective : Function.Injective f
  /-- The only vertices on an edge are its ends. -/
  eq_or_eq : ∀ {u v w}, G.Adj v w → f u ∈ segment ℝ (f v) (f w) → u = v ∨ u = w
  /-- Two different edges meet at most in a common end. -/
  inter_subset : ∀ {v w x y}, G.Adj v w → G.Adj x y → s(v, w) ≠ s(x, y) →
    segment ℝ (f v) (f w) ∩ segment ℝ (f x) (f y) ⊆ f '' ({v, w} ∩ {x, y})

end Published3
