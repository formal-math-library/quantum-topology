import Canon.InfinityCat.FinPointed
import Mathlib.Topology.Category.TopCat.Basic
import Mathlib.Topology.CompactOpen

/-!
# Spaces of morphisms given by embeddings of discs

## Main definition

* `Published2.EmbeddingCategory.Hom N m n`: the space of morphisms from `m` to `n` in the category
  of embeddings of copies of a space `N`, for instance of a disc.
-/

universe u

open CategoryTheory InfinityCat Topology

namespace Published2.EmbeddingCategory

/-- The space of morphisms from `{*, 1, …, m}` to `{*, 1, …, n}` in the category of operators of the
operad of open embeddings of the space `N`: a morphism is a map `α` of pointed sets together with,
for every element `j` of the target other than the base point, an open embedding in `N` of disjoint
copies of `N`, one for each element that `α` sends to `j`.  The space is the disjoint union, over
the maps `α`, of products of spaces of embeddings with the compact-open topology.

See more: lurie-ha p.929
Convention: in the source `N` is `ℝᵏ`; here it can be any topological space. -/
def Hom (N : Type*) [TopologicalSpace N] (m n : FinPtd.{u}) : TopCat :=
  .of (Σ α : m ⟶ n, ∀ j : Fin n.card,
    {e : C({i : Fin m.card // α i = some j} × N, N) // IsOpenEmbedding e})

end Published2.EmbeddingCategory
