/-
Collars at infinity of topological spaces.
-/
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Collars at infinity

An open manifold that is the interior of a compact manifold with boundary `L` is, outside a compact
part, a half-open cylinder on `L`.

## Main definition

* `Published3.IsCollarAtInfinity e`: the map `e : L × ℝ → M` is an open collar at infinity of `M`.
-/

namespace Published3

/-- The map `e : L × ℝ → M` is an **open collar at infinity** of the space `M`: it is an open
embedding, its tails `e(L × [t, ∞))` are closed in `M`, and they are neighbourhoods of infinity, as
the complements of the open tails `e(L × (t, ∞))` are compact.  So for every `t` the space `M`
consists of a compact part and the half-open cylinder `L × [t, ∞)`, which have only `L × {t}` in
common, and `L` is compact.

See more: standard notion (C. Guilbault, Manifolds with non-stable fundamental groups at infinity, 2000)
Convention: `L` and `M` may be any spaces; if `M` has several ends, `L` has several parts. -/
structure IsCollarAtInfinity {L M : Type*} [TopologicalSpace L] [TopologicalSpace M]
    (e : L × ℝ → M) : Prop where
  /-- The map is a homeomorphism onto an open subset. -/
  isOpenEmbedding : Topology.IsOpenEmbedding e
  /-- The tails are closed. -/
  isClosed_tail (t : ℝ) : IsClosed (e '' {p | t ≤ p.2})
  /-- The complements of the open tails are compact. -/
  isCompact_compl_tail (t : ℝ) : IsCompact (e '' {p | t < p.2})ᶜ

end Published3
