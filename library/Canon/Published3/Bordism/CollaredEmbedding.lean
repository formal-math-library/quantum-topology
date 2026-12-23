import Canon.Bordism.Basic
import Mathlib.Geometry.Manifold.SmoothEmbedding

/-!
# Collared embeddings of a bordism

The cobordism category of Galatius, Madsen, Tillmann and Weiss has the closed submanifolds of a
Euclidean space `E` of high dimension as objects.  A morphism is a compact submanifold of the slab
of `E × ℝ` between two heights `a < b` that is a product near the two walls of the slab.  It is the
image of an abstract bordism with collars under an embedding that respects the collars.

## Main definition

* `Published3.IsCollaredEmbedding W a b j`: the map `j` embeds the bordism `W` in the slab between
  the heights `a` and `b`, as a product near the ends.
-/

open scoped Manifold ContDiff

namespace Published3

/-- The map `j` is a **collared embedding** of the bordism `W`, from `M` to `N`, in the slab of
`E × ℝ` between the heights `a` and `b`.  It is a smooth embedding of the compact manifold `W` that
sends the interior of `W` strictly between the two heights and is a product near the two ends:
there are maps `j₀` of `M` and `j₁` of `N` to `E` for which the point of the in-collar over `x` at
the distance `t` from the end goes to `(j₀ x, a + t)`, and the point of the out-collar over `y` at
the distance `t` from the end goes to `(j₁ y, b - t)`, for all sufficiently small `t`.

See more: gmtw-homotopy-type-cobordism p.6
See more: gmtw-homotopy-type-cobordism p.5
Convention: the height is the last coordinate, in the source the first; `E` is any normed space, in the source Euclidean; the source embeds `W` between `0` and `1` and moves it affinely, here the height has speed one in the collars of a slab from `a` to `b`; `W` is oriented; `j₀`, `j₁` are then embeddings. -/
structure IsCollaredEmbedding {m : ℕ} {M N : BordismB.ClosedOrientedManifold m}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (W : BordismB M N) (a b : ℝ)
    (j : W.carrier → E × ℝ) : Prop where
  /-- The slab has a positive width. -/
  lt : a < b
  /-- The map is a smooth embedding. -/
  isSmoothEmbedding : Manifold.IsSmoothEmbedding (𝓡∂ (m + 1)) 𝓘(ℝ, E × ℝ) ∞ j
  /-- The interior of the bordism lies strictly between the two heights. -/
  mem_Ioo : ∀ w, (𝓡∂ (m + 1)).IsInteriorPoint w → (j w).2 ∈ Set.Ioo a b
  /-- Near the incoming end the map is a product. -/
  inCollar : ∃ j₀ : M.carrier → E, ∃ ε : ℝ, 0 < ε ∧ ∀ (t : EuclideanHalfSpace 1) (x : M.carrier),
    t.1 0 < ε → j (W.inCollar (t, x)) = (j₀ x, a + t.1 0)
  /-- Near the outgoing end the map is a product. -/
  outCollar : ∃ j₁ : N.carrier → E, ∃ ε : ℝ, 0 < ε ∧ ∀ (t : EuclideanHalfSpace 1) (y : N.carrier),
    t.1 0 < ε → j (W.outCollar (t, y)) = (j₁ y, b - t.1 0)

end Published3
