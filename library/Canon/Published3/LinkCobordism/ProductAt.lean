/-
Link cobordisms that are products near a time.
-/
import Canon.Published3.LinkCobordism.Slice

/-!
# Link cobordisms that are products near a time

The last coordinate of `ℝ³ × [0, 1]` is the time.  A link cobordism is a product near each of its
two ends, and it can be cut at every time near which it is a product into two link cobordisms.

## Main definitions

* `Published3.LinkCobordism.IsProductAt S t L`: near the time `t` the link cobordism `S` is the
  product of the link `L` with an interval of times.
-/

open scoped Manifold Topology

namespace Published3.LinkCobordism

/-- Near the time `t` the link cobordism `S` is the **product** of the oriented link `L` with an
interval of times: there is an `ε > 0` such that `L` is the slice of `S` at every time between `t -
ε` and `t + ε`.  So in this part the surface is the set of the points `(x, u)` with `x` on `L`, its
tangent planes contain the direction of the time, and its orientation is that of the product.

See more: glw-annular-khovanov-homology p.39
Convention: (velocity of `L`, vector to later times) is a positive frame; the link may lie anywhere in `ℝ³`, and the time need not be one of the two ends. -/
def IsProductAt {n₀ n₁ n : ℕ}
    {L₀ : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₀}
    {L₁ : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₁}
    (S : Knot.LinkCobordism L₀ L₁) (t : ℝ)
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) : Prop :=
  ∀ᶠ u in 𝓝 t, IsSliceAt S u L

end Published3.LinkCobordism
