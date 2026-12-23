import Canon.Bordism.Basic
import Canon.Surface.Torus

/-!
# The product of a bordism with the circle

An oriented bordism `Y` from `M` to `N` times the circle is an oriented bordism from `M × S¹` to
`N × S¹`. A field theory that is composed with this operation loses one dimension, its reduction
along the circle.

## Main definitions

* `Published3.IsCircleProduct W Y e e'`: the bordism `W` is `Y × S¹`, with its ends identified with
  `M × S¹` and `N × S¹` by `e` and `e'`.
-/

open scoped Manifold ContDiff

namespace Published3

open BordismB

variable {m : ℕ} {M N : ClosedOrientedManifold m} {S S' : ClosedOrientedManifold (m + 1)}

/-- The oriented bordism `W` from `S` to `S'` is the **product `Y × S¹` with the circle** of the
oriented bordism `Y` from `M` to `N`, where `S` stands for `M × S¹` by the diffeomorphism `e` and
`S'` for `N × S¹` by `e'`. This means that an orientation-preserving diffeomorphism `ψ` from `W` to
`Y × S¹` carries the collars of `W` near the ends to the collars of `Y` times the circle: if
`e p = (x, z)`, then `ψ (W.inCollar (t, p)) = (Y.inCollar (t, x), z)` for all small `t`, and
likewise for `e'` and the outgoing collars.

See more: schommer-pries-tori-detect-invertibility p.13
See more: freed-remarks-chern-simons p.20
Convention: the circle is the second factor, with the counterclockwise orientation; the product is determined by `Y`, `e` and `e'` up to the equivalence of bordisms. -/
def IsCircleProduct (W : BordismB S S') (Y : BordismB M N)
    (e : S.carrier ≃ₘ^∞⟮𝓡 (m + 1), (𝓡 m).prod (𝓡 1)⟯ M.carrier × Circle)
    (e' : S'.carrier ≃ₘ^∞⟮𝓡 (m + 1), (𝓡 m).prod (𝓡 1)⟯ N.carrier × Circle) : Prop :=
  ∃ ψ : W.carrier ≃ₘ^∞⟮𝓡∂ (m + 1 + 1), (𝓡∂ (m + 1)).prod (𝓡 1)⟯ Y.carrier × Circle,
    W.orientation.Preserves (Y.orientation.prod Surface.circleOrientation) ψ ∧
    (∃ ε > 0, ∀ (t : EuclideanHalfSpace 1) (p : S.carrier), t.1 0 < ε →
      ψ (W.inCollar (t, p)) = (Y.inCollar (t, (e p).1), (e p).2)) ∧
    ∃ ε > 0, ∀ (t : EuclideanHalfSpace 1) (q : S'.carrier), t.1 0 < ε →
      ψ (W.outCollar (t, q)) = (Y.outCollar (t, (e' q).1), (e' q).2)

end Published3
