/-
Composing spaces.
-/
import Canon.Published3.Manifold3.TorusEnds

/-!
# Composing spaces

A composing space is the product of the circle and a disc with holes.  Without its boundary it is
the product of the circle and the plane without as many points, a 3-manifold with torus ends.

## Main definition

* `Published3.TorusEndedManifold.ComposingSpace E n`: the structures of a composing space with `n`
  holes on the manifold `E`.
-/

namespace Published3.TorusEndedManifold

open Filter
open scoped Manifold ContDiff Topology

universe u v

/-- The structure of a **composing space** with `n` holes on the 3-manifold `E` with torus ends: an
identification of `E` with the product of the circle and the plane without `n` points, which stand
for the holes.  The ends of `E` are parametrised along the product: the first circle of an end is
the circle factor, and the second one runs counterclockwise around a hole or, at the outer end,
around all of them.

With no hole, `E` is an open solid torus; with one hole it is a thickened torus, and with two holes
it is the product of the circle and a pair of pants.

See more: budney-jsj-knot-complements p.8
See more: budney-jsj-knot-complements p.10
Convention: the manifold of the source, which has no exceptional fibres, without its boundary tori; each of them is replaced by an open end, whose circles of constant radius shrink to a hole or grow to infinity; the orientation of the manifold is arbitrary. -/
structure ComposingSpace {κ : Type v} (E : TorusEndedManifold.{u} κ) (n : ℕ) where
  /-- The holes. -/
  hole : Fin n ↪ ℂ
  /-- The coordinates in the product of the circle and the plane. -/
  coord : E.carrier → Circle × ℂ
  /-- Distinct points have distinct coordinates. -/
  injective_coord : Function.Injective coord
  /-- The coordinates are smooth, as is their inverse. -/
  isLocalDiffeomorph_coord : IsLocalDiffeomorph (𝓡 3) ((𝓡 1).prod 𝓘(ℝ, ℂ)) ∞ coord
  /-- The coordinates take all values off the holes. -/
  range_coord : Set.range coord = {x | ∀ j, x.2 ≠ hole j}
  /-- The outer end and the ends at the holes, as ends of `E`. -/
  endEquiv : Option (Fin n) ≃ κ
  /-- The outer end consists of circles about the origin that grow to infinity. -/
  coord_outerEnd : ∃ r : ℝ → ℝ, Tendsto r atTop atTop ∧ ∀ u v t,
    coord (E.torusEnd (endEquiv none) ((u, v), t)) = (u, r t • (v : ℂ))
  /-- The end at a hole consists of circles about the hole that shrink to it. -/
  coord_holeEnd (j : Fin n) : ∃ r : ℝ → ℝ, Tendsto r atTop (𝓝[>] 0) ∧ ∀ u v t,
    coord (E.torusEnd (endEquiv (some j)) ((u, v), t)) = (u, hole j + r t • (v : ℂ))

end Published3.TorusEndedManifold
