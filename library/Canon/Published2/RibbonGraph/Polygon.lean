import Canon.Published2.RibbonGraph.Permutations
import Mathlib.Algebra.Group.Units.Equiv
import Mathlib.Data.ZMod.Defs
import Mathlib.Data.ZMod.Basic

/-!
# Polygons with their sides glued in pairs

A closed oriented surface arises from a polygon by gluing its sides in pairs. The glued sides form a
graph on the surface whose complement is the interior of the polygon: a ribbon graph with one face.

## Main definitions

* `Published2.RibbonGraph.polygon τ`: the ribbon graph of the polygon whose side `i` is glued to the
  side `τ i`.
-/

namespace Published2.RibbonGraph

/-- The rotation around the corners of a polygon with `m` sides whose side `i` is glued to the side
`τ i` with its direction reversed. At the corner between the sides `i - 1` and `i` it takes the
beginning of the side `i` across the polygon to the end of the side `i - 1`, which is glued to the
beginning of the side `τ (i - 1)`. -/
def cornerRotation {m : ℕ} (τ : Equiv.Perm (ZMod m)) : Equiv.Perm (ZMod m) :=
  τ * (Equiv.addRight 1)⁻¹

/-- The graph that the sides of a polygon with `m` sides form in the closed oriented surface which
arises when the sides are glued in pairs, as a ribbon graph. The sides are numbered by `ZMod m` in
the order in which the boundary of the polygon passes them, with the polygon on the left, and the
side `i` is glued to the side `τ i` with its direction reversed. The half-edge `i` is the beginning
of the side `i`, and the half-edges at a vertex follow each other by `cornerRotation τ`.

See more: standard textbooks
Convention: sides are glued with opposite directions, so that the surface is oriented; it is connected, and the number of vertices depends on the gluing. -/
def polygon {m : ℕ} [NeZero m] (τ : Equiv.Perm (ZMod m)) (h : ∀ i, τ (τ i) = i)
    (h' : ∀ i, τ i ≠ i) : Combinatorics.RibbonGraph (Vertex (cornerRotation τ)) (ZMod m) :=
  ofPerms (cornerRotation τ) τ h h'

end Published2.RibbonGraph
