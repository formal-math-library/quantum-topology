/-
Colourings of the regions of a link diagram by a set on which a symmetric quandle acts.
-/
import Canon.Diagram.Isthmus
import Canon.Diagram.Reduced
import Canon.Published2.SymmetricQuandle.Colouring

/-!
# Colourings of the regions of a link diagram

Let the arcs of an unoriented link diagram be coloured by a quandle with a good involution.  If the
quandle acts on a set `Y`, the regions of the diagram may be coloured by elements of `Y` in such a
way that the colour of an arc carries the colour of the region on one side of the arc to that of the
region on the other side.  A colouring of the arcs and of the regions is a shadow colouring.  The
diagrams are connected, since the code of a diagram does not tell in which regions of one connected
piece the other pieces lie.

## Main definitions

* `Published2.SymmetricQuandle.SetAction ρ Y`: the actions of a symmetric quandle on a set `Y`.
* `Published2.SymmetricQuandle.RegionColouring hD C A`: the colourings of the regions.
-/

open Quandles Diagram

namespace Published2.SymmetricQuandle

variable {X : Type*} [Quandle X]

/-- An *action of a symmetric quandle* `(X, ρ)` on a set `Y`: every `x : X` permutes `Y`,
`r ↦ r · x`, with `r · ρ x · x = r` and `r · y · (x * y) = r · x · y`.  This is an action from the
right of the associated group of `(X, ρ)`, in which `x * y = y⁻¹ x y` and `ρ x = x⁻¹`.  A set with
such an action is an `(X, ρ)`-set.

See more: standard notion (Kamada and Oshiro, Homology groups of symmetric quandles and cocycle invariants of links and surface-links)
Convention: `x * y` is written `y ◃ x`, and `r · x` is `toPerm x r`. -/
structure SetAction (ρ : GoodInvolution X) (Y : Type*) where
  /-- The permutation `r ↦ r · x`. -/
  toPerm : X → Equiv.Perm Y
  /-- The image of an element under the involution acts as the inverse. -/
  map_good : ∀ x, toPerm (ρ x) = (toPerm x)⁻¹
  /-- The operation of the quandle acts as conjugation. -/
  map_act : ∀ x y, toPerm (y ◃ x) = toPerm y * toPerm x * (toPerm y)⁻¹

/-- A *colouring of the regions* of a connected unoriented link diagram `D` by a set `Y` on which a
symmetric quandle acts, for a colouring `C` of its arcs.  If an arc with one of its two directions
has the colour `x` and the region on its right has the colour `r`, the region on its left has the
colour `r · x`.

A region is coloured at its corners: the corner at a dart lies on the right of the arc that leaves
the crossing there.

See more: standard notion (Kamada and Oshiro, Homology groups of symmetric quandles and cocycle invariants of links and surface-links)
See more: kamada-knot-invariants-derived p.8
Convention: the second source has the case of an oriented diagram whose arcs and regions are coloured by one quandle, with `r · x = r * x`; a direction stands for the normal to its left; the diagram is connected, since its code does not tell how several pieces lie in the plane; for a circle without crossings the region on its right in the fixed direction is coloured. -/
@[ext]
structure RegionColouring {D : PD} (hD : D.IsConnected) {ρ : GoodInvolution X} (C : Colouring D ρ)
    {Y : Type*} (A : SetAction ρ Y) where
  /-- The colour of the region with a given corner. -/
  corner (d : D.Dart) : Y
  /-- The colour of the region on the right of a component without crossings. -/
  loop (i : Fin D.loops) : Y
  /-- The corners of a region have the same colour. -/
  corner_next : ∀ d, corner (D.nextCorner d) = corner d
  /-- The rule for the two sides of an arc. -/
  corner_edge : ∀ d, corner (D.edge d) = A.toPerm (C.dart d) (corner d)

end Published2.SymmetricQuandle
