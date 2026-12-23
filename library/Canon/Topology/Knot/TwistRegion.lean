/-
The twist number of a link diagram and augmented links.
-/
import Canon.Diagram.Presents
import Canon.Diagram.StripTangle
import Canon.Diagram.TwistRegions

/-!
# The twist number and augmented links

A twist region of a link diagram is a maximal string of bigons, or a single crossing on no bigon:
two strands wound about each other (`Diagram.PD.SameTwistRegion`).  The augmented link of a link
with a chosen diagram has an additional component around each twist region, a crossing circle, and
the full twists of the two strands inside it are taken out, so that at most one crossing is left.
The complement of the link is obtained again by Dehn filling along the crossing circles.

To draw this, the diagram is sliced into rows (`Diagram.IsSliced`) in such a way that every twist
region is a column of equal crossings, one above the other.

## Main definitions

* `twistNumber D`: the number of twist regions of the diagram `D`.
* `IsAugmentedDiagram D D'`: the diagram `D'` is an augmented diagram of `D`.
* `IsAugmentedLink D L'`: the link `L'` in the 3-sphere is an augmented link of the link with the
  diagram `D`.

The double twist knots `K_n`, whose complements are fillings of the complement of the Borromean
rings, are in `Canon/Knot/DoubleTwist.lean` (`Knot.IsDoubleTwist`).
-/

open Diagram
open scoped Manifold

/-- The **twist number** `tw(D)` of a link diagram `D`: the number of its twist regions.  The twist
regions are the classes of crossings that are joined by chains of bigons, so a crossing on no bigon
counts as a twist region, and a diagram without crossings has twist number `0`.

See more: detcherry-kalfagianni-gromov-norm p.21
Convention: the twist regions are those of `Diagram.PD.SameTwistRegion`: every bigon counts, alternating or not; the source asks in addition that the twist regions of its diagrams be alternating. -/
noncomputable def twistNumber (D : PD) : ℕ := Nat.card (Quot D.SameTwistRegion)

namespace ComplementaryLemmas

/-- The rows that draw a crossing circle around two vertical strands.  The circle begins with a
maximum on the left of the two strands, runs to the right over both of them, returns to the left
under both of them, and closes up with a minimum: it bounds a disc that meets each of the two
strands once. -/
def crossingCircle : List (List Elementary) :=
  [[.max, .id, .id], [.id, .crossNeg, .id], [.id, .id, .crossNeg],
    [.id, .id, .crossNeg], [.id, .crossNeg, .id], [.min, .id, .id]]

/-- The word `w` is cut into rows without crossings and `n` columns, a column being formed by equal
crossings of two neighbouring strands, one above the other, with `l` vertical strands on their left
and `r` on their right.  The word `w'` arises from `w` when a crossing circle is drawn around the
two strands of each column and the full twists of the column are taken out: of its `k` crossings
none is kept if `k` is even, and one if `k` is odd. -/
inductive IsAugmentedWord : ℕ → List (List Elementary) → List (List Elementary) → Prop
  /-- The word without rows. -/
  | nil : IsAugmentedWord 0 [] []
  /-- A row without crossings is kept. -/
  | row {n : ℕ} {w w' : List (List Elementary)} (s : List Elementary)
      (hs : ∀ e ∈ s, e.isCross = false) (h : IsAugmentedWord n w w') :
      IsAugmentedWord n (s :: w) (s :: w')
  /-- A column of `k` crossings `e` becomes a crossing circle and at most one crossing `e`. -/
  | column {n : ℕ} {w w' : List (List Elementary)} (l r k : ℕ) (e : Elementary)
      (he : e.isCross = true) (hk : k ≠ 0) (h : IsAugmentedWord n w w') :
      IsAugmentedWord (n + 1) ((List.replicate k [e]).map (Sliced.pad l r) ++ w)
        ((crossingCircle ++ List.replicate (k % 2) [e]).map (Sliced.pad l r) ++ w')

end ComplementaryLemmas

/-- The diagram `D'` is an **augmented diagram** of the link diagram `D`: it arises from `D` when a
crossing circle is added around each twist region and the twist region is replaced by two parallel
strands with at most one crossing.  Full twists are taken out, so a crossing is left exactly in
the twist regions with an odd number of crossings, and it is one of the crossings that were there,
with the same strand on top.

The diagram `D` is drawn as a word of rows in which every twist region is one column of equal
crossings: the word has as many columns as `D` has twist regions.  In particular the twist regions
of a diagram with an augmented diagram are alternating.  The two strands of a twist region with
several crossings are those that wind about each other; through a single crossing a column can be
drawn in two directions, and both ways of placing the crossing circle are allowed.

See more: detcherry-kalfagianni-gromov-norm p.21
See more: purcell-hyperbolic-knot-theory p.147
Convention: diagrams are codes up to relabelling, `D` being drawn as a sliced diagram with upright twist regions; the crossing left in a twist region with an odd number of crossings is one of its own crossings. -/
def IsAugmentedDiagram (D D' : PD) : Prop :=
  ∃ w w' : List (List Elementary), IsSliced w 0 0 ∧
    ComplementaryLemmas.IsAugmentedWord (twistNumber D) w w' ∧
      D.Iso (Sliced.toPD w) ∧ D'.Iso (Sliced.toPD w')

/-- The link `L'` in the 3-sphere is an **augmented link** of the link with the diagram `D`: it has
an augmented diagram of `D`, for some direction of its components.

See more: detcherry-kalfagianni-gromov-norm p.21
Convention: links are taken up to isotopy; a twist region with a single crossing leaves the choice between two crossing circles, so a diagram with such a twist region may have several augmented links. -/
def IsAugmentedLink (D : PD) {n : ℕ}
    (L' : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) : Prop :=
  ∃ (D' : PD) (o : D'.Orientation), IsAugmentedDiagram D D' ∧ D'.IsDiagramOfSphere o L'
