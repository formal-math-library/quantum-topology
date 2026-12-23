/-
Labelled annular tangles, after V. F. R. Jones, Planar algebras I, section 1.
-/
import Canon.PlanarAlgebra.LabelledTangles
import Canon.PlanarAlgebra.Annular

/-!
# Labelled annular tangles

An annular tangle is the part of a planar network in the annulus between an inner box and an
outer box; it surrounds the tangles that are put into its inner box.  Its boxes are labelled as
those of a labelled tangle: every `i`-box carries an element of `L i`.

## Main definitions

* `PlanarAlgebraB.LabelledAnnularTangle`: the labelled annular tangles.
-/

universe u

namespace PlanarAlgebraB

/-- The labelled annular `j`–`k` tangles on the sets of labels `L i`, up to isotopy fixing the
two boundaries: the part of a labelled planar network in the annulus between an inner box with
`j` marked points on each of its top and bottom edges and an outer box with `k`.  The network
crosses the two boundaries at the marked points only, and the regions at the far left of the
two boxes are positively oriented.

The labelling is that of `LabelledTangle`: every `i`-box of the network carries a label from `L i`,
so that there are no boxes of the sizes without labels.  With all `L i` empty these are the annular
tangles made of strings and closed loops.  The source's sets of labels are `L 1`, `L 2`, …; here the
0-boxes are labelled by `L 0`, and the source's case is that of an empty `L 0`.

An annular tangle surrounds the tangles that are put into its inner box, by
`AnnularTangle.act`.

See more: jones-planar-algebras-i p.16
Convention: every box has a label, where Definition 1.3 asks for a label only on boxes of the sizes that have some: annular tangles without labels act on every planar algebra, so that they have no boxes; `L 0` labels the 0-boxes; the classes under isotopy fixing both boundaries are taken, in generic position. -/
abbrev LabelledAnnularTangle (L : ℕ → Type u) (j k : ℕ) : Type u :=
  AnnularTangle L j k

end PlanarAlgebraB
