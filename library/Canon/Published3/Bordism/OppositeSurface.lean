/-
The opposite of an extended surface.
-/
import Canon.Bordism.ThreeDimExtendedTQFT

/-!
# The opposite of an extended surface

An extended surface is a closed oriented surface with a Lagrangian subspace.  Its opposite has the
other orientation and the same subspace.

## Main definitions

* `Published3.ExtendedSurface.opposite S`: the opposite `-S` of an extended surface `S`.
-/

noncomputable section

namespace Published3

/-- The **opposite** `-S` of an extended surface `S`: the surface of `S` with the opposite
orientation, together with the same Lagrangian subspace.

See more: frs-tft-construction-rcft p.23
See more: bcgp-non-semisimple-tqft p.10
See more: andersen-ueno-rt-from-cft p.5
Convention: extended surfaces without arcs, marked points and cohomology classes; the intersection form of `-S` is the negative of that of `S`, so the subspace is Lagrangian for it too. -/
def ExtendedSurface.opposite (S : BordismB.ExtendedSurface) : BordismB.ExtendedSurface :=
  S.reverse

end Published3
