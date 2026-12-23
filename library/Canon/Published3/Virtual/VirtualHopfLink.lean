/-
The virtual Hopf link.
-/
import Canon.Lemmas.Virtual.DiagramExamples

/-!
# The virtual Hopf link

Replacing one of the two crossings of the Hopf link by a virtual crossing gives the simplest
virtual link that is not classical.

## Main definitions

* `Published3.virtualHopfLink`: the virtual Hopf link, with a classical crossing of either sign.
-/

namespace Published3

/-- The **virtual Hopf link** with a classical crossing of sign `ε`: two round circles in the plane
that meet in two points, one of them a classical crossing of sign `ε` and the other a virtual
crossing.  It is drawn as the closure of the virtual braid `σ₁ v₁` for `ε = 1` and of `σ₁⁻¹ v₁` for
`ε = -1`, directed along the braid.

See more: carter-kamada-saito-stable-equivalence p.7
See more: boden-karimi-classical-results-alternating p.5
See more: dye-kauffman-virtual-crossing-number p.8
Convention: the first source draws both signs, the second the positive link, the third the negative one. -/
def virtualHopfLink (ε : ℤˣ) : Virtual.OrientedDiagram :=
  if ε = 1 then Virtual.Witnesses.mixedBigon else Virtual.virtualHopf

end Published3
