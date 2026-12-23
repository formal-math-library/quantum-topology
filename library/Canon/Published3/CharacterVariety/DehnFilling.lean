import Canon.CharacterVariety.Abelian

/-!
# Characters of a Dehn filling

The exterior of a knot with group `G` has the Dehn filling of slope `p/q`, whose group is the
quotient of `G` by the element `s = m^p ℓ^q`, for the meridian `m` and the longitude `ℓ`. The
characters of the filled manifold form the closed subset of the characters of `G` that is cut out
by the equations `t_{g s} = t_g` between trace functions.

## Main definitions

* `Published3.CharacterVariety.fillingCharacters s`: the characters of the filling along `s`.
* `Published3.CharacterVariety.abelianFillingCharacters s`: the abelian ones.
-/

namespace Published3.CharacterVariety

open _root_.CharacterVariety

variable {G : Type*} [Group G]

/-- The characters of the **Dehn filling** along `s`: those characters of the group `G` in `SL₂(ℂ)`
at which the trace functions of `g s` and `g` agree for all `g` in `G`. For the group of a knot and
`s = m^p ℓ^q` these are the characters of the Dehn filling of slope `p/q`.

See more: standard textbooks
See more: detcherry-kalfagianni-sikora-small-manifolds p.19
Convention: `G` is any group and `s` any element of it; the source takes the group of a knot and the element of a slope. -/
def fillingCharacters (s : G) : Set (characterSet G) :=
  {χ | ∀ g : G, traceFunction (g * s) χ = traceFunction g χ}

/-- The **abelian characters of the Dehn filling** along `s`: its characters that are characters of
representations of `G` with commutative image.

See more: detcherry-kalfagianni-sikora-small-manifolds p.36
Convention: `G` is any group and `s` any element of it; the source takes the group of a knot and the element of a slope. -/
def abelianFillingCharacters (s : G) : Set (characterSet G) :=
  fillingCharacters s ∩ abelianCharacters G

end Published3.CharacterVariety
