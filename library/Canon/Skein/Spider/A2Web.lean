/-
Non-elliptic A2 webs.
-/
import Canon.Skein.Spider.A2Spider

/-!
# Non-elliptic webs of the A2 spider

A web is non-elliptic when none of the left sides of the three relations can be found in it.  The
non-elliptic webs are the basis webs of the spider.

## Main definitions

* `Skein.A2.IsNonElliptic`: webs up to isotopy without loop, bigon face or square face.
* `Skein.A2.basisWeb v`: a non-elliptic web as an element of its web space.
-/

universe u

open CategoryTheory MonoidalCategory PresentedBicategory

namespace Skein.A2

open PlanarWebSignature

variable {K : Type u} [CommRing K] (v : Kˣ)

/-- A web up to isotopy is non-elliptic when no web in its class has a loop, a bigon face or a
square face, that is, contains one of the left sides of the three relations.  For the webs from the
empty word to `s` these are the basis webs `B(s)` of the source: the classes correspond to the
non-elliptic bipartite trivalent graphs in the disc up to isotopy relative to the boundary, each web
to its drawing (`Skein.A2.exists_equiv_a2BasisWeb`).  Such a web is non-elliptic when each internal
face has at least six sides (`Skein.A2.isNonElliptic_iff_sides`).

See more: kuperberg-spiders p.12
Convention: a closed component without loop has a bigon or square face, so webs with closed components are elliptic. -/
def IsNonElliptic {s t : List signature.Colour} (c : signature.WebClass s t) : Prop :=
  ∀ d : signature.Web s t, Quot.mk _ d = c → ∀ e : ℤˣ,
    ¬ Contains d (loop e) ∧ ¬ Contains d (bigon e) ∧ ¬ Contains d (square e)

/-- The element of the web space `W(s)` given by a non-elliptic web with ends `s`: the web space is
the space of morphisms of the spider from the unit, the empty word, to `s`.  These elements are a
basis of it, whatever the ring and the parameter (`Skein.A2.exists_basis_basisWeb`), and they are
numbered by the graphs in the disc that the source calls basis webs
(`Skein.A2.exists_equiv_a2BasisWeb`).

See more: kuperberg-spiders p.12
Convention: `W(s)` is `Hom(𝟙, s)` in a strip, `s` read left to right on the top line, a mirror of the source's counter-clockwise order (relations are symmetric); any commutative ring for the ground field; at a parameter that is no root of unity the basis webs freely span. -/
def basisWeb {s : List signature.Colour}
    (c : {c : signature.WebClass [] s // IsNonElliptic c}) :
    𝟙_ (Spider v) ⟶ ⟨s⟩ :=
  PlanarWebCategory.ofWebClass c.1

end Skein.A2
