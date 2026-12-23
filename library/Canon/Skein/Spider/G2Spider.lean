/-
Kuperberg's G2 spider.
-/
import Canon.Skein.Spider.G2Web

/-!
# The G2 spider

The source's list of relations gives no value to a face with a double leg, although it counts such a
face as reducible when its angles are small.  The spider on both strand types also imposes the
values of the two smallest of these faces.  The invariant tensors of representations force both, and
the values of the other reducible faces with double legs follow where `q + 2 + q⁻¹` and the
denominators of the expansion of a double edge are units.

## Main definitions

* `Skein.G2.faceRelations q`: the relations of the spider on both strand types.
* `Skein.G2.Spider q`: the spider on both strand types.
* `Skein.Spider q`: the spider of ordinary trivalent graphs, whose web spaces are those of the
  strand type `1`.
* `Skein.G2.Spider.imposedBoth q`, `Skein.G2.Spider.imposed q`: the relations that hold in them by
  definition.
-/

universe u

open CategoryTheory

namespace Skein

open G2 PlanarWebSignature

variable {K : Type u} [CommRing K] (v : Kˣ)

/-- The local relations of the G2 spider on both strand types: the relations (4), and the values of
the monogon and of the bigon whose legs are double.

The last two are not in the source's list (4), which has no relation for a face with a double leg.
By p. 15 such faces reduce as well, since the webs without small faces are a basis.

See more: kuperberg-spiders p.15
See more: kuperberg-spiders p.14
Convention: two relations are added to (4), for faces with double legs, which reduce by p.15; our `v` squares to the source's `q`. -/
inductive G2.FaceRelation :
    List signature.Colour → List signature.Colour → signature.Diagram K → Prop
  /-- The relations (4). -/
  | relation {s t : List signature.Colour} {m : signature.Diagram K} (h : m ∈ relations v s t) :
      FaceRelation s t m
  /-- A face with one side and a double leg is zero. -/
  | doubleMonogon : FaceRelation [] [Strand.double] (layerProd K (faceLayers [Strand.double]))
  /-- A face with two sides and two double legs is a multiple of a double strand. -/
  | doubleBigon : FaceRelation [] [Strand.double, Strand.double]
      (layerProd K (faceLayers [Strand.double, Strand.double]) -
        (power v 2 + 2 + power v (-2)) • layerProd K [([], .cup Strand.double, [])])

/-- The relations of the G2 spider on both strand types, as sets of combinations of webs. -/
def G2.faceRelations : signature.Relations K := fun s t =>
  {m | FaceRelation v s t m}

/-- Kuperberg's G2 spider: the linear monoidal category whose objects are the words in the two
strand types, and whose morphisms are the combinations of unoriented trivalent webs of single and
double strands modulo planar isotopy, the eight relations (4) and those of the monogon and the bigon
with double legs.

See more: kuperberg-spiders p.14
Convention: two relations are added to (4), for faces with double legs, which reduce by p.15; `q` is our `v ^ 2`; any commutative ring, unit (the last of (4) is imposed where its two denominators are units); where the signs are ambiguous, we take the consistent ones; `W(k)` is Hom from `∅` to `k` strands, webs in a strip. -/
protected abbrev G2.Spider : Type :=
  PlanarWebCategory signature (faceRelations v)

/-- The G2 spider on single strands: the linear monoidal category whose objects are the numbers of
strands, and whose morphisms are the combinations of planar trivalent graphs modulo planar isotopy
and the relations of the spider that speak of single strands only: the loop and the faces with one
to five sides.

See more: kuperberg-spiders p.14
See more: kuperberg-spiders p.15
See more: kuperberg-spiders p.31
Convention: the standard special setting of ordinary trivalent graphs, that of Kuperberg's G2 link invariant: ends of type `1`, where double edges are internal and are expanded by the last relation of (4), so nothing is lost: for generic `q` a full subcategory of the spider of both types; `q` is our `v ^ 2`. -/
abbrev Spider : Type :=
  PlanarWebCategory singleSignature (singleRelations v)

/-- The relations imposed in the category of webs to which an object belongs. -/
abbrev G2.relationsAt {S : PlanarWebSignature} {rel : S.Relations K} (_ : PlanarWebCategory S rel) :
    S.Relations K :=
  rel

/-- The relations imposed in the spider on single strands, read off at the empty word. -/
abbrev G2.Spider.imposed : singleSignature.Relations K :=
  relationsAt (⟨[]⟩ : Spider v)

/-- The relations imposed in the spider on both strand types, read off at the empty word. -/
abbrev G2.Spider.imposedBoth : signature.Relations K :=
  relationsAt (⟨[]⟩ : G2.Spider v)

end Skein
