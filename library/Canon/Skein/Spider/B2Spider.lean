/-
Kuperberg's B2 spider by generators and relations.
-/
import Canon.QuantumGroup.QNumber
import Canon.Skein.Spider.B2Signature

/-!
# The B2 spider

A B2 web has unoriented single and double strands and trivalent vertices, each on two single
strands and one double strand.  Of the relations the flip says that `H - A` is invariant under
rotation, `H` being a double edge between two vertices and `A` the pairing of its four legs with
the same two pairs; it is what allows a tetravalent vertex (`Canon.Skein.Spider.B2Web`).

## Main definitions

* `Skein.B2.relations q`, `Skein.B2.Spider q`: the spider.
* `Skein.B2.Spider.imposed q`: the relations that hold in it by definition.
-/

universe u

open CategoryTheory PresentedBicategory

namespace Skein.B2

open PlanarWebSignature QuantumGroup

open Strand

/-- A lollipop: a single edge from a vertex to itself, the double strand outside. -/
def lollipopLayers : List signature.Layer :=
  [([], .vertex 0, []), ([], .cap single, [double])]

/-- A bigon of two single edges on a double strand. -/
def bigonLayers : List signature.Layer :=
  [([double], .vertex 2, []), ([], .cap double, [single, single]),
    ([single, single], .vertex 0, []), ([single], .cap single, [single, double]),
    ([], .cap single, [double])]

/-- A triangle of three single edges with three double legs. -/
def triangleLayers : List signature.Layer :=
  [([], .vertex 2, []), ([double, single, single], .vertex 0, []),
    ([double, single], .cap single, [single, double]),
    ([double, single], .vertex 1, [single, double]),
    ([double], .cap single, [double, single, single, double]),
    ([double, double], .cap single, [double])]

/-- The web `H`: two vertices joined by a double edge, pairing four single legs as `12|34`. -/
def hLayers : List signature.Layer :=
  [([], .vertex 0, []), ([single, single, double], .vertex 2, []),
    ([single, single], .cap double, [single, single])]

/-- The pairing `12|34` of four single legs. -/
def aLayers : List signature.Layer :=
  [([], .cup single, []), ([single, single], .cup single, [])]

variable (K : Type u) [CommRing K]

/-- The combination `H - A` that the tetravalent vertex stands for. -/
def crossWeb : signature.Diagram K :=
  layerProd K hLayers - layerProd K aLayers

/-- A combination on four single legs rotated by bending its first leg over to the last place. -/
def rotated (m : signature.Diagram K) : signature.Diagram K :=
  layer (S := signature) K [] (.cup single) [] * whisk K [single] [single] m *
    layer (S := signature) K [] (.cap single) [single, single, single, single]

variable {K} (v : Kˣ)

/-- The local relations of the B2 spider.

See more: kuperberg-spiders p.13
Convention: our `v` is a square root of the source's `q`. -/
inductive Relation : List signature.Colour → List signature.Colour → signature.Diagram K → Prop
  /-- A single loop is `-[2][6]/[3] = -(q⁴ + q² + q⁻² + q⁻⁴)`. -/
  | singleLoop : Relation [] []
      (layer K [] (.cup single) [] * layer K [] (.cap single) [] +
        (((v ^ (4 : ℤ) : Kˣ) : K) + ((v ^ (2 : ℤ) : Kˣ) : K) + ((v ^ (-2 : ℤ) : Kˣ) : K) +
          ((v ^ (-4 : ℤ) : Kˣ) : K)) • 1)
  /-- A double loop is `[5][6]/([2][3]) = q⁶ + q² + 1 + q⁻² + q⁻⁶`. -/
  | doubleLoop : Relation [] []
      (layer K [] (.cup double) [] * layer K [] (.cap double) [] -
        (((v ^ (6 : ℤ) : Kˣ) : K) + ((v ^ (2 : ℤ) : Kˣ) : K) + 1 + ((v ^ (-2 : ℤ) : Kˣ) : K) +
          ((v ^ (-6 : ℤ) : Kˣ) : K)) • 1)
  /-- A lollipop is zero. -/
  | lollipop : Relation [] [double] (layerProd K lollipopLayers)
  /-- An empty bigon is `-(q + q⁻¹)²` times the double strand. -/
  | bigon : Relation [double] [double] (layerProd K bigonLayers + qInt v 2 ^ 2 • 1)
  /-- An empty triangle is zero. -/
  | triangle : Relation [] [double, double, double] (layerProd K triangleLayers)
  /-- Flipping a double edge: `H - A` is invariant under rotation. -/
  | flip : Relation [] [single, single, single, single] (rotated K (crossWeb K) - crossWeb K)

/-- The relations of the B2 spider.

See more: kuperberg-spiders p.13
Convention: our `v` is a square root of the source's `q`, so its `q ^ a` is our `v ^ (2 * a)`. -/
def relations : signature.Relations K := fun s t =>
  {m | Relation v s t m}

/-- Kuperberg's B2 spider: the linear monoidal category whose objects are the words in `1`, `2`
and whose morphisms are the combinations of B2 webs, modulo planar isotopy and the relations of
loops, lollipop, bigon, triangle and the flip of a double edge.

See more: kuperberg-spiders p.13
Convention: the source's `q` is our `v ^ 2` (`v`: `U_v(sp_4)`'s on short roots); any commutative ring, unit; the web space of `s` is Hom from the empty word to `⟨s⟩` in `Skein.PlanarWebCategory`: combinations of webs in a strip modulo isotopy and the relations; join, stitch, rotation are ⊗ and arcs. -/
abbrev Spider : Type :=
  PlanarWebCategory signature (relations v)

/-- The relations imposed in the category of webs to which an object belongs. -/
abbrev relationsAt {S : PlanarWebSignature} {rel : S.Relations K} (_ : PlanarWebCategory S rel) :
    S.Relations K :=
  rel

/-- The relations imposed in the spider, read off at the empty word. -/
abbrev Spider.imposed : signature.Relations K :=
  relationsAt (⟨[]⟩ : Spider v)

end Skein.B2
