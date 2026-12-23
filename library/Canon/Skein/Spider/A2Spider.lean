/-
Kuperberg's A2 spider: the presentation.
-/
import Canon.QuantumGroup.QNumber
import Canon.Skein.Spider.A2Signature

/-!
# The A2 spider by generators and relations

An A2 web has oriented strands and trivalent vertices, each a source or a sink.  The relations
evaluate an oriented loop to `[3]`, an empty bigon to `-[2]` times a strand and an empty square to
the sum of the two planar pairings of its legs.  The spider is the category of webs with these
relations imposed.

## Main definitions

* `Skein.A2.relations v`: the three relations, in both orientations.
* `Skein.A2.Spider v`: the spider.
* `Skein.A2.Spider.HasValue v d c`: the value of a web in it.
-/

universe u

open CategoryTheory MonoidalCategory PresentedBicategory

namespace Skein.A2

open PlanarWebSignature QuantumGroup

/-- A loop whose left side is the strand `e`. -/
def loopLayers (e : ℤˣ) : List signature.Layer :=
  [([], .cup e, []), ([], .cap e, [])]

/-- A bigon on a strand `e`, between a vertex `-e` and a vertex `e`. -/
def bigonLayers (e : ℤˣ) : List signature.Layer :=
  [([e], .vertex (-e), []), ([], .cap e, [-e, -e]),
    ([-e, -e], .vertex e, []), ([-e], .cap (-e), [e, e]),
    ([], .cap (-e), [e])]

/-- A square whose four legs, all upwards, read `e, -e, e, -e`: two copies of the vertex pair
`e`, `-e` joined by an edge, one inside the other, and two further edges. -/
def squareLayers (e : ℤˣ) : List signature.Layer :=
  [([], .vertex e, []), ([e, e, e], .vertex (-e), []),
    ([e, e], .cap e, [-e, -e]),
    ([e, e], .vertex (-e), [-e, -e]),
    ([e, e, -e, -e, -e], .vertex e, [-e, -e]),
    ([e, e, -e, -e], .cap (-e), [e, e, -e, -e]),
    ([e], .cap e, [-e, e, e, -e, -e]),
    ([e, -e, e], .cap e, [-e])]

/-- The loop is a web from the empty word to itself. -/
theorem loopLayers_isWeb (e : ℤˣ) : signature.IsWeb [] [] (loopLayers e) := by
  rcases Int.units_eq_one_or e with rfl | rfl <;> (repeat' constructor)

/-- The bigon is a web on one strand. -/
theorem bigonLayers_isWeb (e : ℤˣ) : signature.IsWeb [e] [e] (bigonLayers e) := by
  rcases Int.units_eq_one_or e with rfl | rfl <;> (repeat' constructor)

/-- The square is a web with four legs of alternating signs. -/
theorem squareLayers_isWeb (e : ℤˣ) :
    signature.IsWeb [] [e, -e, e, -e] (squareLayers e) := by
  rcases Int.units_eq_one_or e with rfl | rfl <;> (repeat' constructor)

/-- The loop. -/
def loop (e : ℤˣ) : signature.Web [] [] :=
  ⟨loopLayers e, loopLayers_isWeb e⟩

/-- The bigon. -/
def bigon (e : ℤˣ) : signature.Web [e] [e] :=
  ⟨bigonLayers e, bigonLayers_isWeb e⟩

/-- The square. -/
def square (e : ℤˣ) : signature.Web [] [e, -e, e, -e] :=
  ⟨squareLayers e, squareLayers_isWeb e⟩

variable {K : Type u} [CommRing K] (v : Kˣ)

/-- The three local relations of the A2 spider, each in both orientations.

See more: kuperberg-spiders p.12
Convention: our `v` is the source's `q ^ (1/2)`. -/
inductive Relation : List signature.Colour → List signature.Colour → signature.Diagram K → Prop
  /-- A loop is `[3]`. -/
  | loop (e : ℤˣ) : Relation [] [] (layerProd K (loopLayers e) - qInt v 3 • 1)
  /-- An empty bigon is `-[2]` times a strand. -/
  | bigon (e : ℤˣ) : Relation [e] [e] (layerProd K (bigonLayers e) + qInt v 2 • 1)
  /-- An empty square is the sum of the two planar pairings of its legs. -/
  | square (e : ℤˣ) : Relation [] [e, -e, e, -e]
      (layerProd K (squareLayers e) -
        layer K [] (.cup e) [] * layer K [e, -e] (.cup e) [] -
        layer K [] (.cup e) [] * layer K [e] (.cup (-e)) [-e])

/-- The relations of the A2 spider: in each pair of boundary words, the combinations of webs that
its three local relations set to zero.

See more: kuperberg-spiders p.12
Convention: in a strip, for the two orientations of each picture; isotopy is imposed by the category; our `v` is the source's `q ^ (1/2)`. -/
def relations : signature.Relations K := fun s t =>
  {m | Relation v s t m}

/-- Kuperberg's A2 spider at the parameter `v`: the linear monoidal category whose objects are
the sign words and whose morphisms are the combinations of oriented trivalent webs with sources
and sinks, modulo planar isotopy and the loop, bigon and square relations.  This is the source's
definition by `Skein.A2.exists_linearEquiv_webSpace_iff`: the morphisms out of the empty word are
the formal combinations of the non-elliptic webs, and the value of every other web is the one that
the source's rules for a loop, a bigon and a square give it.

See more: kuperberg-spiders p.12
Convention: a sign is that of the strand read upwards, `1` for up; webs live in a strip, a web space of the source being the morphisms out of the empty word; each relation in both orientations; our `v` is the source's `q ^ (1/2)`; any commutative ring and unit. -/
abbrev Spider : Type :=
  PlanarWebCategory signature (relations v)

/-- In the spider a web with equal ends is `c` times its straight strands. -/
def Spider.HasValue {s : List signature.Colour} (d : signature.Web s s) (c : K) : Prop :=
  (PlanarWebCategory.homMk (layerProd K d.1) (prod_mem_cells d.2) : (⟨s⟩ : Spider v) ⟶ ⟨s⟩) =
    c • 𝟙 (⟨s⟩ : Spider v)

end Skein.A2
