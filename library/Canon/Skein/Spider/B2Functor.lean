/-
Functors from the B2 spider to representations of `U_q(sp_4)`.
-/
import Canon.QuantumGroup.RankTwoFundamental
import Canon.Skein.Spider.B2Web
import Canon.Skein.Spider.TensorWord

/-!
# Functors on the B2 spider

The label `1` stands for the four-dimensional fundamental module of `U_q(sp_4)` and the label `2`
for the five-dimensional one.

## Main definitions

* `Skein.B2.strandRep q`: `V₁` or `V₂`, by the label.
* `Skein.B2.SpiderFunctor q`: the linear monoidal functors with these values on labels that do
  not kill the vertex.
* `Skein.B2.SpiderFunctor.invariant`: the invariant tensor of a basis web.
-/

open CategoryTheory MonoidalCategory QuantumGroup

namespace Skein.B2

open PlanarWebSignature

noncomputable section

variable {K : Type} [Field K] (q : Kˣ) [Fact (∀ m : ℕ, m ≠ 0 → q ^ m ≠ 1)]

/-- The module of a label: `V₁` for a single strand and `V₂` for a double strand.

See more: kuperberg-spiders p.11 -/
def strandRep : signature.Colour → Hopf.FDRep K (Uq K q (RootDatum.rootLattice CartanDatum.typeB2))
  | Strand.single => B2Fundamental.V₁ q
  | Strand.double => B2Fundamental.V₂ q

/-- An interpretation of B2 webs: a linear monoidal functor from the spider to representations
of `U_q(sp_4)` with identifications of the labels with the two fundamental modules that does
not kill the trivalent vertex. The zigzags make the images of cup and cap perfect pairings, and
normalisations are free; the vertex is non-zero in every position.

See more: kuperberg-spiders p.19
See more: kuperberg-spiders p.11
Convention: the page's Φ at generic q (no root of unity) with U_q(sp_4) in place of sp(4) at q = 1, which is excluded: p. 11 takes the algebraic spider from U_q(g), Theorem 5.1 carries Φ to generic q. Join is ⊗; stitch and rotation use the images of cup and cap; normalisations are free. -/
structure SpiderFunctor where
  /-- The functor. -/
  functor : Spider q ⥤ Hopf.FDRep K (Uq K q (RootDatum.rootLattice CartanDatum.typeB2))
  /-- Its monoidal structure. -/
  [monoidal : functor.Monoidal]
  /-- It is additive. -/
  [additive : functor.Additive]
  /-- It is linear. -/
  [linear : functor.Linear K]
  /-- The values on labels. -/
  strandIso (c : signature.Colour) : functor.obj (PlanarWebCategory.ofColour _ c) ≅ strandRep q c
  /-- The vertex does not go to zero. -/
  map_vertex_ne_zero (i : signature.Vertex) :
    functor.map (PlanarWebCategory.vertex (relations q) i) ≠ 0

/-- The monoidal structure of an interpretation. -/
instance (Φ : SpiderFunctor q) : Φ.functor.Monoidal :=
  Φ.monoidal

/-- An interpretation is additive. -/
instance (Φ : SpiderFunctor q) : Φ.functor.Additive :=
  Φ.additive

/-- An interpretation is linear. -/
instance (Φ : SpiderFunctor q) : Φ.functor.Linear K :=
  Φ.linear

variable {q}

/-- The invariant tensor in `V(s)` that an interpretation gives to a web of the B2 spider with
the ends `s`, the web drawn with tetravalent vertices allowed.

See more: kuperberg-spiders p.19
Convention: a tetravalent vertex is the combination `H` less a pair of arcs of the B2 spider, and an invariant of `V(s)` is a morphism from the trivial module. -/
def SpiderFunctor.invariant (Φ : SpiderFunctor q) {s : List signature.Colour}
    (c : extendedSignature.WebClass [] s) :
    𝟙_ (Hopf.FDRep K (Uq K q (RootDatum.rootLattice CartanDatum.typeB2))) ⟶
      tensorWord (strandRep q) s :=
  Functor.LaxMonoidal.ε Φ.functor ≫ Φ.functor.map (expandClass q c : (⟨[]⟩ : Spider q) ⟶ ⟨s⟩) ≫
    (PlanarWebCategory.wordIso Φ.functor Φ.strandIso s).hom

end

end Skein.B2
