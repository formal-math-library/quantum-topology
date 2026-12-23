/-
Functors from the G2 spider to representations of `U_q(g_2)`.
-/
import Canon.FurtherNotions.G2Fundamental
import Canon.QuantumGroup.RankTwoFundamental
import Canon.Skein.Spider.G2Spider
import Canon.Skein.Spider.TensorWord

/-!
# Functors on the G2 spider

A single strand stands for the seven-dimensional fundamental module of `U_q(g_2)`, a double strand
for the fourteen-dimensional one.  The functors are defined on the webs of both kinds of strands
and on the webs of single strands.

## Main definitions

* `FurtherNotions.G2Spider.strandRep q S`: the modules of the strands of `S`.
* `Skein.G2.SpiderFunctor q S`: the linear monoidal functors that send each strand to its module,
  cup and cap to a non-degenerate pairing and its copairing, and do not kill a vertex.
* `Skein.G2.SpiderFunctor.invariant`: the invariant tensor of a web.
-/

open CategoryTheory MonoidalCategory QuantumGroup Skein PlanarWebSignature

noncomputable section

namespace FurtherNotions.G2Spider

open Skein.G2

variable {K : Type} [Field K] (q : Kˣ)

/-- The module of a strand of the G2 webs: the seven-dimensional fundamental module `V` of
`U_q(g_2)` for a single strand and the fourteen-dimensional one, `V₂`, for a double strand.

See more: kuperberg-spiders p.18
See more: kuperberg-spiders p.19
Convention: single and double strands are the page's generators 1 and 2, of which `singleSignature` has the first alone; the modules are at generic q (no root of unity), as for Φ in `SpiderFunctor`. -/
def strandRep [Fact (∀ m : ℕ, m ≠ 0 → q ^ m ≠ 1)] (S : PlanarWebSignature)
    [h : Inhabited ((S = singleSignature) ⊕' (S = signature))] (c : S.Colour) :
    Hopf.FDRep K (Uq K q (RootDatum.rootLattice CartanDatum.typeG2)) :=
  match S, h, c with
  | _, ⟨.inl rfl⟩, _ => QuantumGroup.G2Fundamental.V q
  | _, ⟨.inr rfl⟩, Strand.single => QuantumGroup.G2Fundamental.V q
  | _, ⟨.inr rfl⟩, Strand.double => FurtherNotions.G2Fundamental.V₂ q

end FurtherNotions.G2Spider

namespace Skein.G2

open FurtherNotions.G2Spider (strandRep)

variable {K : Type} [Field K] (q : Kˣ) [Fact (∀ m : ℕ, m ≠ 0 → q ^ m ≠ 1)]

/-- An interpretation of the G2 webs of the signature `S`: a linear monoidal functor from their
spider to representations of `U_q(g_2)`, with identifications of a single strand with `V` and of a
double strand with `V₂`, that kills none of the trivalent vertices.  For `S = signature` these are
the webs of both kinds of strands, whose vertices join three single strands, or two single strands
and a double one; for `S = singleSignature` they are the webs of single strands.  The page's
morphisms for A2 and B2 are `Skein.A2.SpiderFunctor` and `Skein.B2.SpiderFunctor`.

See more: kuperberg-spiders p.19
See more: kuperberg-spiders p.11
See more: kuperberg-spiders p.18
Convention: the page's Φ at generic q (no root of unity); q = 1 is excluded: p. 11 takes the algebraic spider from U_q(g), Theorem 5.1 carries Φ to generic q. `signature` is the source's case, `singleSignature` single strands alone. Cup and cap are a pairing and copairing by the zigzags, normalisation free. Join is ⊗; stitch and rotation use cup and cap. -/
structure SpiderFunctor (S : PlanarWebSignature)
    [h : Inhabited ((S = singleSignature) ⊕' (S = signature))] where
  /-- The functor, on the webs of `S` modulo the relations of their spider. -/
  functor : PlanarWebCategory S (match S, h with
        | _, ⟨.inl rfl⟩ => singleRelations q
        | _, ⟨.inr rfl⟩ => relations q :
      List S.Colour → List S.Colour →
        Set (FreeAlgebra K (List S.Colour × S.Piece × List S.Colour))) ⥤
    Hopf.FDRep K (Uq K q (RootDatum.rootLattice CartanDatum.typeG2))
  /-- Its monoidal structure. -/
  [monoidal : functor.Monoidal]
  /-- It is additive. -/
  [additive : functor.Additive]
  /-- It is linear. -/
  [linear : functor.Linear K]
  /-- The values on strands. -/
  strandIso (c : S.Colour) : functor.obj (PlanarWebCategory.ofColour _ c) ≅ strandRep q S c
  /-- No vertex goes to zero. -/
  map_vertex_ne_zero {i : S.Vertex} : functor.map (PlanarWebCategory.vertex _ i) ≠ 0

/-- The monoidal structure of an interpretation. -/
instance {S : PlanarWebSignature} [Inhabited ((S = singleSignature) ⊕' (S = signature))]
    (Φ : SpiderFunctor q S) :
    Functor.Monoidal (C := no_index (PlanarWebCategory S _)) Φ.functor :=
  Φ.monoidal

/-- An interpretation is additive. -/
instance {S : PlanarWebSignature} [Inhabited ((S = singleSignature) ⊕' (S = signature))]
    (Φ : SpiderFunctor q S) :
    Functor.Additive (C := no_index (PlanarWebCategory S _)) Φ.functor :=
  Φ.additive

/-- An interpretation is linear. -/
instance {S : PlanarWebSignature} [Inhabited ((S = singleSignature) ⊕' (S = signature))]
    (Φ : SpiderFunctor q S) :
    Functor.Linear K (C := no_index (PlanarWebCategory S _)) Φ.functor :=
  Φ.linear

variable {q}

/-- The invariant tensor in `V_s` that an interpretation gives to a web with the boundary word `s`,
a morphism from the trivial module to the tensor product of the modules of its strands.

See more: kuperberg-spiders p.19
Convention: Φ is at generic q, as in `SpiderFunctor`; invariants are the maps out of the trivial module, carried by the identifications of the strands and the monoidal structure of Φ. -/
def SpiderFunctor.invariant {S : PlanarWebSignature}
    [Inhabited ((S = singleSignature) ⊕' (S = signature))] (Φ : SpiderFunctor q S)
    {s : List S.Colour} (c : S.WebClass [] s) :
    𝟙_ (Hopf.FDRep K (Uq K q (RootDatum.rootLattice CartanDatum.typeG2))) ⟶
      tensorWord (strandRep q S) s :=
  Functor.LaxMonoidal.ε Φ.functor ≫
    Φ.functor.map (PlanarWebCategory.ofWebClass (s := 𝟙_ (PlanarWebCategory S _)) (t := ⟨s⟩) c) ≫
      (PlanarWebCategory.wordIso Φ.functor Φ.strandIso s).hom

end Skein.G2

end
