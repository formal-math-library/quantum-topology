import Canon.RepresentationTheory.Soergel.Diagrammatic.Graph

universe u

open CategoryTheory MonoidalCategory

namespace CoxeterMatrix

variable {B : Type u} {M : CoxeterMatrix B} {k h : Type*} [CommRing k] [AddCommGroup h]
  [Module k h] [Module.Free k h] [Module.Finite k h] {P : M.Realization k h}
  {C : Type*} [Category C] [MonoidalCategory C] [Preadditive C] [Linear k C]

/-- `e` is a simple twist of `d` as morphisms of a category with Soergel generators `G` (graphs
paired with their bottom and top words): some graph `d'` with the value `d.eval G` and some graph
`e'` with the value `e.eval G` are related by a simple twist, `e'` being `d'` with one cap or cup
layer added on the right or left (`PlanarGraph.SimpleTwist`). It reaches only the morphisms
denoted by graphs, not their linear combinations. A series of such steps makes two graphs twists
of each other (`PlanarGraph.IsTwist`).
See more: Elias–Khovanov, *Diagrammatics for Soergel categories*, Remark 3.1.
Catalogue: rt-def-twist-diagrammatic-morphism. -/
def PlanarGraph.SimpleTwistIn (G : P.SoergelGenerators C)
    (d e : (a : List B) × (b : List B) ×
      M.PlanarGraph (SymmetricAlgebra k (Module.Dual k h)) a b) : Prop :=
  ∃ (d' : M.PlanarGraph (SymmetricAlgebra k (Module.Dual k h)) d.1 d.2.1)
    (e' : M.PlanarGraph (SymmetricAlgebra k (Module.Dual k h)) e.1 e.2.1),
    d'.eval G = d.2.2.eval G ∧ e'.eval G = e.2.2.eval G ∧
      PlanarGraph.SimpleTwist ⟨d.1, d.2.1, d'⟩ ⟨e.1, e.2.1, e'⟩

end CoxeterMatrix
