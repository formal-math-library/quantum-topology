import Canon.Other.Proofs.QuantumInvariant.StringNet.CollarInsertion

/-!
# Straight strands

The graph of the annulus that joins each point of a boundary value on the circle straight to the
same point on the other circle. Since edges start at vertices, each strand carries a vertex halfway
with two edges leaving it, coloured by a coevaluation.
-/

open CategoryTheory MonoidalCategory Set

noncomputable section

namespace Canon.StringNet

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategory C]

/-- The colour of the vertex on a strand coloured `X`, between its inward half coloured `Xᘁ` and
its outward half coloured `X`: the coevaluation of `X` into `Xᘁ ⊗ X`. -/
def strandColour (X : C) : 𝟙_ C ⟶ endsObject id [(Xᘁ, true), (X, true)] :=
  SlicedNet.birthMap (X, false)

/-- The data of the straight strands of a boundary value: on each a vertex halfway, a half to the
inner circle and a half to the outer one. -/
def identityData (V : BoundaryValue Circle C) : GraphData (annulusValue V V) :=
  GraphData.ofFintype (P := Fin V.size) (E := Fin V.size × Bool)
    (fun x => annulusPoint (V.point x) (1 / 2))
    (fun e t => annulusPoint (V.point e.1) (cond e.2 ((1 + t) / 2) ((1 - t) / 2)))
    Prod.fst (fun e => .inr ((annulusEnd V V).symm (cond e.2 (.inl e.1) (.inr e.1))))
    (fun e => cond e.2 (V.colour e.1)ᘁ (V.colour e.1))
    (fun x => [((x, true), true), ((x, false), true)])
    fun x => strandColour (V.colour x)

end Canon.StringNet
