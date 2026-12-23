import Canon.Lemmas.Published5.StringNet.StackLegs

/-!
# Stacks of coloured graphs on the annulus

Two coloured graphs on the annulus are composed by putting the first on top of the second and
joining the legs between them.

## Main definitions

* `Published5.StringNet.stackGraph`: the stack of two graphs.
-/

open CategoryTheory MonoidalCategory Set
open BordismPresentation.StringNet FurtherTheorems.AnnularNets

universe v u

namespace Published5.StringNet

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C] [RightRigidCategory C]
  {V W X : CircleValue C}

/-- The stack of two coloured graphs on the annulus, which represents their composite. The first
graph is squeezed into the upper half of the annulus and the second one into the lower half. At each
point of `W` a leg of the first graph then ends where a leg of the second one starts, and the two
become one edge.

See more: kirillov-string-net-turaev-viro p.17
See more: kirillov-string-net-turaev-viro p.20
Convention: the surface is the annulus, and a morphism is given by a graph that represents it. -/
noncomputable def stackGraph (G₁ : AnnulusGraph V W) (G₂ : AnnulusGraph W X) :
    AnnulusGraph V X where
  toColouredGraph := (meetAtLegs G₁ G₂).join
  agree := join_agree G₁ G₂

end Published5.StringNet
