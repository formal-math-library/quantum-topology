import Canon.Other.Proofs.Lemmas.TQFT.CornerBordism.SumLagrangian
import Canon.Other.Proofs.TQFT.CornerBordism.SignatureCornerBordism
import Canon.Other.Proofs.TQFT.CornerBordism.Sum

/-!
# Disjoint unions of bordisms with componentwise signature structure

The bounding manifolds of a disjoint union are those of the two parts, so the Lagrangians and the
signatures of the components are those of the parts.

## Main definitions

* `Canon.SignatureBordism.sum A B`, `Canon.SignatureCornerBordism.sum M N`.
-/

noncomputable section

open Set
open scoped Manifold

namespace Canon

variable {X Y X' Y' : ClosedOrientedManifold 1}

namespace SignatureBordism

/-- The disjoint union: the Lagrangian consists of the interior classes that restrict on the two
surfaces to classes in their Lagrangians.

-/
def sum (A : SignatureBordism X Y) (B : SignatureBordism X' Y') :
    SignatureBordism (X.disjointUnion X') (Y.disjointUnion Y') where
  bordism := A.bordism.sum B.bordism
  lagrangian := A.bordism.summedClasses B.bordism A.lagrangian B.lagrangian
  isLagrangian := Bordism.isLagrangian_summedClasses A.isLagrangian B.isLagrangian
  le_split _ hs := Bordism.summedClasses_le_split A.interiorPart_mem B.interiorPart_mem hs

end SignatureBordism

namespace SignatureCornerBordism

variable {A A' : SignatureBordism X Y} {B B' : SignatureBordism X' Y'}

/-- The disjoint union: each component keeps the signature it has in its part.

-/
def sum (M : SignatureCornerBordism A A') (N : SignatureCornerBordism B B') :
    SignatureCornerBordism (A.sum B) (A'.sum B') where
  bordism := M.bordism.sum N.bordism
  signature := ((continuous_of_discreteTopology (f := M.signature)).comp
    ConnectedComponents.continuous_coe |>.sumElim
      ((continuous_of_discreteTopology (f := N.signature)).comp
        ConnectedComponents.continuous_coe)).connectedComponentsLift

theorem sum_signature_inl (M : SignatureCornerBordism A A') (N : SignatureCornerBordism B B')
    (p : M.bordism.carrier) :
    (M.sum N).signature (ConnectedComponents.mk (Sum.inl p)) =
      M.signature (ConnectedComponents.mk p) :=
  rfl

theorem sum_signature_inr (M : SignatureCornerBordism A A') (N : SignatureCornerBordism B B')
    (p : N.bordism.carrier) :
    (M.sum N).signature (ConnectedComponents.mk (Sum.inr p)) =
      N.signature (ConnectedComponents.mk p) :=
  rfl

end SignatureCornerBordism

end Canon

end
