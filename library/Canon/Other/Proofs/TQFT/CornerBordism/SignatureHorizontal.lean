import Canon.Other.Proofs.Lemmas.TQFT.CornerBordism.Components
import Canon.Other.Proofs.TQFT.CornerBordism.Horizontal
import Canon.Other.Proofs.TQFT.CornerBordism.SignatureBordismComp
import Canon.Other.Proofs.TQFT.CornerBordism.SignatureCornerBordism

/-!
# Horizontal composition of bordisms with componentwise signature structure

Gluing along sides glues bounding four-manifolds along a collar of a three-manifold with no
interior classes, so signatures add up on each component without correction.

## Main definitions

* `Canon.SignatureCornerBordism.hcomp M N`.
-/

noncomputable section

open scoped Manifold ContDiff

namespace Canon.SignatureCornerBordism

variable {X Y Z : ClosedOrientedManifold 1} {A A' : SignatureBordism X Y}
  {B B' : SignatureBordism Y Z}

/-- The horizontal composite: the bordisms are glued along their sides over the common object, and
a component of the result has as signature the sum of those of the components in it.


-/
def hcomp (M : SignatureCornerBordism A A') (N : SignatureCornerBordism B B') :
    SignatureCornerBordism (A.comp B) (A'.comp B') where
  bordism := M.bordism.hcomp N.bordism
  signature c :=
    (∑ᶠ a ∈ {a | (M.bordism.hgluing N.bordism).continuous_inl.connectedComponentsMap a = c},
        M.signature a) +
      ∑ᶠ b ∈ {b | (M.bordism.hgluing N.bordism).continuous_inr.connectedComponentsMap b = c},
        N.signature b

end Canon.SignatureCornerBordism

end
