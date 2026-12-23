/-
The duality pairing of a topological quantum field theory on extended bordisms.
-/
import Canon.Published3.Bordism.OppositeSurface

/-!
# The duality pairing of a theory on extended surfaces

The cylinder over an extended surface can be bent so that both ends come in: it is then a bordism
from the disjoint union of the opposite surface and the surface itself to the empty surface.  Every
topological quantum field theory turns it into a pairing of the two state spaces, which makes each
of them the dual of the other.

## Main definitions

* `Published3.ExtendedTQFT.dualityPairing Z S`: the pairing `V (-S) ⊗ V S → ℂ` of the theory `Z`.
-/

open scoped TensorProduct

noncomputable section

namespace Published3

variable {V : BordismB.ExtendedSurface → Type*} [∀ S, AddCommGroup (V S)] [∀ S, Module ℂ (V S)]

/-- The **duality pairing** `V (-S) ⊗ V S → ℂ` of a topological quantum field theory `Z` with the
state spaces `V S`: the linear map of the cylinder over `S`, bent into an extended bordism of
weight `0` from `-S ⊔ S` to the empty surface.  The isomorphisms of `Z` identify the space of
`-S ⊔ S` with the tensor product and that of the empty surface with `ℂ`.

See more: carqueville-runkel-introductory-lectures-tqft p.14
Convention: the source's pairing for bordisms without extension data; here surfaces have Lagrangian subspaces and bordisms weights, and the bent cylinder, like the cylinder, has the weight `0`. -/
def ExtendedTQFT.dualityPairing (Z : BordismB.ExtendedTQFTB V) (S : BordismB.ExtendedSurface) :
    V (ExtendedSurface.opposite S) ⊗[ℂ] V S →ₗ[ℂ] ℂ :=
  Z.unit.toLinearMap ∘ₗ Z.map (BordismB.ExtendedBordismB.evaluation S) ∘ₗ
    (Z.tensor (ExtendedSurface.opposite S) S).toLinearMap

end Published3
