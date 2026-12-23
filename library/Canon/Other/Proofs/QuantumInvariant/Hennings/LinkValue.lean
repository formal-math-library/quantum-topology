import Canon.Other.Proofs.HopfAlgebra.ThreeModular
import Canon.Other.Proofs.Lemmas.HopfAlgebra.AdInvariant
import Canon.Other.Proofs.QuantumInvariant.Hennings.Basic

/-!
# The Hennings invariant of a framed link

Before it is normalised to an invariant of the surgered manifold, the Hennings evaluation is an
invariant of unoriented framed links.
-/

noncomputable section

open scoped TensorProduct

namespace Canon

variable {k H : Type*} [Field k] [Ring H] [HopfAlgebra k H] {R : H ⊗[k] H} {v : H}

/-- The Hennings invariant of a framed link for a finite-dimensional ribbon Hopf algebra over a
field, as a relation: `χ` is an invariant integral, the element `σ` of the source, and some diagram
of the link with the blackboard framing, with some orientation, has the evaluation `z` at `χ`.


-/
def IsHenningsLinkValue [FiniteDimensional k H] (hv : IsRibbonElement R v) (χ : H →ₗ[k] k)
    (L : SpatialFramedLink) (z : k) : Prop :=
  ∃ hχ : IsInvariantIntegral χ, ∃ d : SlicedTangle Unit (SlicedTangle.NoCoupon Unit) [] [],
    d.linkDiagram.toUnorientedDiagram.RepresentsFramed L ∧
      adInvariantEvaluation hv χ (isAdInvariant_of_mul_comm hχ.mul_comm) d = z

end Canon

end
