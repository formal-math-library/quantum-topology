import Canon.Other.Proofs.HopfAlgebra.Integral
import Canon.Other.Proofs.HopfAlgebra.Ribbon.Reverse
import Canon.Other.Proofs.Knot.Framed.Blackboard
import Canon.Other.Proofs.Knot.Tangle.SlicedCode
import Canon.Other.Proofs.QuantumInvariant.Hennings.BeadCalculus
import Mathlib.LinearAlgebra.Multilinear.Basic

/-!
# The Hennings algorithm on a based diagram

The bead calculus evaluated by a linear functional from chosen base points, and with it the
algorithm of Hennings for a right integral. For an arbitrary functional the number that a closed
diagram gets may depend on the points from which the circles are read.
-/

noncomputable section

open scoped TensorProduct

namespace Canon

open BeadCalculus in
/-- The evaluation of a closed diagram by any linear functional `χ` from base points `b`: the sum
over all the indices of the R-matrices of the products over the circles of `χ (G⁻¹ w)`, where `w`
is the product of the beads of a circle read against the orientation, starting at its bead number
`b` (counted cyclically). The beads are those of `componentTensor`, with `χ` in the place of the
quantum trace, and the number can depend on the base points. -/
def henningsBasePointEvaluation {k H : Type*} [CommRing k] [Ring H] [HopfAlgebra k H]
    {R : H ⊗[k] H} {v : H} (hv : IsRibbonElement R v) (χ : H →ₗ[k] k) {κ : Type*}
    (d : SlicedTangle κ (SlicedTangle.NoCoupon κ) [] []) (b : Fin d.numComponents → ℕ) : k :=
  PiTensorProduct.lift
    ((MultilinearMap.mkPiAlgebra k (Fin d.numComponents) k).compLinearMap fun i =>
      χ ∘ₗ LinearMap.mulLeft k (HopfAlgebra.antipode k (balancedElement hv)) ∘ₗ readFrom (b i))
    (wordTensor hv d)

/-- The Hennings algorithm with a functional `λ` meant to be a right integral, on a based diagram:
the bead calculus of the reverse structure `(R₂₁⁻¹, v⁻¹)` evaluated by `λ ∘ S`. As `S` reverses
products and turns `G⁻¹` into `G`, a circle contributes `λ` of `G` after its beads, and a kink of
framing `1` counts `λ(v)`. -/
def rightIntegralEvaluation {k H : Type*} [CommRing k] [Ring H] [HopfAlgebra k H]
    {R : H ⊗[k] H} {v : H} (hv : IsRibbonElement R v) (lam : H →ₗ[k] k) {κ : Type*}
    (d : SlicedTangle κ (SlicedTangle.NoCoupon κ) [] []) (b : Fin d.numComponents → ℕ) : k :=
  henningsBasePointEvaluation hv.reverse (lam ∘ₗ HopfAlgebra.antipode k) d b

/-- `t` is a number `T_λ(L)` given by the Hennings algorithm to the framed link `L` with the right
integral `λ`: some diagram of `L` with the blackboard framing, with some orientation and some base
point on each component, has the value `t`, the sum over the indices of all the crossings of the
products over the components of `λ` of the beads collected at the base point and a power of the
balanced element.

-/
def IsHenningsAlgorithmValue {k H : Type*} [CommRing k] [Ring H] [HopfAlgebra k H]
    {R : H ⊗[k] H} {v : H} (hv : IsRibbonElement R v) (lam : H →ₗ[k] k) (L : SpatialFramedLink)
    (t : k) : Prop :=
  IsRightIntegral lam ∧ ∃ (d : SlicedTangle Unit (SlicedTangle.NoCoupon Unit) [] [])
    (b : Fin d.numComponents → ℕ),
    d.linkDiagram.toUnorientedDiagram.RepresentsFramed L ∧
      rightIntegralEvaluation hv lam d b = t

end Canon
