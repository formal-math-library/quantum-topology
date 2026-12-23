import Canon.Other.Proofs.Knot.Framed.Blackboard
import Canon.Other.Proofs.Knot.Tangle.SlicedCode
import Canon.Other.Proofs.Manifold.Surgery.Presentation
import Canon.Other.Proofs.QuantumInvariant.Hennings.BeadCalculus
import Canon.Other.Proofs.QuantumInvariant.Hennings.Integral
import Mathlib.LinearAlgebra.Multilinear.Basic

/-!
# The Hennings invariant

An ad-invariant functional on a ribbon Hopf algebra evaluates the universal invariant of a closed
diagram; for a left integral, normalised by the signature of the linking matrix, this is the
Hennings invariant.
-/

noncomputable section

open scoped TensorProduct Manifold ContDiff

namespace Canon

variable {k H : Type*} [CommRing k] [Ring H] [HopfAlgebra k H] {R : H ⊗[k] H} {v : H}

/-- The number that an ad-invariant functional `χ` gives a closed diagram: `χ^{⊗n}` of the classes
on its circles, that is the sum over all indices of the products over the components of
`χ (G⁻¹ w)`, `w` being the word of the component read from any point of it. For an ad-invariant left
integral it is the evaluation in the Hennings invariant; a positive kink counts `χ(v⁻¹)`. -/
def adInvariantEvaluation (hv : IsRibbonElement R v) (χ : H →ₗ[k] k) (hχ : IsAdInvariant χ)
    {κ : Type*} (d : SlicedTangle κ (SlicedTangle.NoCoupon κ) [] []) : k :=
  PiTensorProduct.lift
    ((MultilinearMap.mkPiAlgebra k (Fin d.numComponents) k).compLinearMap fun _ =>
      hχ.onCoinvariants)
    (componentTensor hv d)

/-- The normalising factor `χ(v⁻¹) ^ σ₊ · χ(v) ^ σ₋` of a framed link. -/
def henningsNormalisation (hv : IsRibbonElement R v) (χ : H →ₗ[k] k) (L : SpatialFramedLink) :
    k :=
  χ ((hv.isUnit.unit⁻¹ : Hˣ) : H) ^ L.sigmaPos * χ v ^ L.sigmaNeg

/-- The Hennings invariant `τ_{H,χ}`, as a relation between an oriented three-manifold and a
number `z`: `χ` is an ad-invariant left integral with `χ(v)` and `χ(v⁻¹)` invertible, some framed
link presents the manifold, some diagram draws that link with the blackboard framing, and its
evaluation is `χ(v⁻¹) ^ σ₊ · χ(v) ^ σ₋ · z`, with `σ₊`, `σ₋` the numbers of positive and negative
eigenvalues of the linking matrix.

-/
def IsHenningsValue (hv : IsRibbonElement R v) (χ : H →ₗ[k] k) {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    (o : ManifoldOrientation (𝓡 3) M) (z : k) : Prop :=
  ∃ h : IsHenningsIntegral hv χ,
    ∃ (L : SpatialFramedLink) (d : SlicedTangle Unit (SlicedTangle.NoCoupon Unit) [] []),
      L.IsSurgeryPresentation o ∧ d.linkDiagram.toUnorientedDiagram.RepresentsFramed L ∧
        adInvariantEvaluation hv χ h.1 d = henningsNormalisation hv χ L * z

end Canon
