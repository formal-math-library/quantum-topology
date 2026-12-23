import Canon.Geometry.Manifold.ChernSimons.Action
import Canon.Topology.Knot.Braid
import Canon.Topology.Knot.LinkingNumber
import Mathlib.Algebra.Polynomial.Basis
import Mathlib.LinearAlgebra.PiTensorProduct.Basis
import Mathlib.RingTheory.Polynomial.Chebyshev
import Canon.Topology.Knot.ConnectedSum
import Canon.Topology.Knot.Khovanov.Diagram

open LaurentPolynomial MeasureTheory
open scoped Manifold ContDiff Matrix

noncomputable section

attribute [local instance] LieRing.ofAssociativeRing

namespace Khovanov.PlaneDiagram

variable (D : PlaneDiagram)

def kauffmanBracket : ℤ[T;T⁻¹] :=
  ∑ L ∈ D.crossingFinset.powerset,
    T ((D.crossingFinset.card : ℤ) - 2 * L.card) * (-T 2 - T (-2)) ^ D.numCircles L

def jonesPolynomial : ℤ[T;T⁻¹] :=
  (-1) ^ (D.numPos + D.numNeg) * ∑ L ∈ D.crossingFinset.powerset,
    T ((D.numPos : ℤ) - 2 * D.numNeg + L.card) * (-T 1 - T (-1)) ^ (D.numCircles L - 1)

end Khovanov.PlaneDiagram

namespace ChernSimons

variable {𝔤 ι : Type*} [LieRing 𝔤] [LieAlgebra ℝ 𝔤] [Fintype ι]

structure IsSU2Fundamental (tr : GaugeTrace 𝔤 ι)
    (ρ : 𝔤 →ₗ⁅ℝ⁆ ((Fin 2 → ℂ) →L[ℂ] (Fin 2 → ℂ))) : Prop where
  injective : Function.Injective ρ
  range_iff (X : (Fin 2 → ℂ) →L[ℂ] (Fin 2 → ℂ)) : (∃ x, ρ x = X) ↔
    ((LinearMap.toMatrix' (X : (Fin 2 → ℂ) →ₗ[ℂ] (Fin 2 → ℂ)))ᴴ =
      -LinearMap.toMatrix' (X : (Fin 2 → ℂ) →ₗ[ℂ] (Fin 2 → ℂ)) ∧
      (LinearMap.toMatrix' (X : (Fin 2 → ℂ) →ₗ[ℂ] (Fin 2 → ℂ))).trace = 0)
  form_eq (x y : 𝔤) : tr.form x y = (LinearMap.toMatrix'
    ((ρ x * ρ y : (Fin 2 → ℂ) →L[ℂ] (Fin 2 → ℂ)) : (Fin 2 → ℂ) →ₗ[ℂ] (Fin 2 → ℂ))).trace.re

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] {o : HQFT.ManifoldOrientation (𝓡 3) M}
  [MeasurableSpace (GaugeField ι M)]

def wittenJones (tr : GaugeTrace 𝔤 ι) (V : OrientedVolume M o)
    (ρ : {ρ : 𝔤 →ₗ⁅ℝ⁆ ((Fin 2 → ℂ) →L[ℂ] (Fin 2 → ℂ)) // IsSU2Fundamental tr ρ})
    (DA : {DA : Measure (GaugeField ι M) // ∀ᵐ A ∂DA, A.im = 0}) (k : ℤ) {r : ℕ}
    (L : Link M r) : ℂ :=
  linkExpectation tr V DA.1 k 0 L (fun _ => 2) (fun _ => ρ.1) / partitionFunction tr V DA.1 k 0

end ChernSimons
