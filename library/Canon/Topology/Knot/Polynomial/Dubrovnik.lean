import Canon.Topology.Knot.Polynomial.Homfly
import Mathlib.RingTheory.PowerSeries.Exp
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Analysis.Complex.Basic


namespace Khovanov

open LaurentPolynomial

structure IsDubrovnikRegular (Λ : PlaneDiagram → ℤ[T;T⁻¹][T;T⁻¹]) : Prop where
  unoriented (D D' : PlaneDiagram) :
    ⋃ i, Set.range (D.toFun i) = ⋃ i, Set.range (D'.toFun i) → Λ D = Λ D'
  isotopic (D D' : PlaneDiagram) : D.Isotopic D' → Λ D = Λ D'
  curl (ε : SignType) (K : Set (ℝ × ℝ)) (D D' : PlaneDiagram) :
    D.IsCurlMove ε K D' → Λ D' = C (T (ε : ℤ)) * Λ D
  tangency (K : Set (ℝ × ℝ)) (D D' : PlaneDiagram) : D.IsTangencyMove K D' → Λ D = Λ D'
  triangle (K : Set (ℝ × ℝ)) (D D' : PlaneDiagram) : D.IsTriangleMove K D' → Λ D = Λ D'
  skein (K : Set (ℝ × ℝ)) (x : ℝ × ℝ) (D₁ D₂ E₀ E₁ : PlaneDiagram) :
    PlaneDiagram.IsKauffmanQuadruple K x D₁ D₂ E₀ E₁ → Λ D₁ - Λ D₂ = T 1 * (Λ E₀ - Λ E₁)
  trivialKnot (D : PlaneDiagram) : D.IsTrivialKnot → Λ D = 1
  empty (D : PlaneDiagram) : D.n = 0 → Λ D = 1

namespace PlaneDiagram

variable (D : PlaneDiagram)

noncomputable def dubrovnikPolynomial : ℤ[T;T⁻¹][T;T⁻¹] :=
  Classical.epsilon IsDubrovnikRegular D

noncomputable def dubrovnikOriented : ℤ[T;T⁻¹][T;T⁻¹] :=
  C (T (-((D.numPos : ℤ) - D.numNeg))) * D.dubrovnikPolynomial

noncomputable def dubrovnikExpCoeff (k : ℕ) (l : ℤ) : ℂ :=
  PowerSeries.coeff k
    ((AddMonoidAlgebra.coeff (D.dubrovnikOriented.coeff l)).sum fun j c =>
      (c : ℂ) • PowerSeries.rescale (j : ℂ) (PowerSeries.exp ℂ))

end PlaneDiagram

end Khovanov
