import Canon.Topology.Knot.Polynomial.Jones
import Canon.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Canon.Geometry.Hyperbolic.KnotComplement
import Canon.Topology.ThreeManifold.TuraevViro.Basic
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.RingTheory.PowerSeries.Exp
import Mathlib.RingTheory.PowerSeries.Substitution
import Canon.Topology.Knot.Polynomial.SkeinRelations


open LaurentPolynomial

noncomputable section

local notation "𝕊³" => Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

namespace Khovanov

structure IsHomflyPolynomial (P : PlaneDiagram → ℤ[T;T⁻¹][T;T⁻¹]) : Prop where
  isotopic (D D' : PlaneDiagram) : D.Isotopic D' → P D = P D'
  reidemeister (D D' : PlaneDiagram) : D.ReidemeisterMove D' → P D = P D'
  skein (K : Set (ℝ × ℝ)) (x : ℝ × ℝ) (Dpos Dneg Dzero : PlaneDiagram) :
    PlaneDiagram.IsSkeinTriple K x Dpos Dneg Dzero →
      C (T (-1)) * P Dpos - C (T 1) * P Dneg = T 1 * P Dzero
  trivialKnot (D : PlaneDiagram) : D.IsTrivialKnot → P D = 1
  empty (D : PlaneDiagram) : D.n = 0 → P D = 1

structure IsKauffmanRegular (Λ : PlaneDiagram → ℤ[T;T⁻¹][T;T⁻¹]) : Prop where
  unoriented (D D' : PlaneDiagram) :
    ⋃ i, Set.range (D.toFun i) = ⋃ i, Set.range (D'.toFun i) → Λ D = Λ D'
  isotopic (D D' : PlaneDiagram) : D.Isotopic D' → Λ D = Λ D'
  curl (ε : SignType) (K : Set (ℝ × ℝ)) (D D' : PlaneDiagram) :
    D.IsCurlMove ε K D' → Λ D' = C (T (ε : ℤ)) * Λ D
  tangency (K : Set (ℝ × ℝ)) (D D' : PlaneDiagram) : D.IsTangencyMove K D' → Λ D = Λ D'
  triangle (K : Set (ℝ × ℝ)) (D D' : PlaneDiagram) : D.IsTriangleMove K D' → Λ D = Λ D'
  skein (K : Set (ℝ × ℝ)) (x : ℝ × ℝ) (D₁ D₂ E₀ E₁ : PlaneDiagram) :
    PlaneDiagram.IsKauffmanQuadruple K x D₁ D₂ E₀ E₁ → Λ D₁ + Λ D₂ = T 1 * (Λ E₀ + Λ E₁)
  trivialKnot (D : PlaneDiagram) : D.IsTrivialKnot → Λ D = 1
  empty (D : PlaneDiagram) : D.n = 0 → Λ D = 1

namespace PlaneDiagram

variable (D : PlaneDiagram)

def homflyPolynomial : ℤ[T;T⁻¹][T;T⁻¹] := Classical.epsilon IsHomflyPolynomial D

def kauffmanPolynomial : ℤ[T;T⁻¹][T;T⁻¹] :=
  C (T ((D.numNeg : ℤ) - D.numPos)) * Classical.epsilon IsKauffmanRegular D

def conwayCoeff (k : ℕ) : ℤ := eval₂ (RingHom.id ℤ) 1 (D.homflyPolynomial.coeff k)

end Khovanov.PlaneDiagram

def knotGroupHomCount (G : Type*) [Group G] (f : Circle → 𝕊³) (x₀ : ↥(Set.range f)ᶜ) : ℕ :=
  Nat.card (FundamentalGroup (↥(Set.range f)ᶜ) x₀ →* G)

def sinkZeta (p : ℕ) [Fact p.Prime] (f : Circle → 𝕊³) (x₀ : ↥(Set.range f)ᶜ) : PowerSeries ℚ :=
  (PowerSeries.exp ℚ).subst (PowerSeries.mk fun s : ℕ => if s = 0 then (0 : ℚ) else
    (knotGroupHomCount (Matrix.SpecialLinearGroup (Fin 2) (GaloisField p s)) f x₀ : ℚ) / s)
