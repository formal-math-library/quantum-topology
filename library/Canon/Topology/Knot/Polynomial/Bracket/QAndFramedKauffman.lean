import Canon.Topology.Knot.Polynomial.Bracket


open LaurentPolynomial Set

noncomputable section

namespace Khovanov

structure IsQPolynomial (Q : PlaneDiagram → ℤ[T;T⁻¹]) : Prop where
  unoriented (D D' : PlaneDiagram) :
    ⋃ i, Set.range (D.toFun i) = ⋃ i, Set.range (D'.toFun i) → Q D = Q D'
  isotopic (D D' : PlaneDiagram) : D.Isotopic D' → Q D = Q D'
  reidemeister (D D' : PlaneDiagram) : D.ReidemeisterMove D' → Q D = Q D'
  skein (K : Set (ℝ × ℝ)) (x : ℝ × ℝ) (D₁ D₂ E₀ E₁ : PlaneDiagram) :
    PlaneDiagram.IsKauffmanQuadruple K x D₁ D₂ E₀ E₁ → Q D₁ + Q D₂ = T 1 * (Q E₀ + Q E₁)
  trivialKnot (D : PlaneDiagram) : D.IsTrivialKnot → Q D = 1
  empty (D : PlaneDiagram) : D.n = 0 → Q D = 1

def PlaneDiagram.qPolynomial (D : PlaneDiagram) : ℤ[T;T⁻¹] := Classical.epsilon IsQPolynomial D

structure IsFramedKauffmanSeries (N : ℕ) (F : PlaneDiagram → LaurentSeries ℚ) : Prop where
  unoriented (D D' : PlaneDiagram) :
    ⋃ i, Set.range (D.toFun i) = ⋃ i, Set.range (D'.toFun i) → F D = F D'
  isotopic (D D' : PlaneDiagram) : D.Isotopic D' → F D = F D'
  curl (ε : SignType) (K : Set (ℝ × ℝ)) (D D' : PlaneDiagram) :
    D.IsCurlMove ε K D' → F D' = expSeries ((ε : ℚ) * ((N : ℚ) - 1) / 2) * F D
  tangency (K : Set (ℝ × ℝ)) (D D' : PlaneDiagram) : D.IsTangencyMove K D' → F D = F D'
  triangle (K : Set (ℝ × ℝ)) (D D' : PlaneDiagram) : D.IsTriangleMove K D' → F D = F D'
  skein (K : Set (ℝ × ℝ)) (x : ℝ × ℝ) (D₁ D₂ E₀ E₁ : PlaneDiagram) :
    PlaneDiagram.IsKauffmanQuadruple K x D₁ D₂ E₀ E₁ → F D₁ - F D₂ = quantumZ * (F E₀ - F E₁)
  trivialKnot (D : PlaneDiagram) : D.IsTrivialKnot →
    F D = 1 + (expSeries (((N : ℚ) - 1) / 2) - expSeries (-((N : ℚ) - 1) / 2)) / quantumZ
  empty (D : PlaneDiagram) : D.n = 0 → F D = 1

def PlaneDiagram.framedKauffmanSeries (N : ℕ) (D : PlaneDiagram) : LaurentSeries ℚ :=
  Classical.epsilon (IsFramedKauffmanSeries N) D

end Khovanov
