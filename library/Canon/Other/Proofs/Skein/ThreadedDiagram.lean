import Canon.Other.Proofs.Skein.CurveLift
import Canon.Other.Proofs.Skein.SkeinAlgebra
import Mathlib.RingTheory.Polynomial.Chebyshev

/-!
# Chebyshev threaded diagrams

A primitive simple diagram with a number at each component gives an element of the skein
algebra: the product of the Chebyshev polynomials of the components.
-/

noncomputable section

open scoped Manifold ContDiff

namespace Canon

/-- A primitive simple diagram with a non-negative integer at each of its components.


-/
structure ThreadedDiagram {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H) (F : Type*) [TopologicalSpace F]
    [ChartedSpace H F] where
  /-- The underlying diagram. -/
  diagram : SimpleDiagram I F
  /-- No two components bound an annulus together. -/
  isPrimitive : diagram.IsPrimitive
  /-- The integer at each component. -/
  degree : Fin diagram.numComponents → ℕ

namespace ThreadedDiagram

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F]

/-- Isotopy of threaded diagrams: an isotopy of the diagrams which carries each component to one
with the same integer.


-/
def IsIsotopic (D D' : ThreadedDiagram I F) : Prop :=
  ∃ Φ : Fin D.diagram.numComponents → ℝ → SimpleClosedCurve I F,
    (∀ i, ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) I ∞ fun p : ℝ × ℝ => Φ i p.1 p.2) ∧
      (∀ s, Pairwise fun i j => Disjoint (Φ i s).range (Φ j s).range) ∧
      (∀ i, (Φ i 0).toFun = (D.diagram.component i).toFun) ∧
      (⋃ i, (Φ i 1).range) = D'.diagram.support ∧
      ∀ i, ∃ j, (Φ i 1).range = (D'.diagram.component j).range ∧ D.degree i = D'.degree j

variable [FiniteDimensional ℝ E] [IsManifold I ∞ F]

/-- The skein of a threaded diagram: the product over the components `Sᵢ`, with integers `kᵢ`, of
the Chebyshev polynomial of the first kind, normalised by `T₀ = 2` and `T₁ = x`, evaluated at the
class of `Sᵢ` with the vertical framing.


-/
def skein (o : ManifoldOrientation I F) (R : Type*) [CommRing R] (A : Rˣ)
    (D : ThreadedDiagram I F) : SkeinAlgebra o R A :=
  (List.ofFn fun i => Polynomial.aeval (SkeinAlgebra.mk o R A (D.diagram.component i).flatLift)
    (Polynomial.Chebyshev.C R (D.degree i))).prod

end ThreadedDiagram

end Canon
