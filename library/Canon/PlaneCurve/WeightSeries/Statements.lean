/-
The conjecture of Oblomkov, Rasmussen and Shende and its Euler-characteristic level.
-/
import Canon.AlgebraicGeometry.Analytic.ComplexPoints
import Canon.AlgebraicTopology.CompactSupportCohomology
import Canon.Braid.Closure
import Canon.FurtherTheory.CompactSupportWeights
import Canon.Homfly.SeriesExpansion
import Canon.Knot.Standard
import Canon.PlaneCurve.HilbertSeries
import Canon.PlaneCurve.SingularityLink
import Canon.PlaneCurve.WeightSeries
import Canon.Soergel.ReducedPoincare
import Mathlib.Algebra.Squarefree.Basic
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.RingTheory.MvPowerSeries.Order

/-!
# The Oblomkov–Rasmussen–Shende conjecture

The conjecture equates the Poincaré series of the reduced triply graded homology of the link of a
plane curve singularity with a series of weight polynomials.  At `t = -1` the one side becomes the
HOMFLY-PT polynomial and the other a series of Euler characteristics, so the conjecture implies
that of Oblomkov and Shende.
-/

open scoped Manifold
open LaurentPolynomial (T C)

namespace PlaneCurve

/-- **The Euler-characteristic level of the Oblomkov–Rasmussen–Shende conjecture.**  Let
`f ∈ ℂ{x, y}` be reduced with `f(0) = 0` and `μ` its Milnor number, and let `𝔴` be the weight
polynomial of Deligne's weight filtration.  Let `R(a, q, t)` be
`(a/q)^μ (1 - q²) ∑ q^(2l) a^(2m) t^(m²) 𝔴(C^{[l ≤ l+m]})(t)` and `R₋(a, q)` be
`(a/q)^μ (1 - q²) ∑ q^(2l) (-a²)^m χ(C^{[l ≤ l+m]})`.

* `C^{[l ≤ l+m]}` is projective, and empty when `m` exceeds the multiplicity.
* Every complex variety `X`, a separated scheme of finite type over `ℂ`, has compactly supported
  cohomology and homology of finite type in the classical topology, with `χ_c(X) = χ(X)`; for
  Deligne's weight filtration of `H_c^*(X)`, `𝔴(-1) = χ_c(X) = χ(X)`, and `𝔴(t) = ∑ t^k b_k(X)`
  when `X` is proper and its cohomology is pure.
* For a projective variety with Deligne's filtration `𝔴(-1) = χ`, and `𝔴(t) = ∑ t^k b_k` when it
  is pure.
* `R(a, q, -1)` is `R₋(a, q)` coefficient by coefficient; for a smooth germ `R = 1 + a² t`, so
  that `W = R/(1 + a² t)` is `1`; the link of `y² = x³` is the right-handed trefoil, with
  `P̄ = a² q² + a² q⁻² - a⁴`.
* The link `L` of the singularity exists and is the closure of some braid word; for every such
  word and base point, the Poincaré series `P̄(a, q, t)` of the reduced triply graded homology has
  finite coefficients, bounded below in `q`, and `P̄(a, q, -1)` is the reduced HOMFLY-PT invariant
  of `L`; and if `(1 + a² t) P̄(a, q, t) = R(a, q, t)`, the conjecture, then
  `(1 - a²) P̄(L) = R₋(a, q)`, the identity of Oblomkov and Shende.

Catalogue: qt-thm-w-euler-characteristic-level-of-the-oblomkovrasmus
Convention: both sides are multiplied by their denominators, non-zero-divisors.
First proved or stated (we believe): Oblomkov, Rasmussen, Shende (2012), The Hilbert scheme of a plane curve singularity and the HOMFLY homology of its link (specialisation at t = -1); Khovanov, Rozansky (2005), Matrix factorizations and link homology II (Euler characteristic of reduced homology); Khovanov (2005), Triply-graded link homology and Hochschild homology of Soergel bimodules (Soergel bimodule form). -/
theorem oblomkovShende_of_oblomkovRasmussenShende (f : convergentSeries)
    (hf0 : MvPowerSeries.constantCoeff (f : MvPowerSeries (Fin 2) ℂ) = 0) (hf : Squarefree f) :
    (∀ l m : ℕ, (f : MvPowerSeries (Fin 2) ℂ).order < m → nestedPairs f l m = ∅) ∧
    (∀ l m : ℕ, Module.Grassmannian.IsZariskiClosedPair (nestedHilbertImage f l m (l + m))) ∧
    (∀ (X : AlgebraicGeometry.Scheme.{0}) (π : X ⟶ AlgebraicGeometry.Spec (.of ℂ))
        [AlgebraicGeometry.IsSeparated π] [AlgebraicGeometry.LocallyOfFiniteType π]
        [AlgebraicGeometry.QuasiCompact π],
      let M := AlgebraicGeometry.analyticPoints (CategoryTheory.Over.mk π)
      let Hc := fun i : ℕ => AlgebraicTopology.compactSupportCohomology ℚ M ℚ i
      (∀ i, FiniteDimensional ℚ (Hc i) ∧
        AlgebraicTopology.bettiNumber i M < Cardinal.aleph0) ∧
      (∃ N, ∀ i, N ≤ i → Subsingleton (Hc i) ∧ AlgebraicTopology.bettiNumber i M = 0) ∧
      (∑ᶠ i : ℕ, (-1) ^ i * (Module.finrank ℚ (Hc i) : ℤ) =
        AlgebraicTopology.eulerCharacteristic M) ∧
      let W := fun i : ℕ => FurtherTheory.compactSupportWeightFiltration π i
      LaurentPolynomial.eval₂ (RingHom.id ℤ) (-1) (IncreasingFiltration.weightPolynomial W) =
          ∑ᶠ i : ℕ, (-1) ^ i * (Module.finrank ℚ (Hc i) : ℤ) ∧
        (AlgebraicGeometry.IsProper π → (∀ i k : ℕ, W i k = if k < i then ⊥ else ⊤) →
          IncreasingFiltration.weightPolynomial W =
            ∑ᶠ k : ℕ, ((AlgebraicTopology.bettiNumber k M).toNat : ℤ) • T (k : ℤ))) ∧
    (∀ (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] (a b : ℕ)
        (Z : Set (Module.Grassmannian ℂ V a × Module.Grassmannian ℂ V b))
        (hZ : Module.Grassmannian.IsZariskiClosedPair Z),
      letI := Module.Grassmannian.classicalTopology ℂ V a
      letI := Module.Grassmannian.classicalTopology ℂ V b
      LaurentPolynomial.eval₂ (RingHom.id ℤ) (-1)
          (IncreasingFiltration.weightPolynomial (Module.Grassmannian.weightFiltration Z hZ)) =
          AlgebraicTopology.eulerCharacteristic Z ∧
        ((∀ i k : ℕ, Module.Grassmannian.weightFiltration Z hZ i k = if k < i then ⊥ else ⊤) →
          IncreasingFiltration.weightPolynomial (Module.Grassmannian.weightFiltration Z hZ) =
            ∑ᶠ k : ℕ, (Module.finrank ℚ (AlgebraicTopology.singularCohomologyB ℚ Z ℚ k) : ℤ) •
              T (k : ℤ))) ∧
    (∀ j : ℤ, LaurentPolynomial.eval₂ (RingHom.id (LaurentPolynomial ℤ)) (-1)
        ((HahnSeries.single (-1 : ℤ) (C (T 1)) * (1 - HahnSeries.single 2 1) *
          nestedWeightSeries f).coeff j) =
      (HahnSeries.single (-(milnorNumber f : ℤ)) (T (milnorNumber f : ℤ)) *
        (1 - HahnSeries.single 2 1) * nestedHilbertSeries f).coeff j) ∧
    ((f : MvPowerSeries (Fin 2) ℂ).order = 1 →
      HahnSeries.single (-1 : ℤ) (C (T 1)) * (1 - HahnSeries.single 2 1) * nestedWeightSeries f =
        HahnSeries.C (1 + C (T 2) * T 1)) ∧
    (IsSingularityLink (X 1 ^ 2 - X 0 ^ 3) Knot.rightTrefoil.toSphere ∧
      ∀ (n : ℕ) (L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n.succ),
        IsSingularityLink (X 1 ^ 2 - X 0 ^ 3) L → Homfly.reducedSeries L =
          HahnSeries.C (T 2) * (HahnSeries.single 2 1 + HahnSeries.single (-2) 1) -
            HahnSeries.C (T 4)) ∧
    (∃ (n : ℕ) (L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n.succ),
      IsSingularityLink f L) ∧
    ∀ (n : ℕ) (L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n.succ),
      IsSingularityLink f L →
      (∃ (s : ℕ) (w : List (Fin (s - 1) × Bool))
          (K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n.succ),
        Braid.IsClosure (Braid.BraidGroup.mk s (FreeGroup.mk w)) K ∧ K.toSphere.Equivalent L) ∧
      ∀ (s : ℕ) (w : List (Fin (s - 1) × Bool))
          (K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n.succ) (r : Fin s),
        Braid.IsClosure (Braid.BraidGroup.mk s (FreeGroup.mk w)) K → K.toSphere.Equivalent L →
        (∀ j : ℤ, {x : ℤ × ℤ | Soergel.reducedPiece ℚ s w r x.1 j x.2 ≠ ⊥}.Finite) ∧
        (∀ a j t : ℤ, Module.Finite ℚ (Soergel.reducedPiece ℚ s w r a j t)) ∧
        BddBelow {j : ℤ | ∃ a t, Soergel.reducedPiece ℚ s w r a j t ≠ ⊥} ∧
        (∀ j : ℤ, LaurentPolynomial.eval₂ (RingHom.id (LaurentPolynomial ℤ)) (-1)
            ((Soergel.reducedPoincareSeries ℚ s w r).coeff j) =
          (Homfly.reducedSeries L).coeff j) ∧
        (HahnSeries.C (1 + C (T 2) * T 1) * Soergel.reducedPoincareSeries ℚ s w r =
            HahnSeries.single (-1 : ℤ) (C (T 1)) * (1 - HahnSeries.single 2 1) *
              nestedWeightSeries f →
          HahnSeries.C (1 - T 2) * Homfly.reducedSeries L =
            HahnSeries.single (-(milnorNumber f : ℤ)) (T (milnorNumber f : ℤ)) *
              (1 - HahnSeries.single 2 1) * nestedHilbertSeries f) :=
  sorry

/-- **The Oblomkov–Rasmussen–Shende conjecture.**  Let `f ∈ ℂ{x, y}` be reduced with `f(0) = 0`,
`μ` its Milnor number and `L` the oriented link of the singularity, which exists and is the
closure of some braid word.  Then for every such word and base point the Poincaré series
`P̄(a, q, t)` of the reduced triply graded homology, with the unknot at `(0, 0, 0)` and the
positive trefoil `a² q⁻² + a² q² t² + a⁴ t³`, satisfies in `ℤ[a^±1, t^±1]((q))`
`(1 + a² t) P̄ = (1 - q²) (a/q)^μ ∑ q^(2l) a^(2m) t^(m²) 𝔴(C^{[l ≤ l+m]})(t)`.

Catalogue: qt-thm-w-oblomkovrasmussenshende-conjecture-categorified
Convention: the identity is written multiplied by `1 - q²`, a unit of the ring of series.
First proved or stated (we believe): Oblomkov, Rasmussen, Shende (2012), The Hilbert scheme of a plane curve singularity and the HOMFLY homology of its link. -/
theorem oblomkovRasmussenShende (f : convergentSeries)
    (hf0 : MvPowerSeries.constantCoeff (f : MvPowerSeries (Fin 2) ℂ) = 0) (hf : Squarefree f) :
    (∃ (n : ℕ) (L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n.succ)
        (s : ℕ) (w : List (Fin (s - 1) × Bool))
        (K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n.succ),
      IsSingularityLink f L ∧ Braid.IsClosure (Braid.BraidGroup.mk s (FreeGroup.mk w)) K ∧
        K.toSphere.Equivalent L) ∧
    ∀ (n : ℕ) (L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n.succ)
        (s : ℕ) (w : List (Fin (s - 1) × Bool))
        (K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n.succ) (r : Fin s),
      IsSingularityLink f L → Braid.IsClosure (Braid.BraidGroup.mk s (FreeGroup.mk w)) K →
        K.toSphere.Equivalent L →
        HahnSeries.C (1 + C (T 2) * T 1) * Soergel.reducedPoincareSeries ℚ s w r =
          HahnSeries.single (-1 : ℤ) (C (T 1)) * (1 - HahnSeries.single 2 1) *
            nestedWeightSeries f :=
  sorry

end PlaneCurve
