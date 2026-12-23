/-
The Oblomkov–Shende identity, proved by Maulik.
-/
import Canon.AlgebraicTopology.EulerCharacteristic
import Canon.Homfly.SeriesExpansion
import Canon.PlaneCurve.HilbertSeries
import Canon.PlaneCurve.SingularityLink
import Mathlib.Algebra.Squarefree.Basic

/-!
# Maulik's theorem

The HOMFLY-PT invariant of the link of a plane curve singularity is the generating series of the
Euler characteristics of the nested punctual Hilbert schemes of the germ.
-/

open scoped Manifold
open Module AlgebraicTopology
open LaurentPolynomial (T)

namespace PlaneCurve

/-- **Maulik's theorem (the Oblomkov–Shende identity).** Let `f ∈ ℂ{x, y}` be reduced with
`f(0) = 0`, so `f ≠ 0`.  The Milnor number `μ` of `f` is finite; the germ has an oriented link
`L`, with at least one component, unique up to equivalence of oriented links.  For each `l` and
`m` the nested punctual Hilbert scheme `C^{[l ≤ l+m]}` is a Zariski closed subset of a product of
Grassmannians, in bijection with the pairs of ideals and contained in the product of the punctual
Hilbert schemes of `l` and of `l + m` points; for each `l` its Euler characteristic `χ` is
non-zero for only finitely many `m`.  In `ℤ[a, a⁻¹]((q))`
`P(L) = (a/q)^(μ - 1) ∑_{l, m} q^(2l) (-a²)^m χ(C^{[l ≤ l+m]})`,
for the HOMFLY-PT invariant `P` with `a⁻¹ P(L₊) - a P(L₋) = (q⁻¹ - q) P(L₀)` and the value
`(a⁻¹ - a)/(q⁻¹ - q)` on the unknot.

Catalogue: qt-thm-w-oblomkovshende-conjecture-maulik-s-theorem-homfl
First proved or stated (we believe): Maulik (2012), Stable pairs and the HOMFLY polynomial. -/
theorem oblomkovShende_maulik (f : convergentSeries)
    (hf0 : MvPowerSeries.constantCoeff (f : MvPowerSeries (Fin 2) ℂ) = 0) (hf : Squarefree f) :
    Module.Finite ℂ (convergentSeries ⧸ Ideal.span {partialDeriv 0 f, partialDeriv 1 f}) ∧
    (∃ (k : ℕ) (L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) k.succ),
      IsSingularityLink f L ∧
      (∀ (k' : ℕ) (L' : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) k'),
        IsSingularityLink f L' → k' = k.succ) ∧
      ∀ L' : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) k.succ,
        IsSingularityLink f L' → L'.Equivalent L) ∧
    (∀ l m : ℕ,
      (∃ e : nestedPairs f l m ≃ nestedHilbertImage f l m (l + m),
        ∀ p : nestedPairs f l m, (e p).1.1.toSubmodule = truncate f (l + m) p.1.1 ∧
          (e p).1.2.toSubmodule = truncate f (l + m) p.1.2) ∧
      Grassmannian.IsZariskiClosedPair (nestedHilbertImage f l m (l + m)) ∧
      ∀ p ∈ nestedPairs f l m, (p.1, p.1) ∈ nestedPairs f l 0 ∧ (p.2, p.2) ∈ nestedPairs f (l + m) 0) ∧
    (∀ l : ℕ, {m : ℕ | eulerCharacteristic (nestedHilbertSpace f l m) ≠ 0}.Finite) ∧
    ∀ (k : ℕ) (L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) k.succ),
      IsSingularityLink f L →
        Homfly.unreducedSeries L =
          HahnSeries.single (1 - (milnorNumber f : ℤ)) (T ((milnorNumber f : ℤ) - 1)) *
            nestedHilbertSeries f :=
  sorry

end PlaneCurve
