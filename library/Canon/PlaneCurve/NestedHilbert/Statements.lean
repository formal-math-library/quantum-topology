/-
The nested punctual Hilbert schemes of a plane curve germ are projective varieties with integer
Euler characteristic.
-/
import Canon.PlaneCurve.NestedHilbert
import Canon.AlgebraicTopology.EulerCharacteristic
import Canon.AlgebraicTopology.SingularCohomology
import Mathlib.Algebra.Squarefree.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Statement on the nested punctual Hilbert schemes

The result of the source that makes the Euler characteristics of the nested punctual Hilbert
schemes of a plane curve germ meaningful.
-/

open Module AlgebraicTopology

namespace PlaneCurve

/-- **Nested punctual Hilbert schemes of a plane curve germ.** Let `f ∈ ℂ{x, y}` be reduced with
`f(0) = 0`, let `R = ℂ{x, y}/(f)` and `𝔪` its maximal ideal, and let `l, m ≥ 0`.  Every ideal of
colength `n` contains `𝔪^n` and the algebras `R/𝔪^N` are finite-dimensional.  For `N ≥ l + m`
the map `(I, J) ↦ (I/𝔪^N, J/𝔪^N)` is a bijection from the pairs of `C^{[l ≤ l+m]}` onto a
Zariski closed subset of the product of the Grassmannians of codimensions `l` and `l + m` of
`R/𝔪^N`; for two such exponents the resulting bijection between the closed subsets is an
isomorphism of varieties, regular in both directions.  With its classical topology the space is
compact, its rational singular cohomology is finite-dimensional in each degree and vanishes in
all but finitely many, and its Euler characteristic is the alternating sum of their dimensions.

Catalogue: qt-thm-w-nested-punctual-hilbert-schemes-of-a-plane-curve
First proved or stated (we believe): Standard. -/
theorem nestedPairs_projective_eulerCharacteristic (f : convergentSeries)
    (hf0 : MvPowerSeries.constantCoeff (f : MvPowerSeries (Fin 2) ℂ) = 0) (hf : Squarefree f) (l m : ℕ) :
    (∀ (n : ℕ) (I : Ideal (LocalRing f)),
        Module.rank ℂ (LocalRing f ⧸ I) = n → maximalIdeal f ^ n ≤ I) ∧
    (∀ N : ℕ, Module.Finite ℂ (Truncation f N)) ∧
    (∀ N, l + m ≤ N →
      (∃ e : nestedPairs f l m ≃ nestedHilbertImage f l m N,
        ∀ p : nestedPairs f l m, (e p).1.1.toSubmodule = truncate f N p.1.1 ∧
          (e p).1.2.toSubmodule = truncate f N p.1.2) ∧
      Grassmannian.IsZariskiClosedPair (nestedHilbertImage f l m N)) ∧
    (∀ N N', l + m ≤ N → l + m ≤ N' →
      ∃ e : nestedHilbertImage f l m N ≃ nestedHilbertImage f l m N',
        (∀ (W : nestedHilbertImage f l m N) (p : Ideal (LocalRing f) × Ideal (LocalRing f)),
          p ∈ nestedPairs f l m → truncate f N p.1 = W.1.1.toSubmodule →
          truncate f N p.2 = W.1.2.toSubmodule →
          truncate f N' p.1 = (e W).1.1.toSubmodule ∧ truncate f N' p.2 = (e W).1.2.toSubmodule) ∧
        Grassmannian.IsRegularPairMap _ _ e ∧ Grassmannian.IsRegularPairMap _ _ e.symm) ∧
    ∀ N, l + m ≤ N →
      CompactSpace (nestedHilbertSpaceAt f l m N) ∧
      (∀ i : ℕ, Module.Finite ℚ (singularCohomologyB ℚ (nestedHilbertSpaceAt f l m N) ℚ i)) ∧
      ∃ B : ℕ,
        (∀ i, B ≤ i → Subsingleton (singularCohomologyB ℚ (nestedHilbertSpaceAt f l m N) ℚ i)) ∧
        eulerCharacteristic (nestedHilbertSpaceAt f l m N) = ∑ i ∈ Finset.range B,
          (-1) ^ i * (finrank ℚ (singularCohomologyB ℚ (nestedHilbertSpaceAt f l m N) ℚ i) : ℤ) :=
  sorry

end PlaneCurve
