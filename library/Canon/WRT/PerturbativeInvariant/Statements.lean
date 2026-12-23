/-
The Ohtsuki series of rational homology spheres and its relation to the LMO invariant:
statements.
-/
import Canon.Bordism.Basic
import Canon.LMO.NormalizedInvariant
import Canon.LieSuper.SlWeightSeries
import Canon.Manifold.OrientedDiffeomorphic
import Canon.WRT.PerturbativeInvariant
import Mathlib.RingTheory.PowerSeries.Exp
import Mathlib.RingTheory.PowerSeries.Substitution

/-!
# The perturbative invariants of rational homology spheres

* Ohtsuki: the Ohtsuki series of a rational homology sphere exists, and it is unique.
* Lê: the weight systems of `sl_2` and `sl_n` carry the normalised LMO invariant to the
  perturbative `SO(3)` and `PSU(n)` invariants, up to the power of `|H₁(M; ℤ)|`.

The substitution `q = exp ℏ` sends a series in `q - 1` to its composite with `exp ℏ - 1`.
-/

open scoped Manifold ContDiff

namespace WRT

/-- Ohtsuki's theorem.  Let `M` be a rational homology sphere.  For every odd prime `p` the
`SO(3)` invariant of `M` at `ζ_p = exp(2πi/p)` has exactly one value, which lies in `ℤ[ζ_p]`,
and `M` has an Ohtsuki series: rational numbers `λ_i` with a bound `P(M)` such that for every
prime `p > P(M)` the `λ_i` with `i ≤ (p - 3) / 2` are `p`-integral and
`(h/p) τ_p^{SO(3)}(M) ≡ ∑_{i ≤ (p-3)/2} λ_i (ζ_p - 1) ^ i` modulo `(ζ_p - 1) ^ ((p - 1) / 2)`.

Catalogue: qt-thm-w-existence-of-the-ohtsuki-series-for-rational-hom
First proved or stated (we believe): Murakami (1995), Quantum SO(3)-invariants dominate the SU(2)-invariant of Casson and Walker (integrality); Ohtsuki (1996), A polynomial invariant of rational homology 3-spheres (existence of the series). -/
theorem exists_isRationalOhtsukiSeries (M : BordismB.ClosedOrientedManifold 3)
    (hM : Manifold3.IsRationalHomologySphere (𝓡 3) M.carrier) :
    (∀ p : ℕ, p.Prime → Odd p →
      ∃ t ∈ Algebra.adjoin ℤ {Complex.exp (2 * Real.pi * Complex.I / p)},
        ∀ s : ℂ, IsPSUValue 2 p M.carrier M.orientation s ↔ s = t) ∧
      ∃ x : PowerSeries ℚ, IsRationalOhtsukiSeries M.carrier M.orientation x :=
  sorry

/-- Uniqueness of the Ohtsuki series.  Let `M` be a rational homology sphere and
`h = |H₁(M; ℤ)|`.  For an odd prime `p` not dividing `h` the normalised invariant
`(h/p) τ_p^{SO(3)}(M)` is an element of `ℤ[ζ_p]`, and any two sequences with the congruences of
Ohtsuki for `M` are equal, so that the series formed from such a sequence depends on `M` alone:
it is also the one of every `M'` with an orientation preserving diffeomorphism to `M`.

Catalogue: qt-thm-w-uniqueness-of-the-ohtsuki-series-of-a-rational-h
First proved or stated (we believe): Murakami (1995), Quantum SO(3)-invariants dominate the SU(2)-invariant of Casson and Walker (integrality); Ohtsuki (1996), A polynomial invariant of rational homology 3-spheres (uniqueness of the series). -/
theorem isRationalOhtsukiSeries_unique (M : BordismB.ClosedOrientedManifold 3)
    (hM : Manifold3.IsRationalHomologySphere (𝓡 3) M.carrier) :
    (∀ p : ℕ, p.Prime → Odd p → ¬ p ∣ Manifold3.firstHomologyOrder M.carrier →
      ∃ t ∈ Algebra.adjoin ℤ {Complex.exp (2 * Real.pi * Complex.I / p)},
        ∀ s : ℂ, IsPSUValue 2 p M.carrier M.orientation s ↔
          (jacobiSym (Manifold3.firstHomologyOrder M.carrier) p : ℂ) * s = t) ∧
      (∀ x y : PowerSeries ℚ, IsRationalOhtsukiSeries M.carrier M.orientation x →
        IsRationalOhtsukiSeries M.carrier M.orientation y →
          ∀ i : ℕ, PowerSeries.coeff i x = PowerSeries.coeff i y) ∧
      ∀ M' : BordismB.ClosedOrientedManifold 3, M.orientation.Diffeomorphic M'.orientation →
        ∀ x y : PowerSeries ℚ, IsRationalOhtsukiSeries M.carrier M.orientation x →
          IsRationalOhtsukiSeries M'.carrier M'.orientation y → x = y :=
  sorry

/-- Lê's theorem for `sl_2`.  A rational homology sphere `M` with `h = |H₁(M; ℤ)|` has exactly
one perturbative `SO(3)` series `x` and has a value of `Ẑ^LMO(M)`, and for every such value `z`,
after `q = exp ℏ`, the series `x` is `h⁻¹ Ŵ_{sl₂}(z)`; for an integral homology sphere it is
`Ŵ_{sl₂}(z)` itself.

First proved or stated (we believe): Ohtsuki (2000), The perturbative SO(3) invariant of rational homology 3-spheres recovers from the universal perturbative invariant.
See more: ohtsuki-problems-invariants p.117
Catalogue: qt-thm-w-the-sl-2-weight-system-carries-the-lmo-invariant
Convention: the `|H₁|`-factors are those of p.117 for `n = 2`: the factor `h⁻¹`, forced as `Ŵ_{sl₂}(Ẑ^LMO)` begins with `1` and the series with `1/h` (`1/3` for `L(3, 1)`); rational coefficients are read in `ℂ`. -/
theorem slWeightSeries_two_eq_perturbativeSeries (M : BordismB.ClosedOrientedManifold 3)
    (hM : Manifold3.IsRationalHomologySphere (𝓡 3) M.carrier) :
    (∃! x : PowerSeries ℚ, IsPerturbativePSUSeries 2 M.carrier M.orientation x) ∧
      (∃ z, LMO.IsNormalizedValue M z) ∧
      ∀ (x : PowerSeries ℚ) (z : Jacobi.Space.Completed ℂ),
        IsPerturbativePSUSeries 2 M.carrier M.orientation x → LMO.IsNormalizedValue M z →
          PowerSeries.map (algebraMap ℚ ℂ) (PowerSeries.subst (PowerSeries.exp ℚ - 1) x) =
            (Manifold3.firstHomologyOrder M.carrier : ℂ)⁻¹ • Jacobi.slWeightSeries ℂ 2 z :=
  sorry

/-- Lê's theorem.  Let `n ≥ 2` and let `M` be a rational homology sphere with
`h = |H₁(M; ℤ)|`.  It has exactly one perturbative `PSU(n)` series and a value of `Ẑ^LMO(M)`,
and for every such value `z`, after `q = exp ℏ`,
`τ^{PSU(n)}(M) = h ^ (-n(n-1)/2) Ŵ_{sl_n}(z)`.

Catalogue: qt-thm-w-le-s-theorem-perturbative-psu-n-invariants-are-w
First proved or stated (we believe): Le (1998), On perturbative PSU(n) invariants of rational homology 3-spheres (existence and uniqueness of the series); Kuriya, Le, Ohtsuki (2012), The perturbative invariants of rational homology 3-spheres can be recovered from the LMO invariant (the formula). -/
theorem slWeightSeries_eq_perturbativePSUSeries (n : ℕ) (hn : 2 ≤ n)
    (M : BordismB.ClosedOrientedManifold 3)
    (hM : Manifold3.IsRationalHomologySphere (𝓡 3) M.carrier) :
    (∃! x : PowerSeries ℚ, IsPerturbativePSUSeries n M.carrier M.orientation x) ∧
      (∃ z, LMO.IsNormalizedValue M z) ∧
      ∀ (x : PowerSeries ℚ) (z : Jacobi.Space.Completed ℂ),
        IsPerturbativePSUSeries n M.carrier M.orientation x → LMO.IsNormalizedValue M z →
          PowerSeries.map (algebraMap ℚ ℂ) (PowerSeries.subst (PowerSeries.exp ℚ - 1) x) =
            ((Manifold3.firstHomologyOrder M.carrier : ℂ) ^ (n * (n - 1) / 2))⁻¹ •
              Jacobi.slWeightSeries ℂ n z :=
  sorry

end WRT
