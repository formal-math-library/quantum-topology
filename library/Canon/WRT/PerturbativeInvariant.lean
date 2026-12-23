/-
The Ohtsuki series of a rational homology sphere and the perturbative PSU(n) invariants.
-/
import Canon.Manifold3.RationalHomologySphere
import Canon.WRT.PSUInvariant
import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
import Mathlib.RingTheory.Adjoin.Basic
import Mathlib.RingTheory.PowerSeries.Basic

/-!
# Perturbative invariants of rational homology spheres

For a rational homology sphere `M` with `h = |H₁(M; ℤ)|` the numbers
`(h/p) ^ (n - 1) * τ_p^{PSU(n)}(M)` at the odd primes `p`, where `(h/p)` is the Legendre symbol,
are congruent to the partial sums at `q = exp(2πi/p)` of one series in `q - 1` with rational
coefficients, the perturbative `PSU(n)` invariant; for `n = 2` it is the Ohtsuki series.  The
variable of the power series stands for `q - 1`.

The congruences are taken in the ring `ℤ_(p)[ζ]`, `ℤ_(p)` the rationals whose denominator is
prime to `p`.

## Main definitions

* `WRT.IsRationalOhtsukiSeries M o x`: the congruences of Ohtsuki for the `SO(3)` invariant,
  modulo `(ζ - 1) ^ ((p - 1) / 2)` for all large primes `p`.
* `WRT.IsPerturbativePSUSeries n M o x`: for every `k` the congruences modulo `(ζ - 1) ^ (k + 1)`
  for all large primes `p`.
-/

open scoped Manifold ContDiff

namespace WRT

/-- The number `t` is congruent to the partial sum `∑_{i < k} xᵢ (ζ - 1) ^ i` of the series `x`
modulo `(ζ - 1) ^ k` in `ℤ_(p)[ζ]`: the coefficients in the sum have denominators prime to `p`,
and for some integer `m` prime to `p` the difference times `m` is `(ζ - 1) ^ k` times an element
of `ℤ[ζ]`. -/
def IsCongruentToPartialSum (p : ℕ) (ζ t : ℂ) (x : PowerSeries ℚ) (k : ℕ) : Prop :=
  (∀ i < k, ¬ p ∣ (PowerSeries.coeff i x).den) ∧
    ∃ m : ℤ, ¬ (p : ℤ) ∣ m ∧ ∃ c ∈ Algebra.adjoin ℤ {ζ},
      (m : ℂ) * (t - ∑ i ∈ Finset.range k, ((PowerSeries.coeff i x : ℚ) : ℂ) * (ζ - 1) ^ i) =
        (ζ - 1) ^ k * c

/-- The value `t` of the quantum `PSU(n)` invariant at `p` of a manifold with `h = |H₁(M; ℤ)|`
has the expansion `x` to `k` terms: `(h/p) ^ (n - 1) * t` is congruent to the partial sum at
`ζ = exp(2πi/p)`. -/
def IsCongruentAtPrime.IsExpansion (n p h : ℕ) (t : ℂ) (x : PowerSeries ℚ) (k : ℕ) : Prop :=
  IsCongruentToPartialSum p (Complex.exp (2 * Real.pi * Complex.I / p))
    ((jacobiSym h p : ℂ) ^ (n - 1) * t) x k

/-- The normalised quantum `PSU(n)` invariant at an odd prime `p` of `(M, o)` is congruent to
the partial sum of `x` with `k` terms: the invariant at `p` has exactly one value `t`, and
`(h/p) ^ (n - 1) * t`, with `h = |H₁(M; ℤ)|` and `(h/p)` the Legendre symbol, is congruent to
the sum at `ζ = exp(2πi/p)` modulo `(ζ - 1) ^ k`. -/
def IsCongruentAtPrime (n p : ℕ) (M : Type*) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    (o : Manifold.Orientation (𝓡 3) M) (x : PowerSeries ℚ) (k : ℕ) : Prop :=
  ∃ t : ℂ, (∀ s, IsPSUValue n p M o s ↔ s = t) ∧
    IsCongruentAtPrime.IsExpansion n p (Manifold3.firstHomologyOrder M) t x k

/-- The property `C` of a prime and a number of terms holds in the range of Ohtsuki: for every
large odd prime `p` it holds of `(p - 1) / 2` terms. -/
def IsRationalOhtsukiSeries.HoldsInRange (C : ℕ → ℕ → Prop) : Prop :=
  ∃ P : ℕ, ∀ p : ℕ, p.Prime → Odd p → P < p → C p ((p - 1) / 2)

/-- The property `C` of a prime and a number of terms holds in every degree: for every `k` it
holds of `k + 1` terms at every large odd prime. -/
def IsPerturbativePSUSeries.HoldsInEachDegree (C : ℕ → ℕ → Prop) : Prop :=
  ∀ k : ℕ, ∃ P : ℕ, ∀ p : ℕ, p.Prime → Odd p → P < p → C p (k + 1)

/-- The series `x = ∑ λᵢ (q - 1) ^ i` with rational coefficients is an **Ohtsuki series** of the
oriented rational homology sphere `(M, o)`: the sequence `(λᵢ)` has a bound `P` such that for
every odd prime `p > P`, with `ζ = exp(2πi/p)`,

* `λᵢ` lies in `ℤ_(p)` for `i ≤ (p - 3) / 2`;
* `(h/p) τ_p^{SO(3)}(M) ≡ ∑_{i ≤ (p - 3)/2} λᵢ (ζ - 1) ^ i` modulo `(ζ - 1) ^ ((p - 1) / 2)` in
  `ℤ_(p)[ζ]`, where `h = |H₁(M; ℤ)|`, `(h/p)` is the Legendre symbol and `τ_p^{SO(3)}` is the
  invariant of Kirby and Melvin, `1` on the 3-sphere.

The congruences at infinitely many primes characterise the series as well:
`FurtherNotions.isRationalOhtsukiSeries_iff_infinite`.

See more: habiro-le-unified-simple-lie p.8
Convention: the source leaves the congruences to Ohtsuki: his normalisation by the Legendre symbol, his modulus `(ζ - 1) ^ ((p - 1) / 2)`; the variable stands for `q - 1`; a relation, as existence and uniqueness are theorems; the invariant is asked to have one value. -/
def IsRationalOhtsukiSeries (M : Type*) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    (o : Manifold.Orientation (𝓡 3) M) (x : PowerSeries ℚ) : Prop :=
  Manifold3.IsRationalHomologySphere (𝓡 3) M ∧
    IsRationalOhtsukiSeries.HoldsInRange fun p => IsCongruentAtPrime 2 p M o x

/-- The series `x` with rational coefficients is a **perturbative `PSU(n)` invariant** of the
oriented rational homology sphere `(M, o)`, for `n ≥ 2`: for every `k` and every sufficiently
large prime `p` the coefficients `x₀, …, x_k` lie in `ℤ_(p)` and
`(h/p) ^ (n - 1) τ_p^{PSU(n)}(M) ≡ ∑_{i ≤ k} xᵢ (ζ - 1) ^ i` modulo `(ζ - 1) ^ (k + 1)` in
`ℤ_(p)[ζ]`, with `ζ = exp(2πi/p)` and `h = |H₁(M; ℤ)|`.  For `n = 2` this is the perturbative
`SO(3)` invariant.  For `n < 2` there is none, as the invariant at a prime has no value then.

See more: ohtsuki-problems-invariants p.116
See more: ohtsuki-problems-invariants p.117
Convention: the normalising sign is the Legendre symbol `(h/p)` to the rank `n - 1` of `sl_n`, as for `SO(3)` in the source and in Lê's papers; all large primes; the variable stands for `q - 1`; a relation. -/
def IsPerturbativePSUSeries (n : ℕ) (M : Type*) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    (o : Manifold.Orientation (𝓡 3) M) (x : PowerSeries ℚ) : Prop :=
  Manifold3.IsRationalHomologySphere (𝓡 3) M ∧
    IsPerturbativePSUSeries.HoldsInEachDegree fun p => IsCongruentAtPrime n p M o x

end WRT
