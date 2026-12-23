import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Nat.Choose.Central
import Mathlib.RingTheory.PowerSeries.Binomial
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.PowerSeries.Log
import Mathlib.Topology.Algebra.InfiniteSum.Basic

noncomputable section

open Filter Complex LaurentPolynomial PowerSeries
open scoped Real Topology

namespace ChernSimons

/-- The classical limit of the volume conjecture: `k → ∞`, `N → ∞` with `N / k = 1`, a filter on
pairs `(N, k)`: the image of `N ↦ (N, N)`. So `f(N, k) → L` along it iff `f(N, N) → L`.
See more: gukov-a-polynomial, Eq. (5.9), p. 40.
Catalogue: qt-con-classical-limit-of-the-chern-simons-witten-invariant-underly. -/
def classicalLimit : Filter (ℕ × ℂ) :=
  map (fun N : ℕ ↦ (N, (N : ℂ))) atTop

/-- The double-scaling limit `N → ∞`, `k → ∞` with `N = a k`, `a ∈ ℂ` fixed: `N` stays an integer,
the level `k` ranges over `ℂ`. For `a = 0` no pair qualifies and the filter is `⊥`.
See more: gukov-a-polynomial, Eq. (5.11), p. 40.
Catalogue: qt-con-double-scaling-limit-for-the-generalized-volume-conjecture. -/
def doubleScalingLimit (a : ℂ) : Filter (ℕ × ℂ) :=
  comap Prod.fst atTop ⊓ comap Prod.snd (cocompact ℂ) ⊓ 𝓟 {p | (p.1 : ℂ) = a * p.2}

/-- The phase `N_ph = 2 SF(α) + h⁰(A^(α)) + h¹(A^(α)) + (1 + b₁) dim G` of the one-loop term at a
flat connection `A^(α)`: `sf` the spectral flow of `L = ⋆D + D⋆` on odd forms from the trivial
connection, `h0`, `h1` the dimensions of the twisted cohomology, `b1` a free input: (6.18) does
not gloss `b^1` (its where-clause glosses only `SF^(α)`): first Betti number is our reading,
whose is not said.
`dimG` the dimension of the gauge group.
Eq. (6.18) stands on p. 49 (pdf count, as for (5.9) and (5.11); printed foot number 48).
See more: gukov-a-polynomial, Eq. (6.18).
Catalogue: qt-def-phase-n-ph-in-the-one-loop-chern-simons-formula. -/
def oneLoopPhase (sf : ℤ) (h0 h1 b1 dimG : ℕ) : ℤ :=
  2 * sf + h0 + h1 + (1 + b1) * dimG

/-- The `SU(2)` Chern–Simons partition function of `S³` at renormalised level `k = k₀ + 2`:
`Z(S³) = √(2/k) sin(π/k)` (principal square root).
See more: gukov-a-polynomial, Eq. (6.13).
Catalogue: qt-def-reduced-colored-jones-polynomial. -/
def su2SpherePartitionFunction (k : ℂ) : ℂ :=
  (2 / k) ^ (1 / 2 : ℂ) * Complex.sin (π / k)

end ChernSimons

namespace ColoredJones

open Classical in
/-- The reduced colored Jones polynomial at the hyperbolic connection:
`Ṽ_N = J_N(K, q) · Z(S³) · exp(-(k/2π) F(N/k))`, `q = e^{2πi/k}`, `J N q`. Here
`F` is a free input, meant to be `F a = Vol(m) + i2π² CS(m)`, the complexified generalized
volume (5.7) at the meridian eigenvalue `m = -exp(iπa)` (5.13), `a = N/k`
(`LogHolonomyPath.generalizedVolume`, `generalizedChernSimons` along a path ending over that
`m`), so the exponential growth is stripped at every ratio `a`; `F 1` is that of the complete
structure.
`J N q` is `FramedLink.coloredJonesUniform K N` (kept as an input) evaluated at
`A² = q^{-1/2} = e^{-πi/k}`, i.e. `T = q^{1/2} = A⁻²` (matching Gukov's `q` with the variable
`t = A⁻⁴`; `J_N(unknot) = [N]`); the mirror choice `A² = e^{πi/k}` is `q ↦ q⁻¹`, which in
`h = q - 1` is `h ↦ -h/(1 + h)`, not a sign flip of the odd-`h` coefficients.
See more: gukov-a-polynomial, eq. (6.28), with Eqs. (5.7) and (5.13).
Catalogue: qt-def-reduced-colored-jones-polynomial. -/
def reducedColoredJones (J : ℕ → ℂ → ℂ) (F : ℂ → ℂ) (p : ℕ × ℂ) : ℂ :=
  J p.1 (Complex.exp (2 * π * I / p.2)) * ChernSimons.su2SpherePartitionFunction p.2 *
    Complex.exp (-(p.2 / (2 * π)) * F (p.1 / p.2))

/-- `D` are Melvin–Morton coefficients of `V(N, k)` at the hyperbolic connection, in
`h = q - 1 = e^{2πi/k} - 1` as printed: `D_{m,n} = 0` for `m > n`, and for the irrational ratios
`a` in some neighbourhood `U` of `1` (the complete structure, where the hyperbolic connection
governs) the series `f_j(v) = Σ_m D_{m,m+j} v^m` converge near `2πi(a - 1)` and
`V - Σ_{j ≤ J} h^j f_j((N - k)h) = o(h^J)` in the double-scaling limit, where
`(N - k)h → 2πi(a - 1)`.
Choices of this library: (1) the centre. The source's (6.29) expands in `N^m hⁿ`, centred at
`Nh = 0`; here `D_{m,n}` is the coefficient of `(N - k)^m hⁿ`, centred at `a = 1`. Dictionary:
`N^m hⁿ = ((N - k)h + kh)^m h^{n-m}` with `kh = 2πi · h/log(1+h)`. Centred at `Nh = 0`, the
series would have to converge at `|Nh| ≈ 2π`, beyond the branch points of `√T` for `4₁`.
(2) The vanishing for `m > n` is printed as an expectation from (6.15) (in the prose before
(6.30)) and as the first line of the Generalized Melvin–Morton Conjecture (6.30); here it is a
clause of the definition.
See more: gukov-a-polynomial, eq. (6.29).
Catalogue: qt-def-melvin-morton-expansion-coefficients. -/
def IsHyperbolicMelvinMortonExpansion (V : ℕ × ℂ → ℂ) (D : ℕ → ℕ → ℂ) : Prop :=
  (∀ m n, n < m → D m n = 0) ∧ ∃ U ∈ 𝓝 (1 : ℂ),
    ∀ a ∈ U, a ∉ Set.range ((↑) : ℚ → ℂ) →
      (∀ j, ∀ᶠ v in 𝓝 (2 * π * I * (a - 1)), Summable fun m ↦ D m (m + j) * v ^ m) ∧
      ∀ J : ℕ, (fun p : ℕ × ℂ ↦ V p - ∑ j ∈ Finset.range (J + 1),
          (Complex.exp (2 * π * I / p.2) - 1) ^ j *
            ∑' m, D m (m + j) * ((p.1 - p.2) * (Complex.exp (2 * π * I / p.2) - 1)) ^ m)
        =o[ChernSimons.doubleScalingLimit a] fun p ↦ (Complex.exp (2 * π * I / p.2) - 1) ^ J

end ColoredJones
