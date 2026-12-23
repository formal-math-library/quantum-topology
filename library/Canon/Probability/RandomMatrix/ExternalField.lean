import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

noncomputable section

open Polynomial Finset Filter Asymptotics

namespace RandomMatrix

/-- The Hermitian matrix with coordinates `X` (`M_ij = X_ij + i X_ji` for `i < j`), carrying `dM`.
See more: Eynard–Orantin, Invariants of algebraic curves and topological expansion, §D, Eq. (D-1).
Catalogue: qt-def-hermitian-matrix-model-with-external-source. -/
def hermitianOfCoords {N : ℕ} (X : Fin N → Fin N → ℝ) :
    {M : Matrix (Fin N) (Fin N) ℂ // M.IsHermitian} :=
  ⟨Matrix.of fun i j =>
      if i = j then (X i i : ℂ) else if i < j then ⟨X i j, X j i⟩ else ⟨X j i, -X i j⟩, by
    ext i j
    simp only [Matrix.conjTranspose_apply, Matrix.of_apply]
    rcases lt_trichotomy i j with h | rfl | h
    · simp only [h.ne, h.ne', not_lt.2 h.le, h, if_true, if_false, Complex.ext_iff,
        Complex.star_def, Complex.conj_re, Complex.conj_im, neg_neg, and_self]
    · simp only [if_true, Complex.star_def, Complex.conj_ofReal]
    · simp only [h.ne, h.ne', not_lt.2 h.le, h, if_true, if_false, Complex.ext_iff,
        Complex.star_def, Complex.conj_re, Complex.conj_im, and_self]⟩

/-- The matrix model of size `N` with external field `Λ̂`, `V' = (Σ_k g_k x^k) / D(x)` and `V`;
`D` is the denominator of `V'`, so numerator and denominator are coprime.

The structure is the DATA `(V, Λ̂)` of a model, for any size `N` (`N = 0` included), with no
condition on the integral. The source introduces the model in §10.4 (pp. 56–57) and, with an
external field, in Appendix D (p. 82).

The source's model is a formal integral; it takes `−ln Z` and divides by `N` (see (10-68)),
and it prints no condition `Z ≠ 0` or `N ≥ 1` and no formula for the brackets `⟨ ⟩`. This
library has no formal integral: the model is read as the convergent integral (a convention of
this library; no sentence of the sources settles it). What the source presupposes and this
structure does NOT ask: `N ≥ 1`; that the weight `m.weight` is integrable; that
`m.partitionFunction ≠ 0`. A statement about expectations, correlators or the free energy
carries these itself.
The external field: the source (p. 82) assumes it to be a diagonal matrix with entries `λ̂_i`,
each `λ̂_i` repeated `n_i` times.
Here `source` is any Hermitian matrix, not asked to be diagonal: a wider class than the printed
one (a Hermitian matrix is unitarily conjugate to a real diagonal one; no declaration of this
module uses that).
See more: Eynard–Orantin, Invariants of algebraic curves and topological expansion, §D,
Eq. (D-1)-(D-2).
Catalogue: qt-def-hermitian-matrix-model-with-external-source. -/
structure ExternalFieldModel (N : ℕ) where
  /-- The external field `Λ̂`. -/
  source : Matrix (Fin N) (Fin N) ℂ
  /-- `Λ̂` is Hermitian. -/ source_isHermitian : source.IsHermitian
  /-- The numerator `Σ_{k=0}^d g_k x^k` of `V'`. -/
  numer : ℂ[X]
  /-- The denominator `D(x)` of `V'`. -/
  denom : ℂ[X]
  /-- `D ≠ 0`. -/ denom_ne_zero : denom ≠ 0
  /-- `numer` and `denom` are coprime, so `D` is the denominator of `V'` in lowest terms. -/
  numer_denom_coprime : IsCoprime numer denom
  /-- The potential `V` on the real axis. -/
  potential : ℝ → ℂ
  /-- `V' = numer / denom` wherever `denom` does not vanish. -/
  hasDerivAt_potential : ∀ t : ℝ, denom.eval (t : ℂ) ≠ 0 →
    HasDerivAt potential (numer.eval (t : ℂ) / denom.eval (t : ℂ)) t

/-- The set partitions of `Fin k`, as finsets of nonempty, pairwise disjoint blocks covering it.
See more: Eynard–Orantin, Invariants of algebraic curves and topological expansion, §D, Eq. (D-3).
Catalogue: qt-def-connected-resolvent-correlators-of-a-matrix-model. -/
def setPartitions (k : ℕ) : Finset (Finset (Finset (Fin k))) :=
  (univ : Finset (Fin k)).powerset.powerset.filter fun ps =>
    ∅ ∉ ps ∧ ps.sup id = univ ∧ ∀ a ∈ ps, ∀ b ∈ ps, a ≠ b → Disjoint a b

/-- The trace of the resolvent, `tr 1/(x - M)`.
See more: Eynard–Orantin, Invariants of algebraic curves and topological expansion, §D, Eq. (D-3).
Catalogue: qt-def-connected-resolvent-correlators-of-a-matrix-model. -/
def resolventTrace {N : ℕ} (x : ℂ) (M : Matrix (Fin N) (Fin N) ℂ) : ℂ :=
  ((x • (1 : Matrix (Fin N) (Fin N) ℂ) - M)⁻¹).trace

/-- The divided difference `(p(y) - p(A))/(y - A) = Σ_k p_k Σ_{i<k} y^i A^{k-1-i}`.
See more: Eynard–Orantin, Invariants of algebraic curves and topological expansion, §D,
Eq. (D-4)-(D-5).
Catalogue: qt-def-auxiliary-resolvent-functions-u-k-and-p-k. -/
def divDiff {N : ℕ} (p : ℂ[X]) (A : Matrix (Fin N) (Fin N) ℂ) (y : ℂ) :
    Matrix (Fin N) (Fin N) ℂ :=
  ∑ k ∈ range (p.natDegree + 1),
    p.coeff k • ∑ i ∈ range k, (y • (1 : Matrix (Fin N) (Fin N) ℂ)) ^ i * A ^ (k - 1 - i)

/-- `F(N) = Σ_g N^{2-2g} F^{(g)}`: the remainder after `g ≤ G` is `o(N^{2-2G})`, `N → ∞`.
See more: Eynard–Orantin, Invariants of algebraic curves and topological expansion, Eq. (10-65).
Catalogue: qt-def-topological-expansion-of-the-free-energy-of-the-matrix-model. -/
def HasGenusExpansion (F Fg : ℕ → ℂ) : Prop :=
  ∀ G : ℕ, (fun n : ℕ => F n - ∑ g ∈ range (G + 1), (n : ℂ) ^ (2 - 2 * (g : ℤ)) * Fg g)
    =o[atTop] fun n : ℕ => (n : ℂ) ^ (2 - 2 * (G : ℤ))

namespace ExternalFieldModel

/-- The Gaussian model of size `N` (`V(t) = t²/2`, `Λ̂ = 0`), the normalisation of `Z`.
See more: Eynard–Orantin, Invariants of algebraic curves and topological expansion, Eq. (10-65).
Catalogue: qt-def-topological-expansion-of-the-free-energy-of-the-matrix-model. -/
def gaussian (N : ℕ) : ExternalFieldModel N where
  source := 0
  source_isHermitian := Matrix.isHermitian_zero
  numer := X
  denom := 1
  denom_ne_zero := one_ne_zero
  numer_denom_coprime := isCoprime_one_right
  potential t := ((t ^ 2 / 2 : ℝ) : ℂ)
  hasDerivAt_potential t _ := by
    have h : HasDerivAt (fun s : ℝ => s ^ 2 / 2) t t :=
      ((hasDerivAt_pow 2 t).div_const 2).congr_deriv (by
        rw [show (2 - 1 : ℕ) = 1 from rfl, pow_one, Nat.cast_ofNat,
          mul_div_cancel_left₀ t two_ne_zero])
    simpa only [eval_X, eval_one, div_one] using h.ofReal_comp

variable {N : ℕ} (m : ExternalFieldModel N)

/-- The integrand `e^{-N Tr(V(M) - M Λ̂)}` in the coordinates of `M`.
See more: Eynard–Orantin, Invariants of algebraic curves and topological expansion, §D, Eq. (D-1).
Catalogue: qt-def-hermitian-matrix-model-with-external-source. -/
def weight (X : Fin N → Fin N → ℝ) : ℂ :=
  Complex.exp (-(N : ℂ) * (∑ i, m.potential ((hermitianOfCoords X).2.eigenvalues i) -
    ((hermitianOfCoords X).1 * m.source).trace))

/-- The partition function `Z(Λ̂) = ∫_{H_N} dM e^{-N Tr(V(M) - M Λ̂)}`.
It is the Bochner integral of the weight: `0` when the weight is not integrable. So `Z = 0` holds
for every divergent integral, and does not say that a convergent integral vanishes.
See more: Eynard–Orantin, Invariants of algebraic curves and topological expansion, §D, Eq. (D-1).
Catalogue: qt-def-hermitian-matrix-model-with-external-source. -/
def partitionFunction : ℂ := ∫ X, m.weight X

/-- The expectation `⟨f(M)⟩ = Z⁻¹ ∫ dM f(M) e^{-N Tr(V(M) - M Λ̂)}`.
The pages quoted (pp. 56–57, 82) print the brackets `⟨ ⟩` without a formula: the division by `Z`
is a convention of this library; no sentence of the sources quoted settles it.
Domain: `N ≥ 1`, the weight integrable, `m.partitionFunction ≠ 0`. Outside it: at `Z = 0` (in
particular when the weight is not integrable) the value is `0` for every `f`, by Lean's
`x / 0 = 0`; it is not an expectation there.
See more: Eynard–Orantin, Invariants of algebraic curves and topological expansion, §D, Eq. (D-1).
Catalogue: qt-def-hermitian-matrix-model-with-external-source. -/
def expectation (f : Matrix (Fin N) (Fin N) ℂ → ℂ) : ℂ :=
  (∫ X, f (hermitianOfCoords X).1 * m.weight X) / m.partitionFunction

/-- The joint cumulant `⟨f_1 ⋯ f_k⟩_c = Σ_π (-1)^{|π|-1} (|π|-1)! ∏_{B ∈ π} ⟨∏_{i ∈ B} f_i⟩`.
The page prints `⟨ ⟩_c` in (D-3) without a formula: the cumulant formula is a convention of this
library; no sentence of the sources quoted settles it. At the empty family (`k = 0`) the value is
`1` (one term, the empty partition, an empty product), for every model; the source's functions
have at least one factor and it prints no value for none. At `Z = 0` every expectation in the sum
is `0` (see `expectation`).
See more: Eynard–Orantin, Invariants of algebraic curves and topological expansion, §D, Eq. (D-3).
Catalogue: qt-def-connected-resolvent-correlators-of-a-matrix-model. -/
def connectedExpectation {k : ℕ} (f : Fin k → Matrix (Fin N) (Fin N) ℂ → ℂ) : ℂ :=
  ∑ ps ∈ setPartitions k, (-1) ^ (ps.card - 1) * ((ps.card - 1).factorial : ℂ) *
    ∏ B ∈ ps, m.expectation fun M => ∏ i ∈ B, f i M

/-- The correlation function `w̄_k(x_1, …, x_k) = N^{k-2} ⟨∏_i tr 1/(x_i - M)⟩_c`, printed with a
bar (p. 82, (D-3)), where `⟨ ⟩_c` is the connected expectation. The unbarred `w_k` of (D-7) is
`renormalizedCorrelator`.
Domain: `N ≥ 1`, the weight integrable, `m.partitionFunction ≠ 0`, `k ≥ 1`. Outside it: at
`Z = 0` every expectation in it is `0`; at `N = 0` the factor `N ^ (k - 2)` is Lean's power of
zero (`0` for `k ≠ 2`, `1` for `k = 2`); at `k = 0` the value is `N⁻²` (the empty family has
connected expectation `1`), a value the source does not give.
See more: Eynard–Orantin, Invariants of algebraic curves and topological expansion, §D, Eq. (D-3).
Catalogue: qt-def-connected-resolvent-correlators-of-a-matrix-model. -/
def correlator (k : ℕ) (x : Fin k → ℂ) : ℂ :=
  (N : ℂ) ^ ((k : ℤ) - 2) * m.connectedExpectation fun i => resolventTrace (x i)

/-- `(S(y) - S(Λ̂))/(y - Λ̂)` for the minimal polynomial `S` of `Λ̂`.
See more: Eynard–Orantin, Invariants of algebraic curves and topological expansion, §D, Eq. (D-4).
Catalogue: qt-def-auxiliary-resolvent-functions-u-k-and-p-k. -/
def sourceQuotient (y : ℂ) : Matrix (Fin N) (Fin N) ℂ := divDiff (minpoly ℂ m.source) m.source y

/-- `V'(x) = numer(x) / denom(x)`.
See more: Eynard–Orantin, Invariants of algebraic curves and topological expansion, §D, Eq. (D-2).
Catalogue: qt-def-hermitian-matrix-model-with-external-source. -/
def potentialDeriv (x : ℂ) : ℂ := m.numer.eval x / m.denom.eval x

/-- `(V'(x) - V'(M))/(x - M) = -(D(x) D(M))⁻¹ (q_x(x) - q_x(M))/(x - M)`, `q_x = G(x) D - D(x) G`.
See more: Eynard–Orantin, Invariants of algebraic curves and topological expansion, §D, Eq. (D-5).
Catalogue: qt-def-auxiliary-resolvent-functions-u-k-and-p-k. -/
def potentialQuotient (x : ℂ) (M : Matrix (Fin N) (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  -((m.denom.eval x)⁻¹ • ((aeval M m.denom)⁻¹ *
    divDiff (C (m.numer.eval x) * m.denom - C (m.denom.eval x) * m.numer) M x))

/-- `ū_k(x, y; x_K) = N^{k-1} ⟨tr(1/(x - M) · (S(y) - S(Λ̂))/(y - Λ̂)) ∏_r tr 1/(x_r - M)⟩_c`,
printed with a bar (p. 82, (D-4), with `k = |K|`); the unbarred `u_k` of (D-6) is
`renormalizedAuxU`.
Domain: `N ≥ 1`, the weight integrable, `m.partitionFunction ≠ 0`. Outside it: at `Z = 0` every
expectation in it is `0`; at `N = 0` the factor `N ^ (k - 1)` is Lean's power of zero (`0` for
`k ≠ 1`, `1` for `k = 1`).
See more: Eynard–Orantin, Invariants of algebraic curves and topological expansion, §D, Eq. (D-4).
Catalogue: qt-def-auxiliary-resolvent-functions-u-k-and-p-k. -/
def auxU (k : ℕ) (x y : ℂ) (xs : Fin k → ℂ) : ℂ :=
  (N : ℂ) ^ ((k : ℤ) - 1) * m.connectedExpectation (k := k + 1)
    (Fin.cons (α := fun _ => Matrix (Fin N) (Fin N) ℂ → ℂ)
      (fun M => ((x • (1 : Matrix (Fin N) (Fin N) ℂ) - M)⁻¹ * m.sourceQuotient y).trace)
      fun i => resolventTrace (xs i))

/-- `P_k(x, y; x_K) = N^{k-1} ⟨tr((V'(x)-V'(M))/(x-M) · (S(y)-S(Λ̂))/(y-Λ̂)) ∏_r tr 1/(x_r-M)⟩_c`.
Domain: `N ≥ 1`, the weight integrable, `m.partitionFunction ≠ 0`. Outside it: at `Z = 0` every
expectation in it is `0`; at `N = 0` the factor `N ^ (k - 1)` is Lean's power of zero (`0` for
`k ≠ 1`, `1` for `k = 1`).
See more: Eynard–Orantin, Invariants of algebraic curves and topological expansion, §D, Eq. (D-5).
Catalogue: qt-def-auxiliary-resolvent-functions-u-k-and-p-k. -/
def auxP (k : ℕ) (x y : ℂ) (xs : Fin k → ℂ) : ℂ :=
  (N : ℂ) ^ ((k : ℤ) - 1) * m.connectedExpectation (k := k + 1)
    (Fin.cons (α := fun _ => Matrix (Fin N) (Fin N) ℂ → ℂ)
      (fun M => (m.potentialQuotient x M * m.sourceQuotient y).trace)
      fun i => resolventTrace (xs i))

/-- `u_k(x, y; x_K) = ū_k(x, y; x_K) - δ_{k,0} S(y)`, as printed (p. 82, (D-6)): the unbarred
function is the renormalised one, and the barred `ū_k` of (D-4) is `auxU`.
See more: Eynard–Orantin, Invariants of algebraic curves and topological expansion, §D, Eq. (D-6).
Catalogue: qt-def-renormalized-auxiliary-and-correlation-functions. -/
def renormalizedAuxU (k : ℕ) (x y : ℂ) (xs : Fin k → ℂ) : ℂ :=
  m.auxU k x y xs - if k = 0 then (minpoly ℂ m.source).eval y else 0

/-- `w_k(x_K) = w̄_k(x_K) + δ_{k,2} / (x_1 - x_2)^2`, as printed (p. 82, (D-7)): the unbarred
function is the renormalised one, and the barred `w̄_k` of (D-3) is `correlator`. At
`x_1 = x_2` the added term is Lean's `1 / 0 = 0`.
See more: Eynard–Orantin, Invariants of algebraic curves and topological expansion, §D, Eq. (D-7).
Catalogue: qt-def-renormalized-auxiliary-and-correlation-functions. -/
def renormalizedCorrelator (k : ℕ) (xs : Fin k → ℂ) : ℂ :=
  m.correlator k xs + if h : k = 2 then 1 / (xs ⟨0, by omega⟩ - xs ⟨1, by omega⟩) ^ 2 else 0

/-- `Y(x) = V'(x) - w̄_1(x)`, as printed (p. 83, (D-12)), where the barred `w̄_1` is the
correlation function of (D-3), `correlator 1`. The body takes `renormalizedCorrelator 1` (the
source's unbarred `w_1`), which has the same value, since `δ_{1,2} = 0`.
Domain: that of `correlator`. Outside it: at `Z = 0` or `N = 0`, `Y(x) = V'(x)`.
See more: Eynard–Orantin, Invariants of algebraic curves and topological expansion, §D.1,
Eq. (D-12).
Catalogue: qt-def-the-function-y-x-of-the-matrix-model-with-an-external-field. -/
def spectralY (x : ℂ) : ℂ := m.potentialDeriv x - m.renormalizedCorrelator 1 fun _ => x

/-- `E_M^ext(x, y) = ((V'(x) - y) S(y) - P_0(x, y)) D(x)`, multiplied out without `D(x)⁻¹`:
`(G(x) - y D(x)) S(y) - N⁻¹ ⟨tr(Q_x(M) (S(y) - S(Λ̂))/(y - Λ̂))⟩`, where
`Q_x(M) = -D(M)⁻¹ (q_x(x) - q_x(M))/(x - M) = D(x) (V'(x) - V'(M))/(x - M)` and
`q_x = G(x) D - D(x) G`.
Domain: `N ≥ 1`, the weight integrable, `m.partitionFunction ≠ 0` (the source's `P` divides by
`N`, (10-68)). Outside it: at `N = 0` the factor `N⁻¹` is Lean's `0⁻¹ = 0`, and at `Z = 0` the
expectation is `0`; in both cases the expectation term is absent and the value is
`(G(x) - y D(x)) S(y)`.
See more: Eynard–Orantin, Invariants of algebraic curves and topological expansion, §D.1, Eq. (D-11).
Catalogue: qt-def-the-polynomial-em-ext-x-y-of-the-matrix-model-with-an-extern. -/
def spectralPolynomial (x y : ℂ) : ℂ :=
  (m.numer.eval x - y * m.denom.eval x) * (minpoly ℂ m.source).eval y -
    (N : ℂ)⁻¹ * m.expectation fun M => (-((aeval M m.denom)⁻¹ *
      divDiff (C (m.numer.eval x) * m.denom - C (m.denom.eval x) * m.numer) M x) *
        m.sourceQuotient y).trace

/-- The classical spectral curve `{(x, y) ∈ ℂ² | E_Mext(x, y) = 0}` of matrix models with an
external field, one model `ms N` for each size `N`. The curve belongs to the limit of large
matrices: `E_Mext(x, y)` is the limit of `(ms N).spectralPolynomial x y` as `N → ∞`, the leading
term of its expansion in `1/N²`, so that no single size enters. A point at which there is no limit
is not on the curve.
The source has one potential `V` and one external field, whose eigenvalues keep their proportions
`n_i/N` as `N` grows. Here the family is any one, and its members need not be related.
See more: Eynard–Orantin, Invariants of algebraic curves and topological expansion,
Eq. (10-67)-(10-68).
Catalogue: qt-def-classical-spectral-curve-matrix-model-with-external-field. -/
def classicalSpectralCurve (ms : ∀ n, ExternalFieldModel n) : Set (ℂ × ℂ) :=
  {p | Tendsto (fun n => (ms n).spectralPolynomial p.1 p.2) atTop (nhds 0)}

/-- The free energy `F = -ln(Z / Z_Gauss)`, relative to the Gaussian model of the same size
(principal branch of `Complex.log`).
Domain: the weight integrable and `m.partitionFunction ≠ 0` (the source takes `− ln Z`, (10-65)).
Outside it: at `Z = 0` the value is `0` (`0 / Z_Gauss = 0` and `Complex.log 0 = 0`), and it is
not a logarithm there: `e^{-0} = 1 ≠ 0 = Z / Z_Gauss`. `HasTopologicalExpansion` asks
`Z_N / Z_Gauss,N = e^{-F(N)}` for all large `N`, an equation that fails at every size with
`Z_N = 0`: the two agree only where `Z ≠ 0`.
See more: Eynard–Orantin, Invariants of algebraic curves and topological expansion, Eq. (10-65).
Catalogue: qt-def-topological-expansion-of-the-free-energy-of-the-matrix-model. -/
def freeEnergy : ℂ := -Complex.log (m.partitionFunction / (gaussian N).partitionFunction)

/-- A family of models of every size has topological expansion `F = Σ_g N^{2-2g} F^{(g)}`: for
some `F` with this genus expansion, `Z_N / Z_Gauss,N = e^{-F(N)}` for all large `N` (no branch).
See more: Eynard–Orantin, Invariants of algebraic curves and topological expansion, Eq. (10-65).
Catalogue: qt-def-topological-expansion-of-the-free-energy-of-the-matrix-model. -/
def HasTopologicalExpansion (ms : ∀ n, ExternalFieldModel n) (Fg : ℕ → ℂ) : Prop :=
  ∃ F : ℕ → ℂ, HasGenusExpansion F Fg ∧ ∀ᶠ n in atTop,
    (ms n).partitionFunction / (gaussian n).partitionFunction = Complex.exp (-F n)

end ExternalFieldModel

end RandomMatrix
