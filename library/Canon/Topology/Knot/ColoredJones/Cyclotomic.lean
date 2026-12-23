import Canon.RepresentationTheory.QuantumGroup.SlTwo.Representation
import Canon.Topology.Knot.ColoredJones.RootOfUnity
import Mathlib.LinearAlgebra.QuadraticForm.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basis

noncomputable section

open Finset TensorProduct

namespace ColoredJones

/-- The enhancement `μ_J` of the Jones Ř-matrix: the `N × N` diagonal matrix with
`(μ_J)^i_j = δ_{i,j} s^{2i-N+1}`, `s = exp(π√-1/N)`, rows and columns indexed by `0, …, N - 1`.
See more: murakami-murakami-colored-jones-volume, §4, unnumbered (introduced just before Lemma 4.5).
Catalogue: qt-def-enhancement-matrix-j-for-the-jones-matrix. -/
def jonesEnhancementMatrix (N : ℕ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.diagonal fun i => ((halfRoot N ^ (2 * ((i : ℕ) : ℤ) - N + 1) : ℂˣ) : ℂ)

/-- The quadruple `S_J = (R_J, μ_J, s^{(N²-1)/2}, 1)` of Murakami–Murakami: the linear maps of the
Jones Ř-matrix on `ℂ^N ⊗ ℂ^N` and of `μ_J` on `ℂ^N` in the standard basis (`e_i ⊗ e_j` is index
`(i, j)`, the entry `R^{cd}_{ab}` sends `e_a ⊗ e_b` to `e_c ⊗ e_d`), and the units
`s^{(N²-1)/2} = exp((N²-1)π√-1/(2N))` (`AkutsuDeguchiOhtsuki.sPow N` at the exponent `(N²-1)/2`,
a half-integer when `N` is even) and `1`.
This differs from the source in the third entry. The source prints `s^{N²-1}`, twice on p. 13:
in the sentence asserting that `S_J` is an enhanced Yang–Baxter operator, and in Lemma 4.5,
`∑_{j=0}^{N-1} ((R_J)^{±1}(id ⊗ μ_J))^{ij}_{kj} = (s^{N²-1})^{±1} id`. The printed scalar and
the one taken here agree at `N = 1` and at no `N ≥ 2` (`4N` does not divide `N² - 1`); with the
printed one, as we formalise it with this library's conventions for `s`, the trace condition of an enhanced Yang–Baxter operator (p. 3,
`Sp₂(R^{±1}(id ⊗ μ)) = α^{±1} β id`) fails in Lean for every `N ≥ 2`.
The source's claim that it is an enhanced Yang–Baxter operator (for `N ≥ 2`) is a statement about
this quadruple, not part of it.
See more: Murakami–Murakami, §4, unnumbered (statement immediately following the definition
of µJ).
Catalogue: qt-con-enhanced-yang-baxter-operator-sj-built-from-the-jones-matrix. -/
def jonesYangBaxterQuadruple (N : ℕ) :
    Module.End ℂ ((Fin N → ℂ) ⊗[ℂ] (Fin N → ℂ)) × Module.End ℂ (Fin N → ℂ) × ℂˣ × ℂˣ :=
  (Matrix.toLin ((Pi.basisFun ℂ (Fin N)).tensorProduct (Pi.basisFun ℂ (Fin N)))
      ((Pi.basisFun ℂ (Fin N)).tensorProduct (Pi.basisFun ℂ (Fin N))) (jonesRMatrix N),
    Matrix.toLin' (jonesEnhancementMatrix N),
    Units.mk0 (AkutsuDeguchiOhtsuki.sPow N (((N : ℂ) ^ 2 - 1) / 2)) (Complex.exp_ne_zero _), 1)

end ColoredJones

namespace QuantumSl2

variable (K : Type*) [Field K]

/-- Habiro's colour `P''(n) = ∏_{i=1}^{n-1} (V(2) - v^{2i-1} - v^{1-2i}) / {2n-1}_{2n-2}` in the
ring `R_K = K[V(2)]` of `sl₂`-modules (Garoufalidis–Lê's indexing, shifted by one from Habiro's),
for `n ≥ 1`. At `n = 0` GL's `{-1}_{-2}` is `0`, and the value is `0` (the empty expansion).
See more: garoufalidis-le-q-holonomic, §4, unnumbered (prose continuing the proof of Theorem 4).
Catalogue: qt-con-expansion-coefficients-r-n-k-of-p-n-in-the-basis-v-k. -/
def cyclotomicColor (v : Kˣ) (n : ℕ) : Polynomial K :=
  if n = 0 then 0 else
    (∏ i ∈ Ico 1 n, (repClass K 1 -
        Polynomial.C (((v ^ (2 * (i : ℤ) - 1) : Kˣ) : K) + ((v ^ (1 - 2 * (i : ℤ)) : Kˣ) : K)))) *
      Polynomial.C (balancedFallingProd v (2 * n - 1 : ℕ) (2 * n - 2))⁻¹

/-- The coefficient `R(n, k)` of `V(k)` in `P''(n) = ∑_{k=1}^{n} R(n, k) V(k)`:
`R(n, k) = (-1)^{n-k} {2k} / ({2n-1}! [2n]) · [2n; n-k]`, with `[2n] = {2n}/{1}` and GL's
binomial `[2n; n-k] = {2n}_{n-k} / {n-k}!`, which is `0` for `k > n`; at `k = 0` the factor
`{0}` is `0`. So `R(n, k) = 0` unless `1 ≤ k ≤ n`.
See more: garoufalidis-le-q-holonomic, §4, unnumbered (prose continuing the proof of Theorem 4).
Catalogue: qt-con-expansion-coefficients-r-n-k-of-p-n-in-the-basis-v-k. -/
def cyclotomicColorCoeff (v : Kˣ) (n k : ℕ) : K :=
  if k ≤ n then
    (-1) ^ (n - k) * balancedNum v (2 * k) /
        (balancedFallingProd v (2 * n - 1 : ℕ) (2 * n - 1) *
          (balancedNum v (2 * n) / balancedNum v 1)) *
      (balancedFallingProd v (2 * n) (n - k) / balancedFallingProd v (n - k : ℕ) (n - k))
  else 0

end QuantumSl2

section ProperQHypergeometric

variable {K : Type*} [Field K]

/-- The q-Pochhammer symbol `(A; q)_n = ∏_{i=0}^{n-1} (1 - A q^i)` for `n ≥ 0`, extended to
`n < 0` by `(A; q)_n = 1 / ∏_{i=1}^{-n} (1 - A q^{-i})`, the extension with
`(A; q)_{n+1} = (A; q)_n (1 - A q^n)` for every `n ∈ ℤ` (the index `a n + b·k + c` of
Definition 2.3 ranges over `ℤ`). Where `1 - A q^{-i}` vanishes the value is `0`.
See more: garoufalidis-le-q-holonomic, Definition 2.3.
Catalogue: qt-def-proper-q-hypergeometric-function. -/
def qPochhammerInt (A : K) (q : Kˣ) (n : ℤ) : K :=
  if 0 ≤ n then ∏ i ∈ range n.toNat, (1 - A * (q : K) ^ i)
  else (∏ i ∈ range (-n).toNat, (1 - A * (q : K)⁻¹ ^ (i + 1)))⁻¹

/-- The data of a proper q-hypergeometric term in `1 + r` variables `(n, k)`, `k ∈ ℤ^σ`: numerator
parameters `A_s ∈ K` with integer `a_s`, `b_s ∈ ℤ^σ`, `c_s`, denominator parameters `B_t`, `u_t`,
`v_t`, `w_t`, an integral quadratic form `Q` on `ℤ^{1+r}` and `ξ ∈ K^σ`. The source's ⸢variables⸣
`c_s, w_t` are integer shifts (a symbolic shift only contributes a constant factor, and constants
are numerator factors `(1 - c; q)_1`).
See more: garoufalidis-le-q-holonomic, Definition 2.3.
Catalogue: qt-def-proper-q-hypergeometric-function. -/
structure ProperQHypergeometricTerm (K : Type*) [Field K] (σ : Type*) where
  /-- The number of numerator factors. -/
  m : ℕ
  /-- The number of denominator factors. -/
  l : ℕ
  /-- The numerator parameters `A_s`. -/
  A : Fin m → K
  /-- The coefficients `a_s` of `n` in the numerator indices. -/
  a : Fin m → ℤ
  /-- The coefficient vectors `b_s` of `k` in the numerator indices. -/
  b : Fin m → σ → ℤ
  /-- The shifts `c_s` of the numerator indices. -/
  c : Fin m → ℤ
  /-- The denominator parameters `B_t`. -/
  B : Fin l → K
  /-- The coefficients `u_t` of `n` in the denominator indices. -/
  u : Fin l → ℤ
  /-- The coefficient vectors `v_t` of `k` in the denominator indices. -/
  v : Fin l → σ → ℤ
  /-- The shifts `w_t` of the denominator indices. -/
  w : Fin l → ℤ
  /-- The quadratic form `A(n, k)` in the exponent of `q`. -/
  form : QuadraticForm ℤ (Option σ → ℤ)
  /-- The vector `ξ ∈ K^σ` of the factor `ξ^k`. -/
  ξ : σ → K

namespace ProperQHypergeometricTerm

variable {σ : Type*} [Fintype σ]

/-- The function `F(n, k) = ∏_s (A_s; q)_{a_s n + b_s·k + c_s} / ∏_t (B_t; q)_{u_t n + v_t·k + w_t}
· q^{A(n, k)} ξ^k` of the data `D` (`ξ^k = ∏_i ξ_i^{k_i}`), `n = x none`, `k_i = x (some i)`.
See more: garoufalidis-le-q-holonomic, Definition 2.3.
Catalogue: qt-def-proper-q-hypergeometric-function. -/
def toFun (D : ProperQHypergeometricTerm K σ) (q : Kˣ) (x : Option σ → ℤ) : K :=
  (∏ s, qPochhammerInt (D.A s) q (D.a s * x none + ∑ i, D.b s i * x (some i) + D.c s)) /
      (∏ t, qPochhammerInt (D.B t) q (D.u t * x none + ∑ i, D.v t i * x (some i) + D.w t)) *
    ((q ^ D.form x : Kˣ) : K) * ∏ i, D.ξ i ^ x (some i)

end ProperQHypergeometricTerm

/-- A discrete function `F : ℤ^{1+r} → K` is proper q-hypergeometric (at the unit `q`; the source:
`K = ℚ(q)`) if it is, at every point, the value of the formula of some proper q-hypergeometric
data (the value `0` where a denominator vanishes).
See more: garoufalidis-le-q-holonomic, Definition 2.3.
Catalogue: qt-def-proper-q-hypergeometric-function. -/
def IsProperQHypergeometric {σ : Type*} [Fintype σ] (q : Kˣ) (F : (Option σ → ℤ) → K) : Prop :=
  ∃ D : ProperQHypergeometricTerm K σ, D.toFun q = F

end ProperQHypergeometric
