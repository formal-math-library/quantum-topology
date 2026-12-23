/-
The Gauss sums of Murakami, Ohtsuki and Okada attached to linking matrices.
-/
import Canon.LinearAlgebra.Matrix.Inertia
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.ZMod.Basic

/-!
# Gauss sums of integer matrices in the sense of Murakami, Ohtsuki and Okada

An integer symmetric matrix `A` and a root of unity `q` give the Gauss sum
`∑_x q ^ (xᵀ A x)` over the vectors `x` modulo `N`.  Divided by the powers of the Gauss sums of
the `1 × 1` matrices `(1)` and `(-1)` whose exponents are the numbers of positive and of negative
eigenvalues of `A`, it becomes, on linking matrices of framed links in the 3-sphere, an
invariant of closed oriented 3-manifolds: that of Murakami, Ohtsuki and Okada times a power of
`√N` which is `1` for rational homology spheres.

## Main definitions

* `MurakamiOhtsukiOkada.root N`: `exp (2πi / N)` for odd `N`, `exp (πi / N)` for even `N`.
* `MurakamiOhtsukiOkada.gaussSum N q A`: the Gauss sum of `A`.
* `MurakamiOhtsukiOkada.normalisedGaussSum N q A`: the normalised Gauss sum of `A`.
-/

noncomputable section

namespace MurakamiOhtsukiOkada

variable (N : ℕ)

/-- The root of unity of Murakami, Ohtsuki and Okada attached to `N`: `exp (2πi / N)` if `N` is
odd and `exp (πi / N)` if `N` is even.

See more: standard textbooks
Convention: the source has `N ≥ 2`; at `N = 0` the value is `1`. -/
def root : ℂ :=
  if Odd N then Complex.exp (2 * Real.pi * Complex.I / N)
  else Complex.exp (Real.pi * Complex.I / N)

variable [NeZero N] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The Gauss sum `G_N(A) = ∑_x q ^ (xᵀ A x)` of an integer matrix `A`, the sum running over the
vectors `x` with entries in `ℤ/N`.  It is `1` for the empty matrix.

See more: standard textbooks
Convention: a vector modulo `N` is read on its representatives in `0, …, N - 1`; for symmetric `A` the choice is harmless when `q ^ N = 1`, or when `N` is even and `q ^ (2 * N) = 1`, the sources' cases. Stated for every square matrix and every `q`. -/
def gaussSum (q : ℂ) (A : Matrix ι ι ℤ) : ℂ :=
  ∑ x : ι → ZMod N, q ^ dotProduct (fun i => ((x i).val : ℤ))
    (A.mulVec fun i => ((x i).val : ℤ))

/-- The Gauss sum normalised by inertia, `G_N(A) / (γ₊ ^ σ₊ * γ₋ ^ σ₋)`, of an integer matrix
`A`: here `γ₊` and `γ₋` are the Gauss sums of the `1 × 1` matrices `(1)` and `(-1)` and `σ₊`, `σ₋`
are the numbers of positive and of negative eigenvalues of `A`, counted with multiplicity.  The
normalisation of Murakami, Ohtsuki and Okada's paper is by the phase and the modulus of `γ₊`,
`(γ₊ / |γ₊|) ^ (σ₋ - σ₊) * |γ₊| ^ (-m) * G_N(A)` for `A` of size `m`; it is this one divided by
`|γ₊| ^ ν`, `ν = m - σ₊ - σ₋` the nullity, where `|γ₊| = √N` at their root of unity.  The two agree
on nonsingular matrices; on the matrix `(0)`, which presents `S² × S¹`, they are `N` and `√N`.

See more: standard textbooks
Convention: normalised by inertia alone, each zero eigenvalue giving a further factor `|γ₊|` against the phase and modulus form, so `S² × S¹` has the value `N`; where `γ₊` or `γ₋` vanishes, not the sources' case, the quotient by `0` is `0`. -/
def normalisedGaussSum (q : ℂ) (A : Matrix ι ι ℤ) : ℂ :=
  gaussSum N q A /
    (gaussSum N q (1 : Matrix (Fin 1) (Fin 1) ℤ) ^ (A.map (Int.cast : ℤ → ℝ)).posInertia *
      gaussSum N q (-1 : Matrix (Fin 1) (Fin 1) ℤ) ^ (A.map (Int.cast : ℤ → ℝ)).negInertia)

end MurakamiOhtsukiOkada
