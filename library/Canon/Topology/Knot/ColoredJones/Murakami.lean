import Mathlib.Data.Complex.Basic
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# The coloured Jones polynomial from the R-matrix of the `N`-dimensional representation

The `N`-dimensional coloured Jones polynomial `J_N` of a link is computed from a braid whose
closure is the link: Turaev's invariant of the braid for the enhanced Yang–Baxter operator
`(R, μ, q^{(N² - 1)/4}, 1)` on a space of dimension `N`, normalised so that the unknot has the
value `1`.  The parameter is formal: the ground field is `ℚ(r)` and `q = r⁴`, so that every
power of `q` that occurs is an integer power of `r`.

## Main definitions

* `ColoredJones.murakamiPartialTraces n A`: the iterated partial trace `Tr₁ (Tr₂ (⋯ (Tr_n A)))`
  of an operator on an `n`-th tensor power, given by its matrix.
* `ColoredJones.coloredJonesPolynomial N n w`: the polynomial `J_N` of the closure of the braid
  word `w` on `n` strands, an element of `ℚ(r)`.
* `ColoredJones.coloredJonesPolynomialAt N n w z`: the value of `J_N` at `r = z`, for a complex
  number `z`.
-/

namespace ColoredJones

variable {K : Type*} [Field K]

/-- The element `{m} = r^{2m} - r^{-2m}` of a field, for a unit `r` and an integer `m`: with `r`
for `q^{1/4}` it is `q^{m/2} - q^{-m/2}`. -/
def murakamiBracket (r : Kˣ) (m : ℤ) : K := ((r ^ (2 * m) : Kˣ) : K) - ((r ^ (-(2 * m)) : Kˣ) : K)

/-- The product `{m}! = {1} {2} ⋯ {m}` of the elements `ColoredJones.murakamiBracket`, with
`{0}! = 1`. -/
def murakamiBracketFactorial (r : Kˣ) (m : ℕ) : K :=
  ∏ j ∈ Finset.range m, murakamiBracket r ((j : ℤ) + 1)

/-- The R-matrix of the `N`-dimensional representation on the tensor square of the space with
basis `e₀, …, e_{N-1}`, for a unit `r` standing for `q^{1/4}`.  The entry in row `(i, j)` and
column `(k, l)` is the coefficient `R^{ij}_{kl}` of `e_i ⊗ e_j` in the image of `e_k ⊗ e_l`: for
`l = i + m` and `k = j - m` with `m ≥ 0` it is
`{l}! {N-1-k}! / ({i}! {m}! {N-1-j}!) · q^{(i-(N-1)/2)(j-(N-1)/2) - m(i-j)/2 - m(m+1)/4}`,
where the power of `q` is `r` to the power `(2i-N+1)(2j-N+1) - 2m(i-j) - m(m+1)`, and it is zero
otherwise. -/
def murakamiRMatrix (r : Kˣ) (N : ℕ) : Matrix (Fin N × Fin N) (Fin N × Fin N) K :=
  Matrix.of fun p s =>
    if (p.1 : ℕ) ≤ (s.2 : ℕ) ∧ (p.1 : ℕ) + (p.2 : ℕ) = (s.1 : ℕ) + (s.2 : ℕ) then
      murakamiBracketFactorial r (s.2 : ℕ) * murakamiBracketFactorial r (N - 1 - (s.1 : ℕ)) /
        (murakamiBracketFactorial r (p.1 : ℕ) * murakamiBracketFactorial r ((s.2 : ℕ) - (p.1 : ℕ)) *
          murakamiBracketFactorial r (N - 1 - (p.2 : ℕ))) *
      ((r ^ ((2 * ((p.1 : ℕ) : ℤ) - (N : ℤ) + 1) * (2 * ((p.2 : ℕ) : ℤ) - (N : ℤ) + 1) -
          2 * (((s.2 : ℕ) : ℤ) - ((p.1 : ℕ) : ℤ)) * (((p.1 : ℕ) : ℤ) - ((p.2 : ℕ) : ℤ)) -
          (((s.2 : ℕ) : ℤ) - ((p.1 : ℕ) : ℤ)) * (((s.2 : ℕ) : ℤ) - ((p.1 : ℕ) : ℤ) + 1)) : Kˣ) : K)
    else 0

/-- The diagonal matrix `μ` on the space with basis `e₀, …, e_{N-1}`: it multiplies `e_i` by
`q^{(2i-N+1)/2}`, which is `r^{2(2i-N+1)}` for the unit `r` standing for `q^{1/4}`. -/
def murakamiMu (r : Kˣ) (N : ℕ) : Matrix (Fin N) (Fin N) K :=
  Matrix.diagonal fun i => ((r ^ (2 * (2 * ((i : ℕ) : ℤ) - (N : ℤ) + 1)) : Kˣ) : K)

/-- The matrix of a braid word `w` on `n` strands on the `n`-th tensor power of the space with
basis `e₀, …, e_{N-1}`, in the basis `e_{x 0} ⊗ ⋯ ⊗ e_{x (n-1)}` indexed by the maps
`x : Fin n → Fin N`.  The letter `(i, true)`, the generator that crosses the strands `i` and
`i + 1` counted from `0`, acts on the tensor factors `i` and `i + 1` by the R-matrix
`ColoredJones.murakamiRMatrix` and on the other factors by the identity; the letter `(i, false)`,
its inverse, acts there by the inverse of the R-matrix; the word acts by the product of the
matrices of its letters in their order. -/
noncomputable def murakamiWordMatrix (r : Kˣ) (N n : ℕ) (w : List (Fin (n - 1) × Bool)) :
    Matrix (Fin n → Fin N) (Fin n → Fin N) K :=
  (w.map fun c => Matrix.of fun (x y : Fin n → Fin N) =>
    if ∀ t : Fin n, (t : ℕ) ≠ (c.1 : ℕ) → (t : ℕ) ≠ (c.1 : ℕ) + 1 → x t = y t then
      (if c.2 then murakamiRMatrix r N else (murakamiRMatrix r N)⁻¹)
        (x ⟨c.1, by have := c.1.isLt; omega⟩, x ⟨c.1 + 1, by have := c.1.isLt; omega⟩)
        (y ⟨c.1, by have := c.1.isLt; omega⟩, y ⟨c.1 + 1, by have := c.1.isLt; omega⟩)
    else 0).prod

/-- The iterated partial trace `Tr₁ (Tr₂ (⋯ (Tr_n A)))` of an operator `A` on the `n`-th tensor
power of a space with basis `e₀, …, e_{N-1}`.  The operator is given by its matrix in the basis
`e_{x 0} ⊗ ⋯ ⊗ e_{x (n-1)}` indexed by the maps `x : Fin n → Fin N`.  The partial trace over the
last tensor factor of an operator on `n + 1` factors is the operator on `n` factors whose entry
at `(x, y)` is the sum over `j` of the entries at `((x, j), (y, j))`; the traces are taken over
the last factor, one after the other, until no factor is left, so that the last of them is the
trace of a matrix on the space itself.

See more: cdm-vassiliev-book p.324
See more: detcherry-kalfagianni-yang-tv-volume p.6
Convention: on no factor (`n = 0`) the matrix has one entry, which is the value. -/
def murakamiPartialTraces {N : ℕ} : (n : ℕ) → Matrix (Fin n → Fin N) (Fin n → Fin N) K → K
  | 0, A => A default default
  | n + 1, A => murakamiPartialTraces n
      (Matrix.of fun x y => ∑ j : Fin N, A (Fin.snoc x j) (Fin.snoc y j))

/-- The `N`-dimensional coloured Jones polynomial `J_N(L; q)` of the link `L` that is the closure
of the braid word `w` on `n` strands, an element of the field `ℚ(r)` of rational functions in
the indeterminate `r`, with `q = r⁴`.  Let `Φ` be the matrix of the word on the `n`-th tensor
power of the `N`-dimensional space, in which a generator acts by the R-matrix and its inverse by
the inverse matrix (`ColoredJones.murakamiWordMatrix`), let `μ^{⊗n}` be the tensor power of the
diagonal matrix `ColoredJones.murakamiMu`, and let `e` be the exponent sum of the word.  Turaev's
invariant of the braid for the enhanced Yang–Baxter operator `(R, μ, q^{(N² - 1)/4}, 1)` is
`(q^{(N² - 1)/4})^{-e}` times the iterated partial trace of `Φ μ^{⊗n}`, and `J_N(L; q)` is this
invariant times `{1}/{N}`, so that the unknot has the value `1`.

See more: cdm-vassiliev-book p.324
See more: detcherry-kalfagianni-yang-tv-volume p.6
Convention: a letter `(i, true)` is the generator on the strands `i`, `i + 1` counted from 0 and `(i, false)` its inverse; `N = 0` gives 0; the word on no strand gives `{1}/{N}`. -/
noncomputable def coloredJonesPolynomial (N n : ℕ) (w : List (Fin (n - 1) × Bool)) : RatFunc ℚ :=
  ((Units.mk0 RatFunc.X RatFunc.X_ne_zero : (RatFunc ℚ)ˣ) ^ ((N : ℤ) ^ 2 - 1) : (RatFunc ℚ)ˣ) ^
      (-(w.map fun c => if c.2 then (1 : ℤ) else -1).sum) *
    murakamiPartialTraces n
      (murakamiWordMatrix (Units.mk0 RatFunc.X RatFunc.X_ne_zero : (RatFunc ℚ)ˣ) N n w *
        Matrix.of fun x y => ∏ t : Fin n,
          murakamiMu (Units.mk0 RatFunc.X RatFunc.X_ne_zero : (RatFunc ℚ)ˣ) N (x t) (y t)) *
    (murakamiBracket (Units.mk0 RatFunc.X RatFunc.X_ne_zero : (RatFunc ℚ)ˣ) 1 /
      murakamiBracket (Units.mk0 RatFunc.X RatFunc.X_ne_zero : (RatFunc ℚ)ˣ) (N : ℤ))

/-- The value at `r = z`, for a complex number `z`, of the `N`-dimensional coloured Jones
polynomial of the closure of the braid word `w` on `n` strands: the polynomial
`ColoredJones.coloredJonesPolynomial N n w` is written in lowest terms as a quotient of two
polynomials in `r` with rational coefficients, and `z` is put for `r` in both.  The value is
defined when the denominator in lowest terms does not vanish at `z`.

See more: cdm-vassiliev-book p.324
See more: detcherry-kalfagianni-yang-tv-volume p.6
Convention: where the denominator in lowest terms vanishes at `z` the value is 0; `z = 0` is not excluded. -/
noncomputable def coloredJonesPolynomialAt (N n : ℕ) (w : List (Fin (n - 1) × Bool)) (z : ℂ) : ℂ :=
  RatFunc.eval (algebraMap ℚ ℂ) z (coloredJonesPolynomial N n w)

end ColoredJones
