import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Analysis.Normed.Group.Defs

noncomputable section

open Finset

section Nonzero

/-- The nonzero elements `R* = R ∖ {0}` of a ring `R`. For a domain this is a multiplicative
submonoid (it is then `nonZeroDivisors R`); in general it is only a set.
More general than the source (§5, p. 21), where the notation is introduced for a ring `R`;
this declaration asks only for a type with a zero, and no ring structure.
See more: fkl-dimension-trace, §5, unnumbered (notation R*).
Catalogue: qt-not-nonzero-elements-of-a-ring-r. -/
def nonzeroElements (R : Type*) [Zero R] : Set R := {x | x ≠ 0}

end Nonzero

section PowAssociated

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- `x ≐ y` relative to a unit `u` of the ground ring: `x = u^k • y` for some integer `k`.
Costantino–Lê take `u = q`; Lê and Przytycki–Sikora take `u` the Kauffman variable `A`
(or `q^{1/2}`), so each source is the instance at its own unit.
See more: costantino-le-stated-skein, §2.1.
See more: le-triangular, §4.1, p. 17, prose.
See more: przytycki-sikora-skein-algebras-surfaces, §6, unnumbered, p. 18, prose.
Catalogue: qt-not-the-q-associate-relation-x-y. -/
def PowAssociated (u : Rˣ) (x y : M) : Prop :=
  ∃ k : ℤ, x = ((u ^ k : Rˣ) : R) • y

end PowAssociated

section QuantumInteger

variable {R : Type*} [CommSemiring R]

/-- The unbalanced quantum integer `(n)_a = a^{n-1} + ⋯ + a + 1`, which is `(a^n - 1)/(a - 1)`
whenever `a - 1` is invertible, and `n` at `a = 1`. Defined for every element `a` of a
commutative semiring; `(0)_a = 0`.
More general than the source (§7.1, p. 18), where `(n)_a` is given both as this sum and as a
quotient, for a nonzero complex parameter `a`. This declaration is the sum at every element of
any commutative semiring, `a = 0` (outside the source's parameters) and `a = 1` (where the
quotient is not defined) included.
See more: bonahon-wong-representations-I, §7.1, unnumbered.
Catalogue: qt-def-quantum-integer. -/
def quantumNat (a : R) (n : ℕ) : R := ∑ i ∈ range n, a ^ i

/-- The unbalanced quantum factorial `(n)_a! = (n)_a (n-1)_a ⋯ (1)_a`; `(0)_a! = 1`.
More general than the first source (Bonahon–Wong, §7.1, p. 18), which takes `a ∈ ℂ − {0}`:
this declaration is for every element of any commutative semiring, and the value `(0)_a! = 1`
(the empty product) is not stated there.
See more: bonahon-wong-representations-I, §7.1, unnumbered.
See more: lauda-categorification-quantum-sl2, §3.2, unnumbered (paragraph after equation 3.16).
Catalogue: qt-def-quantum-factorial. -/
def quantumFactorial (a : R) (n : ℕ) : R := ∏ k ∈ range n, quantumNat a (k + 1)

/-- The unbalanced quantum (Gaussian) binomial coefficient `binom(n,i)_q`, the polynomial in `q`
equal to `∏_{j=n-i+1}^{n} (1-q^j) / ∏_{j=1}^{i} (1-q^j)`, given by the q-Pascal rule
`binom(n+1,i+1)_q = binom(n,i)_q + q^{i+1} binom(n,i+1)_q`, `binom(n,0)_q = 1`, and
`binom(n,i)_q = 0` for `i > n`. Evaluated at any `q`, roots of unity included.
See more: costantino-le-stated-skein, §2.12, unnumbered.
See more: bonahon-wong-representations-I, §7.1, unnumbered.
Catalogue: qt-def-quantum-gaussian-binomial-coefficient. -/
def quantumChoose (q : R) : ℕ → ℕ → R
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, i + 1 => quantumChoose q n i + q ^ (i + 1) * quantumChoose q n (i + 1)

end QuantumInteger

section Balanced

variable {R : Type*} [CommRing R]

/-- The balanced quantum (t-)binomial coefficient
`[r choose p]_t = ∏_{j=0}^{p-1} (t^{r-j} - t^{-(r-j)}) / ∏_{j=1}^{p} (t^j - t^{-j})`,
for a unit `t`. Since `t^k - t^{-k} = t^{-k}(t^{2k} - 1)` the quotient is
`t^{-p(r-p)} binom(r,p)_{t²}`, which is the definition; it is `0` for `p > r`.
See more: berenstein-zelevinsky-quantum-cluster, §4.2, unnumbered, formula (4.11).
See more: lauda-categorification-quantum-sl2, §2.1, unnumbered.
See more: murakami-murakami-colored-jones-volume, p. 6, unnumbered (inside proof of Proposition 3.1).
Catalogue: qt-not-gaussian-binomial-coefficient. -/
def balancedQuantumChoose (t : Rˣ) (r p : ℕ) : R :=
  ((t ^ (-((p * (r - p) : ℕ) : ℤ)) : Rˣ) : R) * quantumChoose ((t : R) ^ 2) r p

end Balanced

namespace LaurentPolynomial

variable {R : Type*} [Semiring R] [Norm R]

/-- The L¹-norm `‖Σ_d a_d T^d‖ = Σ_d ‖a_d‖` of a Laurent polynomial, the sum of the norms
(for `ℤ`, `ℝ`, `ℂ`: absolute values) of its coefficients.
See more: detcherry-kalfagianni-yang-tv-volume, p. 21, unnumbered (recalled definition).
Catalogue: qt-def-l1-norm-of-a-laurent-polynomial. -/
def l1Norm (f : R[T;T⁻¹]) : ℝ := f.coeff.sum fun _ a => ‖a‖

end LaurentPolynomial

end
