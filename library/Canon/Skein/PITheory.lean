import Canon.Skein.Representations
import Canon.Algebra.Central.Simple
import Mathlib.Algebra.FreeAlgebra
import Mathlib.Algebra.Central.Defs
import Mathlib.RingTheory.SimpleRing.Defs
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Logic.Equiv.Fin.Basic

open scoped TensorProduct

namespace Canon.Skein

/-- [FKL unicity §2.3, prose] The ring `Z⟨x1,...,xn⟩` of noncommuting polynomials in `n`
indeterminates with integer coefficients: the free associative unital `ℤ`-algebra on `Fin n`.
See more: fkl-unicity, §2.3, unnumbered.
Catalogue: qt-not-free-associative-ring-on-n-generators--skein-flat. -/
abbrev NCPoly (n : ℕ) : Type := FreeAlgebra ℤ (Fin n)

/-- [FKL unicity §2.3, prose] The total exponent of the variable `i` in a monomial `w`: the
number of occurrences of `i` among the letters of the underlying word of `w`.
See more: fkl-unicity, §2.3, unnumbered.
Catalogue: qt-def-linear-polynomial-in-a-variable--skein-flat. -/
def monomialExponent {n : ℕ} (w : FreeMonoid (Fin n)) (i : Fin n) : ℕ :=
  (FreeMonoid.toList w).count i

/-- [FKL unicity §2.3, prose] The total degree of a monomial `w`: the length of its underlying
word, Mathlib's `FreeMonoid.length`.
See more: fkl-unicity, §2.3, unnumbered.
Catalogue: qt-def-monic-polynomial-noncommutative--skein-flat. -/
abbrev monomialDegree {n : ℕ} (w : FreeMonoid (Fin n)) : ℕ :=
  FreeMonoid.length w

/-- [FKL unicity §2.3, prose] The expansion of `p ∈ Z⟨x1,...,xn⟩` as an integer-coefficient sum
of monomials, via the canonical isomorphism of the free algebra with the monoid algebra of the
free monoid on `Fin n`.
See more: fkl-unicity, §2.3, unnumbered.
Catalogue: qt-not-free-associative-ring-on-n-generators--skein-flat. -/
noncomputable def monomials {n : ℕ} (p : NCPoly n) : MonoidAlgebra ℤ (FreeMonoid (Fin n)) :=
  FreeAlgebra.equivMonoidAlgebraFreeMonoid p

/-- [FKL unicity §2.3, prose] `p` is linear in the variable `i`: every monomial appearing in `p`
with nonzero coefficient has total exponent `1` in `xi`.
See more: fkl-unicity, §2.3, unnumbered.
Catalogue: qt-def-linear-polynomial-in-a-variable--skein-flat. -/
def IsLinearIn {n : ℕ} (p : NCPoly n) (i : Fin n) : Prop :=
  ∀ w ∈ (monomials p).coeff.support, monomialExponent w i = 1

/-- [FKL unicity §2.3, prose] `p` is multilinear: it is linear in every one of its `n`
variables.
See more: fkl-unicity, §2.3, unnumbered.
Catalogue: qt-def-multilinear-polynomial--skein-flat. -/
def IsMultilinear {n : ℕ} (p : NCPoly n) : Prop :=
  ∀ i : Fin n, IsLinearIn p i

/-- [FKL unicity §2.3, prose] `p` is monic: among its terms of highest total degree (the
monomials of its support attaining the maximal degree occurring in `p`), at least one has
coefficient `1` or `-1`.
See more: fkl-unicity, §2.3, unnumbered.
Catalogue: qt-def-monic-polynomial-noncommutative--skein-flat. -/
def IsMonic {n : ℕ} (p : NCPoly n) : Prop :=
  ∃ w ∈ (monomials p).coeff.support,
    monomialDegree w = (monomials p).coeff.support.sup monomialDegree ∧
      ((monomials p).coeff w = 1 ∨ (monomials p).coeff w = -1)

/-- [FKL unicity §2.3, prose] Evaluating `p ∈ Z⟨x1,...,xn⟩` at `r : Fin n → R` in an associative
ring `R`: the image of `p` under the lift of `r` to the (unique, since `R` is canonically a
`ℤ`-algebra) `ℤ`-algebra homomorphism out of the free algebra.
See more: fkl-unicity, §2.3, unnumbered.
Catalogue: qt-not-f-r-evaluations-of-a-polynomial-on-a-ring--skein-flat. -/
def polyEval {n : ℕ} (p : NCPoly n) {R : Type*} [Ring R] (r : Fin n → R) : R :=
  FreeAlgebra.lift ℤ r p

/-- [FKL unicity §2.3, prose] `p` is a polynomial identity for `R`: `f(R) = {0}`, i.e. `p`
vanishes at every substitution of elements of `R` for its variables.
See more: fkl-unicity, §2.3, unnumbered.
Catalogue: qt-def-polynomial-identity--skein-flat. -/
def IsPolynomialIdentity {n : ℕ} (p : NCPoly n) (R : Type*) [Ring R] : Prop :=
  ∀ r : Fin n → R, polyEval p r = 0

/-- [FKL unicity §2.3, prose] `R` is a PI ring: it satisfies a monic polynomial identity.
See more: fkl-unicity, §2.3, unnumbered.
Catalogue: qt-def-pi-ring-ring-satisfying-a-polynomial-identity--skein-flat. -/
def IsPIRing (R : Type*) [Ring R] : Prop :=
  ∃ (n : ℕ) (p : NCPoly n), IsMonic p ∧ IsPolynomialIdentity p R

/-- [FKL unicity §2.3, prose] `p` is homogeneous of degree `d`: every monomial appearing in `p`
with nonzero coefficient has total degree `d`.
See more: fkl-unicity, §2.3, unnumbered.
Catalogue: qt-def-central-polynomial--skein-flat. -/
def IsHomogeneousOfDegree {n : ℕ} (p : NCPoly n) (d : ℕ) : Prop :=
  ∀ w ∈ (monomials p).coeff.support, monomialDegree w = d

/-- [FKL unicity §2.3, prose] `p` is a central polynomial for `R`: it is homogeneous of some
positive degree, `f(R) ⊆ Z(R)` under every substitution, and `p` is not a polynomial identity
for `R` (i.e. `f(R) ≠ {0}`).
See more: fkl-unicity, §2.3, unnumbered.
Catalogue: qt-def-central-polynomial--skein-flat. -/
def IsCentralPolynomial {n : ℕ} (p : NCPoly n) (R : Type*) [Ring R] : Prop :=
  (∃ d : ℕ, 0 < d ∧ IsHomogeneousOfDegree p d) ∧
    (∀ r : Fin n → R, polyEval p r ∈ Subring.center R) ∧ ¬ IsPolynomialIdentity p R

/-- [FKL unicity §2.3, prose] `D` is a central simple algebra over the field `k`: `D` has no
nontrivial two-sided ideals, the image of `k` in `D` is exactly the centre of `D`
(`Algebra.IsCentral k D`), and `D` is finite-dimensional over `k`. Naturally regarded as a
`k`-algebra via the given `Algebra k D` instance. This is the library's single carrier
`Algebra.IsCentralSimple` of `Canon.Algebra.Central.Simple`, under the name the skein statement
files use; nothing is redefined here.
See more: fkl-unicity, §2.3, unnumbered.
Catalogue: qt-def-pi-degree--skein-flat. -/
abbrev IsCentralSimpleAlgebra (k : Type*) [Field k] (D : Type*) [Ring D] [Algebra k D] : Prop :=
  Algebra.IsCentralSimple k D

/-- [FKL unicity §2.3, prose; cited from McConnell–Robson [31], Chapter 13] `n` is the PI degree
of the central simple algebra `D` over `k`: `n` is positive and, after extending scalars to the
algebraic closure `k̄` of `k`, `D` becomes isomorphic as a `k̄`-algebra to the `n × n` matrix
algebra over `k̄`. (That such an `n` exists and is unique is the theorem-level content recorded
on `fkl-unicity-def-pi-degree`; only the characterising property is defined here.)
See more: fkl-unicity, §2.3, unnumbered.
Original citation: McConnell, Robson, Noncommutative Noetherian rings.
See more: Frohman–Kania-Bartoszynska–Lê, Unicity for representations of the Kauffman bracket skein
algebra, arXiv:1707.09234, §2.3, for the PI degree of a central simple algebra; Colliot-Thélène,
Skorobogatov, The Brauer–Grothendieck group, Theorem 1.2.6; Edixhoven, van der Geer, Moonen, Abelian
Varieties.
Catalogue: qt-def-pi-degree--skein-flat. -/
def IsPIDegree (k : Type*) [Field k] (D : Type*) [Ring D] [Algebra k D] (n : ℕ) : Prop :=
  letI := Algebra.TensorProduct.rightAlgebra (R := k) (A := D) (B := AlgebraicClosure k)
  0 < n ∧ Nonempty
    (D ⊗[k] AlgebraicClosure k ≃ₐ[AlgebraicClosure k] Matrix (Fin n) (Fin n) (AlgebraicClosure k))

/-- [FKL unicity §2.3, prose; cited from Artin [4] and McConnell–Robson [31], §13.5] The `n`-th
Razmyslov polynomial `gₙ ∈ ℤ⟨x₁, …, x_{2n²+2}⟩`, multilinear of degree `2n² + 2`: the Razmyslov
transform, in `z`, of `∑ᵢ c(x₁, …, z xᵢ w, …, x_{n²}; y)`, where
`c = ∑_σ sgn σ · x_{σ 1} y₁ ⋯ x_{σ n²} y_{n²}` is the Capelli polynomial; written out,
`gₙ = ∑_σ sgn σ ∑_k x_{σ k} w y_k x_{σ(k+1)} ⋯ y_{n²} z x_{σ 1} y₁ ⋯ x_{σ(k-1)} y_{k-1}`.
The word for `σ` and `k` is the cyclic rotation of `x_{σ 0} y₀ ⋯ x_{σ(n²-1)} y_{n²-1} z` that
starts at `x_{σ k}`, with `w` inserted right after that first letter; this is the construction of
`FreeAlgebra.razmyslov n` in `Canon.RingTheory.PolynomialIdentity.Basic`, with its variables
`Fin (n²) ⊕ Fin (n²) ⊕ Fin 2` relabelled along the explicit equivalence `e` with `Fin (2n² + 2)`
sending `xᵢ ↦ i`, `yᵢ ↦ n² + i`, `z ↦ 2n²`, `w ↦ 2n² + 1`. For `n = 0` the sum over the positions
`k : Fin 0` is empty and `g₀ = 0` (the source's `n` is a PI degree, so `n ≥ 1`).
See more: fkl-unicity, §2.3, unnumbered.
Original citation: Artin, Noncommutative Rings.
See more: Drensky, Weak polynomial identities and their applications, arXiv:2007.13634, §3 (Theorem
3.5) (after Artin, 1999), as a definition of `gₙ`; fkl-unicity §2.3.
Original citation: McConnell, Robson, Noncommutative Noetherian rings.
See more: Drensky, Weak polynomial identities and their applications, arXiv:2007.13634, §3 (Theorem
3.5), as a definition of `gₙ` and for its centrality; fkl-unicity §2.3.
Catalogue: qt-def-razmyslov-polynomial--skein-flat. -/
noncomputable def razmyslov (n : ℕ) : NCPoly (2 * n ^ 2 + 2) :=
  let e : Fin (n ^ 2) ⊕ Fin (n ^ 2) ⊕ Fin 2 ≃ Fin (2 * n ^ 2 + 2) :=
    ((Equiv.sumCongr (Equiv.refl _) finSumFinEquiv).trans finSumFinEquiv).trans
      (finCongr (by ring))
  ∑ σ : Equiv.Perm (Fin (n ^ 2)), ∑ k : Fin (n ^ 2), ((Equiv.Perm.sign σ : ℤˣ) : ℤ) •
    ((((((List.finRange (n ^ 2)).flatMap fun i => [e (.inl (σ i)), e (.inr (.inl i))]) ++
      [e (.inr (.inr 0))]).rotate (2 * k)).insertIdx 1 (e (.inr (.inr 1)))).map
        (FreeAlgebra.ι ℤ)).prod

/-- [FKL unicity §2.3, prose; cited from Artin [4] and McConnell–Robson [31], §13.5] Helper
predicate: `g` has the properties of an `n`-th Razmyslov polynomial that FKL use, namely a
multilinear polynomial in `2n² + 2` variables, homogeneous of that same degree, which is a
central polynomial for every central simple algebra of PI degree `n`. The polynomial itself is
`razmyslov n`; that it has these properties is the cited fact recorded on
`fkl-unicity-def-razmyslov-polynomial`. The predicate does NOT determine `gₙ`: it is closed under
negation `g ↦ -g`, and at `n = 0` it holds of every multilinear polynomial of degree `2` in the
two variables (no algebra has PI degree `0`, so centrality is vacuous there). Statements about
`gₙ` itself must use `razmyslov n`.
See more: fkl-unicity, §2.3, unnumbered.
Catalogue: qt-def-razmyslov-polynomial--skein-flat. -/
def IsRazmyslovPolynomial (n : ℕ) (g : NCPoly (2 * n ^ 2 + 2)) : Prop :=
  IsMultilinear g ∧ IsHomogeneousOfDegree g (2 * n ^ 2 + 2) ∧
    ∀ (k D : Type*) [Field k] [Ring D] [Algebra k D],
      IsCentralSimpleAlgebra k D → IsPIDegree k D n → IsCentralPolynomial g D

end Canon.Skein
