/-
PBW bases of algebras, their leading terms, and the degree of De Concini and Kac.
-/
import Mathlib.Algebra.Algebra.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.ENat.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Prod.Lex
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.Order.PiLex

/-!
# PBW bases

A PBW basis of an algebra `A` consists of the ordered monomials `x₁^(a₁) ⋯ x_n^(a_n)` in finitely
many elements `x_i`, each with exponents below a bound, its height.  For the Nichols algebras of
finite Cartan type and for quantized enveloping algebras the `x_i` are the root vectors, and a
product of two monomials has the monomial with the sum of the exponents as its leading term.

## Main definitions

* `Published3.orderedMonomial x a`: the ordered monomial.
* `Published3.IsPBWBasis k x N`: the ordered monomials with exponents below `N` are a basis.
* `Published3.HasLeadingTerms d b`: products of members of the basis `b` have leading terms, for the
  degree `d` of their exponents.
* `Published3.deConciniKacDegree h a`: the degree of De Concini and Kac.
-/

namespace Published3

variable {ι A : Type*} [Fintype ι] [LinearOrder ι]

/-- The **ordered monomial** `x^a = x₁^(a₁) x₂^(a₂) ⋯ x_n^(a_n)` in the elements `x_i` of a monoid,
for `i` in a finite totally ordered set: the product of the powers in increasing order of `i`.

See more: mpsw-cohomology-finite-dimensional p.8 -/
def orderedMonomial [Monoid A] (x : ι → A) (a : ι → ℕ) : A :=
  (Finset.univ.sort.map fun i => x i ^ a i).prod

/-- The elements `x_i` of the algebra `A` over `k`, for `i` in a finite totally ordered set, give a
**PBW basis** of `A` with the heights `N_i`: the ordered monomials `x^a` with `a_i < N_i` for all `i`
are pairwise different and form a basis of `A`.  For `N_i = ∞` all powers of `x_i` occur.

See more: mpsw-cohomology-finite-dimensional p.8 -/
def IsPBWBasis (k : Type*) [CommRing k] [Ring A] [Algebra k A] (x : ι → A) (N : ι → ℕ∞) : Prop :=
  ∃ b : Module.Basis {a : ι → ℕ // ∀ i, a i < N i} k A, ∀ a, b a = orderedMonomial x a

/-- The basis `b` of the algebra `A` over `k`, indexed by an additive monoid `M` of exponents, **has
leading terms** for the degree `d` of the exponents, with values in a totally ordered set: the product
of two members is `b a * b a' = c • b (a + a') + ⋯` with a unit `c` of `k`, where the dots stand for a
linear combination of members `b e` of smaller degree, `d e < d (a + a')`.

See more: standard notion (De Concini and Kac, Representations of quantum groups at roots of 1, Section 1.7) -/
def HasLeadingTerms {k M D : Type*} [CommRing k] [Ring A] [Algebra k A] [AddMonoid M]
    [LinearOrder D] (d : M → D) (b : Module.Basis M k A) : Prop :=
  ∀ a a', ∃ c : kˣ, b a * b a' - c • b (a + a') ∈ Submodule.span k (b '' {e | d e < d (a + a')})

omit [LinearOrder ι] in
/-- The **degree of De Concini and Kac** of a monomial `x₁^(a₁) ⋯ x_n^(a_n)` in root vectors of roots
of heights `h_i`: the tuple `(∑ a_i h_i, a_n, …, a_2, a_1)`.  Degrees are compared lexicographically:
first by the total height, then by the exponent of the last root vector, and so on down to the first.

See more: mpsw-cohomology-finite-dimensional p.8
Convention: the first entry is the total height `∑ a_i h_i`, as in De Concini and Kac; the page prints a product sign in the place of the sum. -/
def deConciniKacDegree (h a : ι → ℕ) : ℕ ×ₗ Colex (ι → ℕ) :=
  toLex (∑ i, a i * h i, toColex a)

end Published3
