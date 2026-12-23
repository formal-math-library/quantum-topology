/-
The gradings of the monomials of a grid complex and its total Alexander filtration.
-/
import Canon.Grid.Homology
import Canon.Grid.State
import Mathlib.Algebra.MvPolynomial.Basic

/-!
# The total Alexander filtration of a grid complex

The grid complex `C⁻(G)` of a grid diagram `G` of grid number `n` is spanned over its coefficient
ring by the monomials `U₁^{m₁} ⋯ Uₙ^{mₙ} · x`, where `x` is a grid state.  Each of them has a Maslov
grading and, for every component of the link of `G`, an Alexander filtration level.  The sum of
these levels is its total Alexander grading, and the monomials of total Alexander grading at most
`s` span the level `s` of the total Alexander filtration.

## Main definitions

* `Published3.Grid.monomialMaslov G x m`: the Maslov grading of `U₁^{m₁} ⋯ Uₙ^{mₙ} · x`.
* `Published3.Grid.monomialAlexander G x m`: the total Alexander grading of this monomial.
* `Published3.Grid.totalAlexanderFiltration G k s`: the level `s` of the total Alexander
  filtration of the grid complex with coefficients in `k`.
-/

namespace Published3

namespace Grid

variable {n : ℕ}

/-- The **Maslov grading** of the monomial `U₁^{m₁} ⋯ Uₙ^{mₙ} · x` of the grid complex of a grid
diagram `G`: the number `M(x) - 2 (m₁ + ⋯ + mₙ)`, where `M` is the Maslov function on the grid
states.  Every variable lowers the grading by two.

See more: most-combinatorial-link-floer p.6 -/
def monomialMaslov (G : Grid.Diagram n) (x : Grid.State n) (m : Fin n → ℕ) : ℤ :=
  (G.generatorDegree (x, m)).1

/-- The **total Alexander grading** of the monomial `U₁^{m₁} ⋯ Uₙ^{mₙ} · x` of the grid complex of a
grid diagram `G`: the sum over the components of the link of its Alexander filtration levels.  The
level at a component is the Alexander function of this component at `x` minus the exponents of the
variables of its `O`s, so the sum is `A(x) - (m₁ + ⋯ + mₙ)`, where `A` is the sum of the Alexander
functions.

See more: most-combinatorial-link-floer p.48
See more: most-combinatorial-link-floer p.7 -/
def monomialAlexander (G : Grid.Diagram n) (x : Grid.State n) (m : Fin n → ℕ) : ℚ :=
  ∑ c, (G.generatorDegree (x, m)).2 c

/-- The level `s` of the **total Alexander filtration** of the grid complex `C⁻(G)` with
coefficients in `k`: the submodule over the polynomial ring `k[U₁, …, Uₙ]` spanned by the monomials
`U₁^{m₁} ⋯ Uₙ^{mₙ} · x` of total Alexander grading at most `s`.  For a knot this is the level `s` of
its Alexander filtration.

See more: most-combinatorial-link-floer p.48
See more: most-combinatorial-link-floer p.7
Convention: `k` is any commutative ring; the levels are indexed by the integers, the total Alexander grading of every monomial being an integer. -/
noncomputable def totalAlexanderFiltration (G : Grid.Diagram n) (k : Type*) [CommRing k] (s : ℤ) :
    Submodule (MvPolynomial (Fin n) k) (Grid.State n →₀ MvPolynomial (Fin n) k) :=
  Submodule.span (MvPolynomial (Fin n) k)
    {v | ∃ (x : Grid.State n) (m : Fin n →₀ ℕ), monomialAlexander G x m ≤ s ∧
      v = Finsupp.single x (MvPolynomial.monomial m 1)}

end Grid

end Published3
