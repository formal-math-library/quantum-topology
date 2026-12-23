/-
The multiplicities of the decorations of a grid diagram in a domain on its torus.
-/
import Canon.Grid.Diagram
import Canon.Grid.Rect
import Mathlib.Algebra.MvPolynomial.Basic

/-!
# Multiplicities of the decorations in a domain

Let `G` be a grid diagram of grid number `n`.  The `n` vertical and the `n` horizontal circles cut
its torus into `n * n` little squares, the two-cells of a cell structure.  A domain between two
grid states is a two-chain of this structure; it is recorded by the function that takes a square
`(i, j)`, in column `i` and row `j`, to its coefficient.  The differential of the grid complex and
the gradings of the grid states read off how often each decoration appears in a domain.

## Main definitions

* `Published3.Grid.oMultiplicity G p i`: the multiplicity `O_i(p)` of the `O` of column `i`.
* `Published3.Grid.xMultiplicity G p i`: the multiplicity `X_i(p)` of the `X` of column `i`.
* `Published3.Grid.uMonomial k G p`: the monomial `U_1^{O_1(p)} ⋯ U_n^{O_n(p)}`.
-/

namespace Published3.Grid

variable {n : ℕ}

/-- The multiplicity `O_i(p)` with which the `O` of column `i` of the grid diagram `G` appears in
the domain `p`: the coefficient, in the two-chain `p`, of the little square that carries this `O`.
For the chain of an embedded rectangle `r` it is `1` if the `O` lies in `r` and `0` otherwise; it
is then the exponent of the variable `U_i` with which `r` counts in the differential of the grid
complex.

See more: most-combinatorial-link-floer p.7
See more: most-combinatorial-link-floer p.3
Convention: an `O` has the number of its column; the little square in column `i` and row `j` is the pair `(i, j)`, columns being counted from the left and rows from the bottom; the number is defined for every two-chain `p` of the torus, not only for those whose boundary is a path between two grid states. -/
def oMultiplicity (G : Grid.Diagram n) (p : Fin n × Fin n → ℤ) (i : Fin n) : ℤ :=
  p (i, G.O i)

/-- The multiplicity `X_i(p)` with which the `X` of column `i` of the grid diagram `G` appears in
the domain `p`: the coefficient, in the two-chain `p`, of the little square that carries this `X`.
For the chain of an embedded rectangle `r` it is `1` if the `X` lies in `r` and `0` otherwise.

See more: most-combinatorial-link-floer p.7
Convention: an `X` has the number of its column; the little square in column `i` and row `j` is the pair `(i, j)`, columns being counted from the left and rows from the bottom; the number is defined for every two-chain `p` of the torus, not only for those whose boundary is a path between two grid states. -/
def xMultiplicity (G : Grid.Diagram n) (p : Fin n × Fin n → ℤ) (i : Fin n) : ℤ :=
  p (i, G.X i)

/-- The monomial `U_1^{O_1(p)} ⋯ U_n^{O_n(p)}` with which the maps between grid complexes count a
domain `p` without negative multiplicities: every variable `U_i` is raised to the multiplicity of
the `O` of column `i` in `p`.

See more: most-combinatorial-link-floer p.8
See more: most-combinatorial-link-floer p.14
See more: most-combinatorial-link-floer p.3
Convention: the variable `U_i` belongs to the `O` of column `i`; a negative multiplicity, which does not occur in the domains that the source counts, is replaced by the exponent `0`. -/
noncomputable def uMonomial (k : Type*) [CommSemiring k] (G : Grid.Diagram n)
    (p : Fin n × Fin n → ℤ) : MvPolynomial (Fin n) k :=
  ∏ i, MvPolynomial.X i ^ (oMultiplicity G p i).toNat

end Published3.Grid
