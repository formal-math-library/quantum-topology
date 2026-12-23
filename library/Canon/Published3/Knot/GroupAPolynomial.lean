/-
The A-polynomial of a group with two peripheral elements.
-/
import Canon.APolynomial

/-!
# The A-polynomial of a group with two elements

The A-polynomial is defined for every 3-manifold bounded by a torus with a basis of the fundamental
group of the torus.  It depends only on the fundamental group of the manifold and on the two
elements.

## Main definition

* `Published3.IsGroupAPolynomial G ℓ μ A`: the polynomial `A` is an A-polynomial of the group `G`
  with the elements `ℓ` and `μ`.
-/

namespace Published3

/-- The polynomial `A` in two variables with integer coefficients is an **A-polynomial of the group
`G` with the elements `ℓ` and `μ`**: its coefficients have no common factor, it has no repeated
factor, and its zero set is the union of the one-dimensional components of the Zariski closure of
the set of pairs `(l, m)` such that some representation `ρ` of `G` in `SL₂(ℂ)` makes `ρ ℓ` and `ρ μ`
upper triangular with upper left entries `l` and `m`.  It is determined up to sign.

In the source's case `G` is the fundamental group of a 3-manifold bounded by a torus, and `ℓ`, `μ`
are a basis of its peripheral subgroup; for a knot they are the longitude and a meridian.

See more: gukov-a-polynomial p.16 ; gukov-a-polynomial p.17
Convention: `X 0` is the eigenvalue `l` of `ℓ`, `X 1` the eigenvalue `m` of `μ`; all one-dimensional components are kept, with the factor `X 0 - 1` of the abelian representations of a knot group; without any, `A = 1` up to sign; `G`, `ℓ` and `μ` may be any group and elements. -/
def IsGroupAPolynomial (G : Type*) [Group G] (ℓ μ : G) (A : MvPolynomial (Fin 2) ℤ) : Prop :=
  IsAPolynomial G ℓ μ A

end Published3
