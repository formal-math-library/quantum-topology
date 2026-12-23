/-
The tropicalisation of the basic mutation of an algebraic torus.
-/
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Algebra.Group.Int.Defs

/-!
# Tropical basic mutations

The tori of a cluster variety are glued along birational maps `μ_(n, m)` of a torus with cocharacter
lattice `N`, one for a vector `n` in `N` and a character `m` that vanishes on `n`. They have no
subtractions, so they act on the points of the torus with values in the integers with maximum and
sum. These points form the lattice `N`, and the action on them is piecewise linear.

## Main definition

* `Published2.TropicalMutation.basic`: the action of `μ_(n, m)` on `N`.
-/

namespace Published2.TropicalMutation

variable {N : Type*} [AddCommGroup N]

/-- The *tropicalisation of the basic mutation* `μ_(n, m)` of a torus with cocharacter lattice `N`,
the birational map that pulls a character `z ^ f` back to `z ^ f * (1 + z ^ m) ^ f n`: where `m` is
positive, it adds to a vector `x` of `N` the multiple `m x` of `n`, and elsewhere it is the
identity.

For the vector `v k` and the character `d k • e k` that a seed has for an index `k` this is the
piecewise linear transformation `T k` of the lattice `M°`.

See more: ghkk-canonical-bases-cluster p.35
See more: ghkk-canonical-bases-cluster p.29
Convention: the Fock–Goncharov tropicalisation, with the maximum as the sum; for any abelian group `N`. -/
def basic (n : N) (m : N →+ ℤ) (x : N) : N :=
  x + max (m x) 0 • n

end Published2.TropicalMutation
