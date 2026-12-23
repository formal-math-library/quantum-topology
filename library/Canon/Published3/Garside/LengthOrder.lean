/-
The order of a group with a length function, and factorisations of minimal length.
-/
import Mathlib.Algebra.BigOperators.Group.List.Defs
import Mathlib.Algebra.Group.Defs
import Mathlib.Data.Set.Defs

/-!
# Groups with a length function

A length on a group `G`, for instance the least number or the least total weight of generators in a
product equal to the given element, makes `G` an ordered set: `x` is below `y` if some shortest
product for `y` begins with a shortest product for `x`.

## Main definitions

* `Published3.PrefixLE l x y`: `x` is below `y`.
* `Published3.IsLengthAdditive l L`: the length of the product of the list `L` is the sum of the
  lengths of its members.
* `Published3.IsIncreasingFactorization l S r u L`: the list `L` is an increasing factorisation of
  `u` into members of `S`.
-/

namespace Published3

variable {G R : Type*} [Group G] [AddMonoid R]

/-- The *prefix order* of a group `G` with the length `l`: the element `x` is below `y` if
`l x + l (x⁻¹ * y) = l y`.  The interval `[1, w]` of this order consists of the elements below `w`.

See more: paolini-salvetti-proof-k-i p.11
Convention: any function `l` is allowed as length; the relation is a partial order for a length that is positive outside `1`, vanishes at `1` and satisfies the triangle inequality. -/
def PrefixLE (l : G → R) (x y : G) : Prop :=
  l x + l (x⁻¹ * y) = l y

/-- The length is *additive* on the product `x₁ x₂ ⋯ x_d` of the list `L = [x₁, …, x_d]`:
`l (x₁ x₂ ⋯ x_d) = l x₁ + l x₂ + ⋯ + l x_d`.

See more: paolini-salvetti-proof-k-i p.12 -/
def IsLengthAdditive (l : G → R) (L : List G) : Prop :=
  l L.prod = (L.map l).sum

/-- The list `L = [r₁, …, r_m]` is an *increasing factorisation* of `u` for the generators `S` and
the relation `r`: each `rᵢ` is a generator, `r₁ ⋯ r_m = u` is a factorisation of minimal length, and
`rᵢ` comes before `rⱼ` for `i < j`.

See more: paolini-salvetti-proof-k-i p.64
Convention: the order of the generators is any relation on the group. -/
structure IsIncreasingFactorization {G R : Type*} [Group G] [AddMonoid R] (l : G → R) (S : Set G)
    (r : G → G → Prop) (u : G) (L : List G) : Prop where
  mem (t : G) (ht : t ∈ L) : t ∈ S
  prod_eq : L.prod = u
  isLengthAdditive : IsLengthAdditive l L
  pairwise : L.Pairwise r

end Published3
