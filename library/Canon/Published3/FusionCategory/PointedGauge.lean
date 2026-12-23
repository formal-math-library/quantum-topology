import Mathlib.Algebra.Group.Basic

/-!
# Gauge transformations of pointed braided categories

The associator and the braiding of a pointed braided category are given by two functions `ω a b c`
and `R a b` with nonzero values, once a basis vector is chosen in the one-dimensional space of the
fusion of `a` and `b`, for all labels `a` and `b`.  Another choice multiplies these vectors by
scalars `u a b` and the functions by a coboundary.

## Main definitions

* `Published3.gaugeAssociator u ω`: the associator for the new basis vectors.
* `Published3.gaugeBraiding u R`: the braiding for the new basis vectors.
-/

namespace Published3

variable {G A : Type*} [DivisionCommMonoid A]

/-- The **gauge transformation** of the associator `ω` of a pointed fusion category, its F-symbols,
by `u`: the associator after the basis vector of the fusion of `a` and `b` has been multiplied by
`u a b`, for all labels `a` and `b`.

See more: bbcw-symmetry-fractionalization-defects p.22
Convention: all labels are invertible, so each scalar `u a b` belongs to one basis vector and the labels of the channels are left out. -/
def gaugeAssociator [Mul G] (u : G → G → A) (ω : G → G → G → A) (a b c : G) : A :=
  u a b * u (a * b) c * ω a b c / (u b c * u a (b * c))

/-- The **gauge transformation** of the braiding `R` of a pointed braided category, its R-symbols,
by `u`: the braiding after the basis vector of the fusion of `a` and `b` has been multiplied by
`u a b`, for all labels `a` and `b`.  Here the exchange takes the basis vector of the fusion of `b`
and `a` to `R a b` times that of the fusion of `a` and `b`.

See more: bbcw-symmetry-fractionalization-defects p.22
Convention: all labels are invertible, so each scalar `u a b` belongs to one basis vector and the labels of the channels are left out. -/
def gaugeBraiding (u : G → G → A) (R : G → G → A) (a b : G) : A :=
  u b a * R a b / u a b

end Published3
