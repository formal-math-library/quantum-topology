/-
The simplices of the interval complex of a group with a length function.
-/
import Canon.Published3.Garside.LengthOrder
import Mathlib.Algebra.Group.Action.Opposite

/-!
# Words of the interval complex

Let `w` be an element of a group with a length.  The interval complex of `w` has a simplex
`[x₁ | ⋯ | x_d]` for every factorisation of an element of the interval `[1, w]` into elements other
than `1` on which the length is additive.  The simplices of the covering of this complex given by
the group are pairs of an element of the group and such a word, as in the bar construction.

## Main definitions

* `Published3.IsIntervalWord l w L`: the list `L` is a simplex of the interval complex of `w`.
* `Published3.IsBarFace`: the faces of codimension one of a simplex of the bar construction.
* `Published3.rotateFactorization w L`: the first factor of a factorisation of `w` is moved to the
  end, where it becomes its conjugate by `w`.
-/

open scoped RightActions

namespace Published3

section Group

variable {G R : Type*} [Group G] [AddMonoid R]

/-- The list `L = [x₁, …, x_d]` is a *simplex `[x₁ | ⋯ | x_d]` of the interval complex* of `w`: the
`xᵢ` are elements of the interval `[1, w]` other than `1`, their product lies in `[1, w]`, and the
length is additive on this product.

See more: paolini-salvetti-proof-k-i p.12
Convention: `l` is any function and `w` any element; the source asks for a balanced interval. -/
structure IsIntervalWord (l : G → R) (w : G) (L : List G) : Prop where
  ne_one (x : G) (hx : x ∈ L) : x ≠ 1
  prefixLE (x : G) (hx : x ∈ L) : PrefixLE l x w
  prod_prefixLE : PrefixLE l L.prod w
  isLengthAdditive : IsLengthAdditive l L

/-- The *rotation* of a factorisation `w = x₁ x₂ ⋯ x_d`: the first factor is removed and its
conjugate `w⁻¹ * x₁ * w` is put at the end, which gives again a factorisation of `w`.

See more: paolini-salvetti-proof-k-i p.56
Convention: the empty list is left as it is. -/
def rotateFactorization (w : G) : List G → List G
  | [] => []
  | x :: L => L ++ [w⁻¹ * x * w]

end Group

/-- The pair `τ` is a *face* of codimension one of the simplex `σ` of the bar construction of a
monoid `M` acting from the right on a set `X`.  The simplex `(x, [m₁, …, m_d])` has the faces
`(x m₁, [m₂, …, m_d])`, `(x, [m₁, …, mᵢ mᵢ₊₁, …, m_d])` for `0 < i < d` and `(x, [m₁, …, m_(d-1)])`.

See more: paolini-salvetti-proof-k-i p.12
See more: may-geometry-iterated-loop-spaces p.53
Convention: for a set `X` with one point these are the faces of the interval complex, for `X = M` those of its covering. -/
inductive IsBarFace {X M : Type*} [Monoid M] [MulAction Mᵐᵒᵖ X] : X × List M → X × List M → Prop
  | first (x : X) (m : M) (L : List M) : IsBarFace (x, m :: L) (x <• m, L)
  | inner (x : X) (L L' : List M) (m n : M) : IsBarFace (x, L ++ m :: n :: L') (x, L ++ m * n :: L')
  | last (x : X) (L : List M) (m : M) : IsBarFace (x, L ++ [m]) (x, L)

end Published3
