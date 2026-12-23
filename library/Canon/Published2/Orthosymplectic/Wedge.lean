/-
The endomorphism of a super vector space with a bilinear form that belongs to a wedge of two
vectors.
-/
import Mathlib.Algebra.Field.Defs
import Mathlib.Data.ZMod.Defs
import Mathlib.LinearAlgebra.BilinearForm.Basic

/-!
# Wedges of vectors as endomorphisms

The orthosymplectic Lie superalgebra of a supersymmetric bilinear form `B` on a super vector space
`V` is a copy of the super exterior square of `V`: a wedge `u ∧ v` of homogeneous vectors acts on
`V` by `w ↦ B(v, w) u - (-1)^(|u| |v|) B(u, w) v`.

## Main definitions

* `Published2.Orthosymplectic.wedge B i j u v`: the endomorphism `u ∧ v`, for vectors of the degrees
  `i` and `j`.
-/

namespace Published2.Orthosymplectic

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V]

/-- The *wedge* `u ∧ v` of homogeneous vectors `u` of degree `i` and `v` of degree `j`, as an
endomorphism of a super vector space with a bilinear form `B`: it sends the vector `w` to
`B(v, w) u - (-1)^(i j) B(u, w) v`.

See more: standard textbooks
Convention: the second vector is paired with the argument first, with the sign `+`; the opposite endomorphism is also in use. -/
def wedge (B : LinearMap.BilinForm k V) (i j : ZMod 2) (u v : V) : Module.End k V :=
  (B v).smulRight u - (-1 : k) ^ (i.val * j.val) • (B u).smulRight v

end Published2.Orthosymplectic
