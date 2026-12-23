/-
Products of Lie superalgebras.
-/
import Canon.LieSuper.DirectSum

/-!
# Products of Lie superalgebras

The product of a family of Lie superalgebras has degrees and brackets taken componentwise. For a
finite family it is the direct sum of its members.

## Main definitions

* `Published2.LieSuper.product s`: the product of the family `s` of Lie superalgebras.
-/

namespace Published2.LieSuper

variable {R : Type*} [CommRing R] {ι : Type*} {V : ι → Type*} [∀ k, AddCommGroup (V k)]
  [∀ k, Module R (V k)]

/-- The **product** of a family of Lie superalgebras `s k` on modules `V k`, for a finite family
also called their **direct sum**. Its elements are the families `x` with `x k ∈ V k`; such a family
is homogeneous of degree `i` when every `x k` is, and `[x, y] k = [x k, y k]`.

See more: standard textbooks -/
def product (s : ∀ k, LieSuperalgebraB R (V k)) : LieSuperalgebraB R (∀ k, V k) :=
  LieSuperalgebraB.pi s

end Published2.LieSuper
