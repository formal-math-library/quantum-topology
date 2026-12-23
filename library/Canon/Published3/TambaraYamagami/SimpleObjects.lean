import Canon.Lemmas.Links3.TambaraYamagami.SimpleObject

/-!
# The simple objects of the Tambara–Yamagami categories

The Tambara–Yamagami category `TY(A, χ, τ)` has the elements `a` of the finite abelian group `A` and
one more object `m` as its simple objects.

## Main definitions

* `Published3.TambaraYamagami.invertibleObj d a`: the object `a`.
* `Published3.TambaraYamagami.nonInvertibleObj d`: the object `m`.
-/

universe u v

namespace Published3.TambaraYamagami

open _root_.TambaraYamagami (Datum TY)

variable {k : Type v} [Field k] {A : Type u} [CommGroup A] [Fintype A] [DecidableEq A]

/-- The invertible simple object `a` of the Tambara–Yamagami category `TY(A, χ, τ)`, for an element
`a` of the group `A`: these objects multiply as in `A`, and the object `1` is the unit object.

See more: naidu-rowell-finiteness-property p.16 -/
def invertibleObj (d : Datum k A) (a : A) : (TY d).1 :=
  simpleObj d (some a)

/-- The simple object `m` of the Tambara–Yamagami category `TY(A, χ, τ)`, the only one besides the
objects `a ∈ A`: the product of `m` with an object `a` is `m`, and the product of `m` with itself is
the direct sum of all objects `a`.

See more: naidu-rowell-finiteness-property p.16
Convention: for the trivial group `A` the object `m` is invertible too. -/
def nonInvertibleObj (d : Datum k A) : (TY d).1 :=
  simpleObj d none

end Published3.TambaraYamagami
