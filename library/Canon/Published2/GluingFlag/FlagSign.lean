/-
The orientation of the barycentric subdivision of an oriented gluing of tetrahedra.
-/
import Canon.Published2.GluingFlag.Basic
import Mathlib.GroupTheory.Perm.Sign

/-!
# Signs of flags

* `Published2.GluingFlag.flagSign`: the signs of the small tetrahedra of the barycentric subdivision
  of an oriented gluing of tetrahedra. -/

namespace Published2.GluingFlag

/-- The signs of the tetrahedra of the barycentric subdivision of a gluing whose tetrahedra have the
signs `s`.  A flag is a tetrahedron with an ordering of its vertices, and the barycentres of its
simplices, in the order of their dimensions, are positive in the oriented tetrahedron exactly when
this ordering is: so the sign of the flag is the sign of the tetrahedron times that of the ordering.

See more: standard textbooks -/
def flagSign {τ : Type*} (s : τ → ℤˣ) (F : Flag τ) : ℤˣ :=
  Equiv.Perm.sign F.2 * s F.1

end Published2.GluingFlag
