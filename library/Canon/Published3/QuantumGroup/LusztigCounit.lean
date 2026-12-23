/-
The counit of Lusztig's algebra `f`.
-/
import Canon.Lemmas.QuantumGroup.LusztigTwisted

/-!
# The counit of Lusztig's algebra `f`

## Main definition

* `Published3.lusztigCounit`: the counit of `f`, which sends every generator `θ_i` to zero.
-/

noncomputable section

namespace Published3

open _root_.QuantumGroup

/-- The counit, or augmentation, of Lusztig's algebra `f` of a Cartan datum: the homomorphism of
algebras from `f` to its ground field `ℚ(q)` that sends every generator `θ_i` to zero.

See more: standard textbooks -/
def lusztigCounit {I : Type*} (C : CartanDatum I) : LusztigAlgebraB C →ₐ[RatFunc ℚ] RatFunc ℚ :=
  LusztigAlgebraB.counit C

end Published3

end
