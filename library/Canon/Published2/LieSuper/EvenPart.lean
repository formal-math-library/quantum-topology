import Canon.LieSuper.Basic
import Mathlib.Algebra.Lie.Basic

/-!
# The even part of a Lie superalgebra

The even elements of a Lie superalgebra form a Lie algebra under its bracket.  Lie superalgebras are
often described by naming this Lie algebra, together with the odd part as a module over it.
-/

namespace Published2.LieSuper

variable {R : Type*} {L : Type*} [CommRing R] [AddCommGroup L] [Module R L]

/-- The **even part** `g₀` of the Lie superalgebra `g` is isomorphic to the Lie algebra `K`: some
linear equivalence `e` from `g₀` to `K` sends the bracket of `g` to that of `K`, so that
`e [x, y] = ⁅e x, e y⁆` for all even `x` and `y`.

See more: standard textbooks -/
def HasEvenPart (g : LieSuperalgebraB R L) (K : Type*) [LieRing K] [LieAlgebra R K] : Prop :=
  ∃ e : g.part 0 ≃ₗ[R] K, ∀ x y z : g.part 0, (z : L) = g.bracket x y → e z = ⁅e x, e y⁆

end Published2.LieSuper
