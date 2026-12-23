/-
The degree of a continuous map of the circle to itself, defined on the fundamental group.
-/
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Mathlib.Analysis.Complex.Circle

/-!
# The degree of a map of the circle

The circle is the unit circle `Circle` of the complex plane, with base point `1`.  Its
fundamental group at `1` is infinite cyclic.  A continuous map `f` of the circle to itself
induces a homomorphism of fundamental groups from the base point `1` to the base point `f 1`,
and a path from `f 1` to `1` brings it back to an endomorphism of the fundamental group at `1`.
That endomorphism raises a generator to an integer power, and the exponent is the degree of `f`.

## Main definitions

* `Circle.mapDegree f`: the degree of the continuous map `f : C(Circle, Circle)`.

The exponent exists, is unique, and depends neither on the generator nor on the path; this is
proved with the tests, where the degree is also compared with the one read off a lift of `f`
to the real line.
-/

namespace Circle

/-- The *degree* of a continuous map `f` of the unit circle to itself: the integer `n` such that,
for every generator `ι` of the fundamental group of the circle at the base point `1` and every
path `a` in the circle from `f 1` to `1`, the composite of the induced homomorphism
`f_* : π₁(S¹, 1) → π₁(S¹, f 1)` with the change-of-base-point isomorphism
`π₁(S¹, f 1) → π₁(S¹, 1)` along `a` carries `ι` to `ι ^ n`.

The fundamental group is written multiplicatively, so `ι ^ n` is the multiple `n · ι` of the
sources.  For every `f` there is exactly one such integer, so the selection made here is forced:
it does not depend on the generator or on the path.

See more: standard textbooks -/
noncomputable def mapDegree (f : C(Circle, Circle)) : ℤ :=
  Classical.epsilon fun n : ℤ =>
    ∀ ι : FundamentalGroup Circle 1, (∀ x, x ∈ Subgroup.zpowers ι) → ∀ a : Path (f 1) 1,
      FundamentalGroup.fundamentalGroupMulEquivOfPath a (FundamentalGroup.map f 1 ι) = ι ^ n

end Circle
