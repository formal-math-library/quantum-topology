import Mathlib.Topology.Instances.AddCircle.Defs
import Mathlib.Topology.Instances.AddCircle.Real
import Mathlib.Topology.Constructions
import Mathlib.Topology.ContinuousMap.Defs
import Mathlib.Topology.Homeomorph.Defs

/-!
# The infinite cyclic cover induced by a map to the circle

A continuous map `φ` from a space `X` to the circle `ℝ / ℤ` pulls the covering of the circle by
the line back to a covering of `X`. Its total space is the fibre product of `φ` and the quotient
map of the line, which is given here as a subspace of `X × ℝ`.

## Main definitions

* `ContinuousMap.infiniteCyclicCover φ`: the set of the pairs `(p, r)` in `X × ℝ` with
  `φ p = r mod 1`.
* `ContinuousMap.infiniteCyclicCover.proj φ`: the covering projection `(p, r) ↦ p` of the cover
  onto `X`, as a continuous map.
* `ContinuousMap.infiniteCyclicCover.downShift φ`: the covering transformation
  `(p, r) ↦ (p, r - 1)`, as a homeomorphism of the cover. Its inverse is the up shift
  `(p, r) ↦ (p, r + 1)`.
-/

namespace ContinuousMap

variable {X : Type*} [TopologicalSpace X]

/-- The infinite cyclic cover of a space `X` induced by a continuous map `φ` from `X` to the
circle `ℝ / ℤ`, which is `AddCircle (1 : ℝ)`: the fibre product of `φ` with the quotient map of
the line onto the circle. It is the subspace of `X × ℝ` of the pairs `(p, r)` with
`φ p = r mod 1`; as a type it carries the subspace topology.

Nothing is asked of `X` or of `φ` beyond continuity, so the cover need not be connected. -/
def infiniteCyclicCover (φ : C(X, AddCircle (1 : ℝ))) : Set (X × ℝ) :=
  {z | φ z.1 = (z.2 : AddCircle (1 : ℝ))}

namespace infiniteCyclicCover

/-- The projection of the infinite cyclic cover onto `X`, the continuous map `(p, r) ↦ p`. -/
def proj (φ : C(X, AddCircle (1 : ℝ))) : C(φ.infiniteCyclicCover, X) :=
  ⟨fun z => z.1.1, by fun_prop⟩

/-- The down shift of the infinite cyclic cover: the homeomorphism `(p, r) ↦ (p, r - 1)` of the
cover onto itself. It commutes with the projection to `X`. Its inverse is the up shift
`(p, r) ↦ (p, r + 1)`. -/
def downShift (φ : C(X, AddCircle (1 : ℝ))) :
    φ.infiniteCyclicCover ≃ₜ φ.infiniteCyclicCover where
  toFun z := ⟨(z.1.1, z.1.2 - 1), by
    have h : φ z.1.1 = (z.1.2 : AddCircle (1 : ℝ)) := z.2
    show φ z.1.1 = ((z.1.2 - 1 : ℝ) : AddCircle (1 : ℝ))
    rw [AddCircle.coe_sub, AddCircle.coe_period, sub_zero, h]⟩
  invFun z := ⟨(z.1.1, z.1.2 + 1), by
    have h : φ z.1.1 = (z.1.2 : AddCircle (1 : ℝ)) := z.2
    show φ z.1.1 = ((z.1.2 + 1 : ℝ) : AddCircle (1 : ℝ))
    rw [AddCircle.coe_add_period, h]⟩
  left_inv z := Subtype.ext (Prod.ext rfl (sub_add_cancel z.1.2 1))
  right_inv z := Subtype.ext (Prod.ext rfl (add_sub_cancel_right z.1.2 1))
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

end infiniteCyclicCover

end ContinuousMap
