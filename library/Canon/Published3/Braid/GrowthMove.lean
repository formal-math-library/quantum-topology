/-
Stabilisation of closed braids.
-/
import Canon.Braid.Stabilisation

/-!
# Stabilisation of closed braids

A closed braid is a braid up to conjugation.  Of the Markov moves on closed braids, the
stabilisation adds a strand and one crossing, which may be positive or negative, and the
destabilisation takes them away.  The stabilisations are the steps in which the closed braids of one
link grow.

## Main definition

* `Published3.Braid.GrowthMove x y`: the closed braid of `y` is a stabilisation of that of `x`.
-/

namespace Published3.Braid

open _root_.Braid

/-- `GrowthMove x y` says that the closed braid of `y` is a *stabilisation* of the closed braid of
`x`: it has one strand and one crossing more, and the crossing may be positive or negative.  In
terms of the braids: some conjugate of `x` has a stabilisation that is conjugate to `y`.

See more: birman-brendle-braids-survey p.18
See more: ng-knot-braid-invariants p.13
Convention: two braids have the same closed braid when they are conjugate. -/
def GrowthMove (x y : Σ n, BraidGroup n) : Prop :=
  ∃ (α : BraidGroup x.1) (z : Σ n, BraidGroup n) (β : BraidGroup z.1),
    IsStabilisation ⟨x.1, α⁻¹ * x.2 * α⟩ z ∧ y = ⟨z.1, β⁻¹ * z.2 * β⟩

end Published3.Braid
