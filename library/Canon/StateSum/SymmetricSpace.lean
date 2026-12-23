/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.StateSum.Model
import Mathlib.Algebra.Star.Basic

/-!
# The symmetric notation for the state space of a triangle

A state sum model gives the state space `H(x, y, z)` of the standard triangle `(012)` whose
edges `∂₀ = (12)`, `∂₁ = (02)`, `∂₂ = (01)` carry the labels `x`, `y`, `z`.  When the labels have
duals `x ↦ x̂`, Barrett and Westbury write `V(a, b, c)` for the space `H(a, b̂, c)`.  In this
notation the three labels are those that one reads on the edges when going round the triangle
in the direction `1 → 2 → 0 → 1`, so that a rotation of the triangle permutes `a`, `b`, `c`
cyclically, and a reflection permutes them and replaces each by its dual.

## Main definition

* `StateSum.Model.symmetricSpace M a b c`: the space `V(a, b, c) = H(a, b̂, c)`.
-/

universe u v w

namespace StateSum

variable {k : Type u} [Field k] {I : Type v}

/-- The state space `V(a, b, c)` of a labelled triangle in the symmetric notation: for a state
sum model `M` whose set of labels `I` has an involution `x ↦ x̂ = star x`, the passage to the dual
label, it is the state space `H(a, b̂, c)` of the standard triangle `(012)` whose edges `∂₀`, `∂₁`,
`∂₂` carry the labels `a`, `b̂`, `c`.

See more: barrett-westbury-pl-invariants p.11
Convention: the passage to the dual label is written `star`, as an involutive star on the labels. -/
abbrev Model.symmetricSpace [InvolutiveStar I] (M : Model.{u, v, w} k I) (a b c : I) : Type w :=
  M.H a (star b) c

end StateSum
