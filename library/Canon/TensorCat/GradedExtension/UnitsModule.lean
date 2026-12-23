/-
The coefficient module of the obstructions for graded extensions.
-/
import Mathlib.RepresentationTheory.Rep.Basic

/-!
# The coefficients of the twists

* `TensorCat.unitsModule k G`: the units of a field with the trivial action of a group.
-/

noncomputable section

namespace TensorCat

universe w

/-- The coefficients `k^×`, on which the group acts trivially, as a representation over the
integers.

See more: egno-tensor-categories p.282 -/
abbrev unitsModule (k : Type w) [Field k] (G : Type w) [Group G] : Rep.{w} (ULift.{w} ℤ) G :=
  Rep.trivial (ULift.{w} ℤ) G (Additive kˣ)

end TensorCat

end
