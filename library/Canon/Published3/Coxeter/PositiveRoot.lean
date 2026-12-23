/-
The positive root of a reflection of a Coxeter group.
-/
import Canon.Published3.Coxeter.BilinearForm
import Canon.Published3.Coxeter.PositiveRoots

/-!
# The positive root of a reflection

Every reflection of a Coxeter group acts on the space of the canonical representation as the
reflection in a root, and exactly one of the two roots that it has is positive.

## Main definition

* `Published3.Coxeter.positiveRoot M t`: the positive root of the reflection `t`.
-/

namespace Published3.Coxeter

open Classical in
/-- The **positive root** of the reflection `t` of the Coxeter group of `M`: the only positive root
whose reflection is `t`.

See more: standard textbooks
Convention: the value is `0` when `t` is not a reflection. -/
noncomputable def positiveRoot {B : Type*} [Finite B] (M : CoxeterMatrix B) (t : M.Group) : B → ℝ :=
  if h : ∃ f ∈ positiveRoots M, reflection M f = t then h.choose else 0

end Published3.Coxeter
