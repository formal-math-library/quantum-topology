/-
Vassiliev invariants of any order: the link invariants of finite type.
-/
import Canon.Knot.FiniteType

/-!
# Link invariants of finite type

The Vassiliev invariants of order at most `0`, at most `1`, at most `2` and so on form an increasing
sequence of groups `V_0 ⊆ V_1 ⊆ V_2 ⊆ ⋯`.  Their union is the group of all Vassiliev invariants, the
invariants of finite type.

## Main definitions

* `Published2.Vassiliev.IsFiniteType`: the link invariants of finite type.
-/

namespace Published2.Vassiliev

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {n : ℕ}

/-- The function `v` on links with `n` components in `M`, with values in an abelian group, is a
Vassiliev invariant, also called an invariant of finite type: for some natural number `d` it is a
Vassiliev invariant of order at most `d` (`Knot.Link.IsVassilievOfOrderLE`).  In particular it takes
the same value on isotopic links.

See more: cdm-vassiliev-book p.73
Convention: links with any number `n` of components in any smooth manifold `M`, the source's case being knots, `n = 1`, in `ℝ³`; values in any abelian group. -/
def IsFiniteType {A : Type*} [AddCommGroup A] (v : Knot.Link I M n → A) : Prop :=
  ∃ d : ℕ, Knot.Link.IsVassilievOfOrderLE d v

end Published2.Vassiliev
