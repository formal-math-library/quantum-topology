import Canon.TopManifold.Boundary
import Mathlib.Topology.Homotopy.Equiv

/-!
# Attaching an external open collar

A manifold `M` with boundary lies in a manifold `M' = M ∪ ∂M × [0, 1)` without boundary, in which
every boundary point `x` of `M` is the first point `(x, 0)` of a half-open interval. The space
`M'` is built here inside `M × ℝ`.

## Main definitions

* `Published2.OpenCollar.withOpenCollar n M`: the manifold `M` of dimension `n` with an external
  open collar.
* `Published2.OpenCollar.homotopyEquiv n M`: the homotopy equivalence of this space with `M`, which
  collapses the collar.
-/

open Set

namespace Published2.OpenCollar

variable (n : ℕ) [NeZero n] (M : Type*) [TopologicalSpace M]

/-- The manifold `M` of dimension `n` with an **external open collar** `∂M × [0, 1)`: the union
`M' = M ∪ ∂M × [0, 1)` in which every boundary point `x` of `M` is identified with `(x, 0)`. It is
the subspace `M × {0} ∪ ∂M × [0, 1)` of `M × ℝ`.

See more: fnop-foundations-four-manifolds p.116
Convention: the glued space is realised in `M × ℝ`, where it has the topology of the union as soon as `∂M` is closed in `M`, as in every manifold. -/
def withOpenCollar : Set (M × ℝ) :=
  {p | p.2 = 0} ∪ TopManifold.boundary n M ×ˢ Ico 0 1

/-- The **homotopy equivalence** of a manifold `M` with an external open collar with `M` itself.
It is the projection `(x, t) ↦ x`, which collapses the collar on the boundary of `M`; its homotopy
inverse is the inclusion `x ↦ (x, 0)` of `M`, and the homotopy `(x, t) ↦ (x, s t)` shrinks the
collar.

See more: standard textbooks -/
def homotopyEquiv : ContinuousMap.HomotopyEquiv (withOpenCollar n M) M where
  toFun := ⟨fun p => p.1.1, continuous_fst.comp continuous_subtype_val⟩
  invFun := ⟨fun x => ⟨(x, 0), Or.inl rfl⟩, (Continuous.prodMk_left 0).subtype_mk _⟩
  left_inv := ⟨{
    toFun p := ⟨(p.2.1.1, p.1 * p.2.1.2), p.2.2.elim
      (fun h => Or.inl (mul_eq_zero_of_right _ h))
      fun h => Or.inr ⟨h.1, mul_nonneg p.1.2.1 h.2.1,
        (mul_le_of_le_one_left h.2.1 p.1.2.2).trans_lt h.2.2⟩⟩
    continuous_toFun := by fun_prop
    map_zero_left p := by simp
    map_one_left p := by simp }⟩
  right_inv := ContinuousMap.Homotopic.refl _

end Published2.OpenCollar
