import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Data.Fin.Basic
import Mathlib.Data.List.FinRange
import Mathlib.GroupTheory.FreeGroup.Basic

/-!
# Disordered arcs

A surface of genus `g` with one boundary circle is a disc with `2 g` bands, each two of which cross.
The arcs that run through the bands have the same order at their two ends, and every two of the
loops that close them up along the boundary meet in one point.

## Main definition

* `Published3.disorderedArc g i`: the loops in the fundamental group of the surface.
-/

open FreeGroup (of)

namespace Published3

/-- The loop `c_i`, for `i < 2 g`, that closes up the `i`-th of the standard **disordered arcs** on
a surface of genus `g` with one boundary circle, in the free group on `a_0, b_0, …, b_{g-1}`:
`c_{2 j} = a_j b_j t_{j+1}` and `c_{2 j + 1} = a_j t_{j+1}`, where `t_j` is the product of the words
`a_k b_k a_k⁻¹` with `k ≥ j`. These loops generate the group freely, and the boundary is
`c_0 c_1⁻¹ c_2 ⋯ c_{2 g - 1}⁻¹ · c_0⁻¹ c_1 c_2⁻¹ ⋯ c_{2 g - 1}`.

See more: standard notion (Harr, Vistrup and Wahl, Disordered arcs and Harer stability)
Convention: `(j, 0)` stands for `a_j` and `(j, 1)` for `b_j`; the boundary is the product of the commutators `[a_j, b_j]`. -/
def disorderedArc (g : ℕ) (i : Fin (g * 2)) : FreeGroup (Fin g × Fin 2) :=
  of (i.divNat, 0) * (if i.modNat = 0 then of (i.divNat, 1) else 1) *
    (((List.finRange g).drop (i.divNat + 1)).map
      fun k => of (k, 0) * of (k, 1) * (of (k, 0))⁻¹).prod

end Published3
