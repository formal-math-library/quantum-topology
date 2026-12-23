/-
The square of the product up the chain moves the last curve to the first.
-/
import Canon.Surface.Wajnryb.Proofs.Algebra.Basic
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Algebra.Group.Commute.Hom
import Mathlib.Algebra.Group.End
import Mathlib.Tactic.Group

/-!
# The square of the product up the chain

In a group with the braid relations of Wajnryb's curves the square of the product `x 1 * ⋯ * x m`
carries `x m` to `x 1`.

## Main results

* `Surface.Wajnryb.Relations.prod_range_sq_mul`
-/

namespace Surface.Wajnryb

variable {G : Type*} [Group G]

namespace Relations

variable {g : ℕ} {x : ℕ → G} (R : Relations g x)
include R

/-- The square of the product moves the last curve to the first. -/
theorem prod_range_sq_mul :
    ∀ {m : ℕ}, 1 ≤ m → m ≤ 2 * g →
      ((List.range' 1 m).map x).prod * ((List.range' 1 m).map x).prod * x m =
        x 1 * (((List.range' 1 m).map x).prod * ((List.range' 1 m).map x).prod)
  | 0, h, _ => absurd h (by omega)
  | 1, _, _ => by simp [List.range', mul_assoc]
  | m + 2, _, hn => by
    have ih := prod_range_sq_mul (m := m + 1) (by omega) (by omega)
    have hb := R.braid (m + 1) (by omega) hn
    have hc : Commute ((List.range' 1 m).map x).prod (x (m + 2)) :=
      (commute_prod_range fun j hj hj' =>
        R.commute (by omega) hn hj (by omega) (by omega) (by omega)).symm
    set P := ((List.range' 1 m).map x).prod with hP
    set V := ((List.range' 1 (m + 1)).map x).prod with hV
    have hV' : V = P * x (m + 1) := prod_range_succ m
    have hW : ((List.range' 1 (m + 2)).map x).prod = V * x (m + 2) := prod_range_succ (m + 1)
    have hsq : V * x (m + 2) * (V * x (m + 2)) = V * V * x (m + 2) * x (m + 1) :=
      calc V * x (m + 2) * (V * x (m + 2))
          = V * (x (m + 2) * P) * x (m + 1) * x (m + 2) := by rw [hV']; group
        _ = V * (P * x (m + 2)) * x (m + 1) * x (m + 2) := by rw [hc.eq]
        _ = V * P * (x (m + 1 + 1) * x (m + 1) * x (m + 1 + 1)) := by group
        _ = V * P * (x (m + 1) * x (m + 1 + 1) * x (m + 1)) := by rw [hb]
        _ = V * V * x (m + 2) * x (m + 1) := by rw [hV']; group
    rw [hW, hsq]
    calc V * V * x (m + 2) * x (m + 1) * x (m + 2)
        = V * V * (x (m + 1 + 1) * x (m + 1) * x (m + 1 + 1)) := by group
      _ = V * V * (x (m + 1) * x (m + 1 + 1) * x (m + 1)) := by rw [hb]
      _ = V * V * x (m + 1) * x (m + 2) * x (m + 1) := by group
      _ = x 1 * (V * V * x (m + 2) * x (m + 1)) := by rw [ih]; group

end Relations

end Surface.Wajnryb
