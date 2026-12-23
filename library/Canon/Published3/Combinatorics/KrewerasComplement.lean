import Mathlib.Data.Setoid.Basic
import Mathlib.Order.Fin.Basic

/-!
# The Kreweras complement

Points `0, …, n - 1` lie in this order on a circle. A partition of the points has a dual: a
partition of the `n` gaps between neighbouring points.

## Main definition

* `Published3.krewerasComplement r`: the Kreweras complement of the partition `r`.
-/

namespace Published3

/-- The **Kreweras complement** of a partition `r` of the points `0, …, n - 1` on a circle: a
partition of the gaps between the points, where the gap `i` comes right after the point `i`. Two
gaps are in one block when no two points of one block of `r` lie on different sides of the chord
between the gaps. This is the largest partition of the gaps that does not cross `r`.

See more: standard notion (Kreweras, Sur les partitions non croisées d'un cycle)
Convention: the formula is used for all partitions, also for crossing ones. -/
def krewerasComplement {n : ℕ} (r : Setoid (Fin n)) : Setoid (Fin n) where
  r g h := ∀ x y, r x y → ((x ≤ g ↔ x ≤ h) ↔ (y ≤ g ↔ y ≤ h))
  iseqv := ⟨fun _ _ _ _ => by simp, fun H x y h => by have := H x y h; tauto,
    fun H H' x y h => by have := H x y h; have := H' x y h; tauto⟩

end Published3
