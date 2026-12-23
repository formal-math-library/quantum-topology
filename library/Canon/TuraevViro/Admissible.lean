/-
Admissible triples of colours at a level.
-/
import Mathlib.Algebra.Group.Nat.Even

/-!
# Admissible triples of colours

At a level `r ≥ 3` the colours of the Turaev–Viro state sums are the integers `0, …, r - 2`.  The
three colours around a triangle (equivalently, at a trivalent vertex of a spin network) have to
form an admissible triple; for other triples the trihedral coefficient and the face symbol are not
defined.

## Main definitions

* `TuraevViro.Admissible r i j k`: the triple `(i, j, k)` is admissible at the level `r`.
-/

namespace TuraevViro

/-- The triple of colours `(i, j, k)` is admissible at the level `r`: the colours lie in
`{0, …, r - 2}`, they satisfy the three triangle inequalities, and `i + j + k` is even and at most
`2 (r - 2)`.

See more: detcherry-kalfagianni-yang-tv-volume p.8
Convention: the bounds are written without subtraction, `i + 2 ≤ r` for `i ≤ r - 2` and `i + j + k + 4 ≤ 2 r` for `i + j + k ≤ 2 (r - 2)`; for `r ≤ 1` no triple is admissible. -/
def Admissible (r i j k : ℕ) : Prop :=
  i + 2 ≤ r ∧ j + 2 ≤ r ∧ k + 2 ≤ r ∧ k ≤ i + j ∧ i ≤ j + k ∧ j ≤ k + i ∧
    Even (i + j + k) ∧ i + j + k + 4 ≤ 2 * r

instance (r i j k : ℕ) : Decidable (Admissible r i j k) := by
  unfold Admissible
  infer_instance

end TuraevViro
