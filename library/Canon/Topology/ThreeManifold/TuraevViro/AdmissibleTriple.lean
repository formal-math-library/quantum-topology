import Mathlib.Algebra.Group.Nat.Even

/-!
# Admissible triples of integer colours at a level

At a level `r ≥ 3` the integer colours are `0, 1, …, r - 2`.  Three colours that meet at a face of
a triangulation, or at a trivalent vertex, are required to form an admissible triple.

## Main definitions

* `TuraevViro.IsAdmissibleTriple r i j k`: the ordered triple `(i, j, k)` is admissible at the
  level `r`.
-/

namespace TuraevViro

/-- The ordered triple `(i, j, k)` of natural numbers is admissible at the level `r`: each of the
three lies in `{0, …, r - 2}`; each is at most the sum of the other two; and the sum `i + j + k` is
even and at most `2 (r - 2)`.

See more: detcherry-kalfagianni-yang-tv-volume p.8
See more: detcherry-kalfagianni-gromov-norm p.7
Convention: bounds are written without subtraction, `i + 2 ≤ r` for `i ≤ r - 2` and `i + j + k + 4 ≤ 2 * r` for `i + j + k ≤ 2 (r - 2)`; the source has `r ≥ 3`, and here only `(0, 0, 0)` is admissible at `r = 2` and no triple is for `r ≤ 1`. -/
def IsAdmissibleTriple (r i j k : ℕ) : Prop :=
  (i + 2 ≤ r ∧ j + 2 ≤ r ∧ k + 2 ≤ r) ∧ (k ≤ i + j ∧ i ≤ j + k ∧ j ≤ k + i) ∧
    Even (i + j + k) ∧ i + j + k + 4 ≤ 2 * r

instance (r i j k : ℕ) : Decidable (IsAdmissibleTriple r i j k) := by
  unfold IsAdmissibleTriple
  infer_instance

end TuraevViro
