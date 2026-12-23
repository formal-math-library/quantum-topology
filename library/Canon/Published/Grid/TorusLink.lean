/-
The standard grid diagram of a negative torus link.
-/
import Canon.Grid.Diagram
import Mathlib.Logic.Equiv.Fin.Rotate

/-!
# The grid diagram of a negative torus link

For `p, q ≥ 1` the negative torus link `T(p, -q)`, the mirror image of `T(p, q)`, has a grid diagram
of grid number `p + q` whose `O`s stand on the diagonal and whose `X`s stand `q` rows above the
`O`s, the rows being counted modulo `p + q`. Its link has `gcd(p, q)` components. For `p = q = 1` it
is the unknot, for `p = q = 2` the Hopf link with linking number `-1` and for `p = 3`, `q = 2` the
left-handed trefoil.

## Main definition

* `Published.Grid.negativeTorusLink p q`: this diagram.
-/

namespace Published.Grid

/-- The standard grid diagram of the negative torus link `T(p, -q)`, for `p, q ≥ 1`: the grid number
is `p + q`, the `O` of column `i` lies in row `i` and the `X` of column `i` lies in row `i + q`
modulo `p + q`.

See more: standard textbooks
Convention: the vertical segments of a grid diagram pass over the horizontal ones, so that all crossings of this diagram are negative. -/
def negativeTorusLink (p q : ℕ) [NeZero p] [NeZero q] : Grid.Diagram (p + q) where
  O := 1
  X := finCycle ⟨q, Nat.lt_add_of_pos_left (Nat.pos_of_neZero p)⟩
  O_ne_X i h := by
    have : NeZero (p + q) := NeZero.of_pos i.pos
    rw [Equiv.Perm.one_apply, finCycle_apply, left_eq_add] at h
    exact NeZero.ne q (congrArg Fin.val h)

end Published.Grid
