import Canon.Grid.Diagram
import Mathlib.Data.Fin.Rev
import Mathlib.Logic.Equiv.Fin.Rotate

/-!
# The standard grid diagram of a torus link

For positive integers `p` and `q` the torus link `T(p, q)` has a grid diagram of grid number
`p + q`, with its `O`s on a diagonal and its `X`s on two parallels to this diagonal.

## Main definition

* `Published3.Grid.torusGrid p q`: this grid diagram.
-/

namespace Published3.Grid

/-- The `k`-th power of the cyclic permutation of the `n` columns moves a column `k` places. -/
theorem val_finRotate_pow (n k : ℕ) (i : Fin n) :
    ((finRotate n ^ k) i : ℕ) = (i + k) % n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero i.pos.ne'
  induction k with
  | zero => rw [pow_zero, Equiv.Perm.one_apply, add_zero, Nat.mod_eq_of_lt i.isLt]
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, finRotate_apply, Fin.val_add, ih, Fin.val_one',
      ← Nat.add_mod, add_assoc]

/-- The **standard grid diagram of the torus link `T(p, q)`**, for positive integers `p` and `q`, of
grid number `p + q`.  The `O`s lie on the diagonal from the upper left to the lower right corner,
and the `X` of every column lies `q` rows below its `O`, counted cyclically: `q` rows below it in
the first `p` columns, and `p` rows above it in the other `q` columns.  All crossings of its picture
are positive, so that it presents the right-handed torus link.

See more: standard notion (Sarkar, Grid diagrams and the Ozsváth-Szabó tau-invariant, arXiv:1011.5265, Section
5, before Theorem 5.3; Baldwin, Lidman, Wong, Lagrangian cobordisms and Legendrian invariants in
knot Floer homology, arXiv:1907.09654, 2.2)
Convention: columns are numbered from the left and rows from the bottom, and vertical segments pass over horizontal ones; the reflection in a horizontal line has the `O`s on the other diagonal and presents the mirror image. -/
def torusGrid (p q : ℕ) [NeZero p] [NeZero q] : Grid.Diagram (p + q) where
  O := Fin.revPerm
  X := (finRotate (p + q) ^ q).trans Fin.revPerm
  O_ne_X i h := by
    have h1 := congrArg Fin.val (Fin.rev_injective h)
    rw [val_finRotate_pow] at h1
    have hp := NeZero.pos p
    have hq := NeZero.pos q
    rcases lt_or_ge (i + q) (p + q) with h2 | h2
    · rw [Nat.mod_eq_of_lt h2] at h1
      omega
    · rw [Nat.mod_eq_sub_mod h2, Nat.mod_eq_of_lt (by omega)] at h1
      omega

end Published3.Grid
