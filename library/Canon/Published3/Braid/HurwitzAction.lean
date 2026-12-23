import Canon.Lemmas.Braid.Basic
import Mathlib.Algebra.Quandle

/-!
# The Hurwitz action of the braid group

The braid group on `n` strands acts on the `n`-tuples of elements of a group: a generator lets two
neighbouring entries change places, and conjugates the one that moves to the left by the other.
Only conjugation enters, so the braid group acts on the tuples of elements of any rack.

## Main definitions

* `Published3.hurwitzMove R i`: the Hurwitz move at the places `i` and `i + 1`.
* `Published3.hurwitzAction n R`: the Hurwitz action of the braid group on `n` strands.
-/

namespace Published3

open scoped Quandles

/-- The Hurwitz move at the places `i` and `i + 1` of the `n`-tuples of elements of a rack `R`, for
`i = 0, …, n - 2`: the permutation of `R ^ n` that replaces the entries `x`, `y` at these two places
by `x ◃ y`, `x` and keeps the others. Its inverse replaces `x`, `y` by `y`, `y ◃⁻¹ x`. For a group
with `x ◃ y = x * y * x⁻¹` the move is `(…, x, y, …) ↦ (…, x * y * x⁻¹, x, …)`.

See more: standard textbooks
Convention: the entry that moves to the left is acted on by the other; the places count from `0`. -/
def hurwitzMove {n : ℕ} (R : Type*) [Rack R] (i : Fin (n - 1)) : Equiv.Perm (Fin n → R) where
  toFun x k :=
    if k.val = i.val then x ⟨i.val, by omega⟩ ◃ x ⟨i.val + 1, by omega⟩
    else if k.val = i.val + 1 then x ⟨i.val, by omega⟩
    else x k
  invFun x k :=
    if k.val = i.val then x ⟨i.val + 1, by omega⟩
    else if k.val = i.val + 1 then x ⟨i.val + 1, by omega⟩ ◃⁻¹ x ⟨i.val, by omega⟩
    else x k
  left_inv x := by
    funext ⟨k, hk⟩
    by_cases h : k = i.val
    · subst h; simp
    by_cases h' : k = i.val + 1
    · subst h'; simp
    simp [h, h']
  right_inv x := by
    funext ⟨k, hk⟩
    by_cases h : k = i.val
    · subst h; simp
    by_cases h' : k = i.val + 1
    · subst h'; simp
    simp [h, h']

/-- Hurwitz moves at disjoint pairs of places commute. -/
theorem hurwitzMove_comm {n : ℕ} (R : Type*) [Rack R] (i j : Fin (n - 1)) (h : i.val + 2 ≤ j.val) :
    hurwitzMove R i * hurwitzMove R j = hurwitzMove R j * hurwitzMove R i := by
  ext x ⟨k, hk⟩
  simp only [Equiv.Perm.mul_apply, hurwitzMove, Equiv.coe_fn_mk]
  split_ifs <;> first | omega | rfl

/-- Hurwitz moves at overlapping pairs of places satisfy the braid relation. -/
theorem hurwitzMove_braid {n : ℕ} (R : Type*) [Rack R] (i j : Fin (n - 1))
    (h : i.val + 1 = j.val) :
    hurwitzMove R i * hurwitzMove R j * hurwitzMove R i =
      hurwitzMove R j * hurwitzMove R i * hurwitzMove R j := by
  ext x ⟨k, hk⟩
  simp only [Equiv.Perm.mul_apply, hurwitzMove, Equiv.coe_fn_mk, ← h]
  split_ifs <;> first | omega | rfl | exact Shelf.self_distrib.symm

/-- The Hurwitz action of the braid group on `n` strands on the `n`-tuples of elements of a rack
`R`: the homomorphism to the permutations of `R ^ n` that sends the generator `σ i` to the Hurwitz
move at the places `i` and `i + 1`. For a group `G`, whose elements act on each other by
conjugation, it is the action on `G ^ n` with `σ i (…, x, y, …) = (…, x * y * x⁻¹, x, …)`.

See more: standard textbooks
Convention: of a product of braids the right factor acts first; other authors take the inverse move `(…, x, y, …) ↦ (…, y, y⁻¹ * x * y, …)` for `σ i`. -/
def hurwitzAction (n : ℕ) (R : Type*) [Rack R] : Braid.BraidGroup n →* Equiv.Perm (Fin n → R) :=
  Braid.BraidGroup.lift (hurwitzMove R) (hurwitzMove_comm R) (hurwitzMove_braid R)

end Published3
