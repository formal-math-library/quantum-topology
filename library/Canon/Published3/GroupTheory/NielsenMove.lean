/-
Elementary Nielsen transformations of tuples of group elements.
-/
import Mathlib.Algebra.Group.Basic
import Mathlib.Logic.Equiv.Basic

/-!
# Elementary Nielsen transformations

In a tuple of elements of a group one may multiply an entry on the right by another entry.  Applied
to the generators of a free group, such a move gives an automorphism of the group.

## Main definition

* `Published3.nielsenMove h`: the move that replaces `u i` by `u i * u j`, for `h : i ≠ j`.
-/

namespace Published3

variable {ι G : Type*} [DecidableEq ι] [Group G]

/-- The *elementary Nielsen transformation* that multiplies the `i`-th entry of a tuple `u` of
elements of a group on the right by the `j`-th entry, for two different indices: the entry `u i` is
replaced by `u i * u j`, and the other entries stay.  It is a bijection of the tuples, and its
inverse replaces `u i` by `u i * (u j)⁻¹`.

See more: standard notion (Nielsen transformations: Moldenhauer, Rosenberger, Cryptosystems using automorphisms
of finitely generated free groups, arXiv:1603.02328, Definition 1 (T2); Abért, Glasner, Generic
groups acting on regular trees, arXiv:math/0702736; Friedl, Algebraic topology I-VI)
Convention: multiplication on the right. -/
def nielsenMove {i j : ι} (h : i ≠ j) : Equiv.Perm (ι → G) where
  toFun u := Function.update u i (u i * u j)
  invFun u := Function.update u i (u i * (u j)⁻¹)
  left_inv u := by simp [Function.update_of_ne h.symm]
  right_inv u := by simp [Function.update_of_ne h.symm]

end Published3
