/-
The shortest elements of the cosets of a parabolic subgroup of a Coxeter group.
-/
import Mathlib.GroupTheory.Coxeter.Length

/-!
# Minimal coset representatives in a Coxeter group

Let `W` be a Coxeter group and `T` a set of indices of its simple reflections.  Each left coset of
the standard parabolic subgroup `W_T` has one element of least length.  These elements are the ones
that get longer when they are multiplied on the right by a simple reflection of `T`.

## Main definitions

* `Published3.Coxeter.minLeftCosetReps cs T`: the set `W^T`.
-/

namespace Published3.Coxeter

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

/-- The set `W^T` of the **minimal representatives** of the left cosets `w W_T` in a Coxeter group,
for a set `T` of indices: the elements without a right descent in `T`, that is, the elements `w`
with `ℓ (w s_t) > ℓ w` for every `t ∈ T`.

Original citation: Humphreys, Reflection Groups and Coxeter Groups.
See more: standard notion (Lusztig, Hecke algebras with unequal parameters, arXiv:math/0208154, Lemma 9.7) -/
def minLeftCosetReps (T : Set B) : Set W := {w | ∀ t ∈ T, ¬cs.IsRightDescent w t}

end Published3.Coxeter
