/-
Nielsen reduced sets and pairs of elements of a free group.
-/
import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.GroupTheory.FreeGroup.Reduce

/-!
# Nielsen reduced sets and pairs

Nielsen's method replaces the generators of a subgroup of a free group by products of them until little
is cancelled in the products of the generators and their inverses.  Then they are a basis of the
subgroup.

## Main definitions

* `Published3.IsNielsenReduced U`: the set `U` satisfies Nielsen's conditions.
* `Published3.IsNielsenReducedPair u v`: the set of the two elements `u` and `v` does.
-/

namespace Published3

open scoped Pointwise

variable {α : Type*} [DecidableEq α]

/-- A set `U` of elements of a free group is **Nielsen reduced** if all `x`, `y`, `z` in `U ∪ U⁻¹`
satisfy the following conditions, in which `|w|` is the length of the reduced word of `w`:

* (N0) `x ≠ 1`;
* (N1) if `x y ≠ 1`, then `|x y| ≥ |x|` and `|x y| ≥ |y|`;
* (N2) if `x y ≠ 1` and `y z ≠ 1`, then `|x y z| > |x| - |y| + |z|`.

Original citation: Lyndon, Schupp, Combinatorial Group Theory.
See more: standard notion (Moldenhauer–Rosenberger, Cryptosystems Using Automorphisms of Finitely Generated
Free Groups, arXiv:1603.02328, Definition 2)
Convention: the set may contain an element together with its inverse. -/
structure IsNielsenReduced (U : Set (FreeGroup α)) : Prop where
  ne_one : ∀ x ∈ U ∪ U⁻¹, x ≠ 1
  norm_le_norm_mul : ∀ x ∈ U ∪ U⁻¹, ∀ y ∈ U ∪ U⁻¹, x * y ≠ 1 →
    x.norm ≤ (x * y).norm ∧ y.norm ≤ (x * y).norm
  norm_add_norm_lt : ∀ x ∈ U ∪ U⁻¹, ∀ y ∈ U ∪ U⁻¹, ∀ z ∈ U ∪ U⁻¹, x * y ≠ 1 → y * z ≠ 1 →
    x.norm + z.norm < (x * y * z).norm + y.norm

/-- Two elements `u` and `v` of a free group form a **Nielsen reduced pair** if the set `{u, v}` is
Nielsen reduced: the conditions are asked of all products of `u`, `v` and their inverses.

Original citation: Lyndon, Schupp, Combinatorial Group Theory.
See more: standard notion (Moldenhauer–Rosenberger, Cryptosystems Using Automorphisms of Finitely Generated
Free Groups, arXiv:1603.02328, Definition 2)
Convention: for `u ≠ 1` the pairs `u`, `u` and `u`, `u⁻¹` are reduced. -/
def IsNielsenReducedPair (u v : FreeGroup α) : Prop :=
  IsNielsenReduced {u, v}

end Published3
