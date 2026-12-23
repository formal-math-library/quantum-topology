import Canon.Published.Braid.PureRelations
import Canon.Lemmas.Links.Braid.PureRelations
import Mathlib.GroupTheory.Perm.Fin

/-!
# Tests for the defining relations of the pure braid group

* `pureBraidRelations_A`: the pure braids `A i j` satisfy the relations.
* `pureBraidRelations_iff`: the relations are defining: the families that satisfy them are the
  images of the braids `A i j` under the homomorphisms from the pure braid group.
* `pureBraidRelations_of_comm`: in a commutative group every family satisfies them.
* `pureBraidRelations_threeStrands`: on three strands two of the elements can be chosen freely.
* `not_pureBraidRelations_far`, `not_pureBraidRelations_nested`: on four strands the elements of
  the pairs `{0, 1}`, `{2, 3}`, and those of the pairs `{1, 2}`, `{0, 3}`, have to commute.
-/

namespace Published.Braid.PureRelationsSanity

open Equiv (Perm swap)

/-- The pure braids `A i j`, in which the strands `i` and `j` make a full twist, satisfy the
relations. -/
theorem pureBraidRelations_A (n : ℕ) :
    PureBraidRelations (_root_.Braid.PureBraidGroup.A (n := n)) :=
  Braid.pureBraidRelations_A n

/-- **The relations are defining.**  A family of elements of a group satisfies the relations
exactly when it is the image of the pure braids `A i j` under a homomorphism from the pure braid
group. -/
theorem pureBraidRelations_iff {G : Type*} [Group G] {n : ℕ} {x : Fin n → Fin n → G} :
    PureBraidRelations x ↔ ∃ φ : ↥(_root_.Braid.PureBraidGroup n) →* G, ∀ i j, i < j →
      φ ⟨_root_.Braid.PureBraidGroup.A i j, _root_.Braid.PureBraidGroup.A_mem i j⟩ = x i j :=
  Braid.pureBraidRelations_iff

/-- In a commutative group every family satisfies the relations. -/
theorem pureBraidRelations_of_comm {G : Type*} [CommGroup G] {n : ℕ} (x : Fin n → Fin n → G) :
    PureBraidRelations x :=
  Braid.pureBraidRelations_of_comm x

/-- On three strands any two elements `a` and `b` at the pairs `{0, 2}` and `{1, 2}`, together with
`(a b)⁻¹` at the pair `{0, 1}`, satisfy the relations. -/
theorem pureBraidRelations_threeStrands {G : Type*} [Group G] (a b : G) :
    PureBraidRelations (Braid.threeStrands a b) :=
  Braid.pureBraidRelations_threeStrands a b

/-- The family with the entries `a` and `b` at two pairs of strands and `1` elsewhere. -/
def pairFamily (p q : Fin 4 × Fin 4) (a b : Perm (Fin 3)) : Fin 4 → Fin 4 → Perm (Fin 3) :=
  fun i j => if (i, j) = p then a else if (i, j) = q then b else 1

/-- The elements of the pairs `{0, 1}` and `{2, 3}` have to commute. -/
theorem not_pureBraidRelations_far :
    ¬ PureBraidRelations (pairFamily (0, 1) (2, 3) (swap 0 1) (swap 1 2)) := by
  intro h
  exact absurd (h.of_lt (r := 0) (s := 1) (i := 2) (j := 3) (by decide) (by decide) (by decide))
    (by decide)

/-- The elements of the pairs `{1, 2}` and `{0, 3}` have to commute. -/
theorem not_pureBraidRelations_nested :
    ¬ PureBraidRelations (pairFamily (1, 2) (0, 3) (swap 0 1) (swap 1 2)) := by
  intro h
  exact absurd (h.of_nested (i := 0) (r := 1) (s := 2) (j := 3) (by decide) (by decide)
    (by decide)) (by decide)

end Published.Braid.PureRelationsSanity
