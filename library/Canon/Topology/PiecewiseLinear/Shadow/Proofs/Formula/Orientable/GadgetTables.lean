/-
A tetrahedron cut into thirteen, and a house in it: the tables.
-/
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Pi
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.GroupTheory.Perm.Sign

/-!
# A house in a tetrahedron: tables

Nine points of the tetrahedron with corners `0, 1, 2, 3` cut it into thirteen tetrahedra, by
inserting the points `4, ..., 8` one after the other.  These tetrahedra collapse onto twenty
triangles, the house, which contain the bottom `{0, 1, 2}`, have at least two triangles at each
edge and carry signs that are opposite across the edges in exactly two.  The properties are
checked by evaluation.

* `HandleCalculus.Shadow.Gadget.coord`, `HandleCalculus.Shadow.Gadget.tet`,
  `HandleCalculus.Shadow.Gadget.house`: the tables.
* `HandleCalculus.Shadow.Gadget.facetForm`, `HandleCalculus.Shadow.Gadget.sepForm`: forms that
  show the tetrahedra to be nondegenerate and to meet in common faces.
-/

namespace HandleCalculus.Shadow.Gadget

/-- The coordinates of the nine points. -/
def coord : Fin 9 → Fin 3 → ℤ :=
  ![
    ![0, 0, 0], ![6, 0, 0], ![0, 6, 0], ![0, 0, 6], ![0, 3, 2], ![0, 2, 2], ![0, 1, 1],
    ![1, 0, 2], ![3, 0, 3]]

/-- The vertices of the thirteen tetrahedra. -/
def tet : Fin 13 → Finset (Fin 9) :=
  ![
    {2, 3, 4, 8}, {1, 2, 4, 8}, {3, 4, 5, 8}, {1, 4, 5, 8}, {1, 4, 5, 6}, {0, 1, 4, 6},
    {3, 5, 6, 8}, {1, 5, 6, 8}, {3, 6, 7, 8}, {1, 6, 7, 8}, {0, 3, 6, 7}, {0, 1, 6, 7},
    {0, 1, 2, 4}]

/-- The triangles of the house, with their signs when listed increasingly. -/
def houseSigned : List (Finset (Fin 9) × ℤ) :=
  [
    ({0, 1, 2}, 1), ({0, 2, 4}, 1), ({2, 3, 4}, 1), ({1, 4, 5}, 1), ({0, 3, 6}, -1),
    ({0, 4, 6}, 1), ({1, 4, 6}, -1), ({1, 5, 6}, 1), ({3, 5, 6}, -1), ({0, 1, 7}, -1),
    ({0, 3, 7}, 1), ({3, 6, 7}, 1), ({1, 2, 8}, -1), ({2, 3, 8}, -1), ({3, 4, 8}, -1),
    ({3, 5, 8}, 1), ({4, 5, 8}, -1), ({1, 6, 8}, -1), ({1, 7, 8}, 1), ({6, 7, 8}, -1)]

/-- The triangles of the house. -/
def house : Finset (Finset (Fin 9)) :=
  (houseSigned.map Prod.fst).toFinset

/-- The insertions: a tetrahedron, the point inserted and its weights at the four vertices. -/
def insertions : List ((Fin 4 → Fin 9) × Fin 9 × (Fin 4 → ℤ)) :=
  [
    (![0, 1, 2, 3], 4, ![1, 0, 3, 2]), (![0, 1, 3, 4], 5, ![2, 0, 1, 6]),
    (![0, 1, 4, 5], 6, ![1, 0, 0, 1]), (![0, 1, 3, 5], 6, ![1, 0, 0, 1]),
    (![0, 1, 3, 6], 7, ![3, 1, 2, 0]), (![1, 2, 3, 4], 8, ![1, 0, 1, 0]),
    (![1, 3, 4, 5], 8, ![1, 1, 0, 0]), (![1, 3, 5, 6], 8, ![1, 1, 0, 0]),
    (![1, 3, 6, 7], 8, ![1, 1, 0, 0])]

/-- The pairs removed by the collapse onto the house, in order. -/
def collapses : List (Finset (Fin 9) × Finset (Fin 9)) :=
  [
    ({3, 4, 5, 8}, {3, 4, 5}), ({3, 6, 7, 8}, {3, 7, 8}), ({3, 5, 6, 8}, {3, 6, 8}),
    ({1, 4, 5, 6}, {4, 5, 6}), ({1, 5, 6, 8}, {5, 6, 8}), ({1, 4, 5, 8}, {1, 5, 8}),
    ({1, 2, 4, 8}, {1, 4, 8}), ({0, 1, 2, 4}, {1, 2, 4}), ({0, 1, 4, 6}, {0, 1, 4}),
    ({0, 1, 6, 7}, {0, 1, 6}), ({0, 3, 6, 7}, {0, 6, 7}), ({1, 6, 7, 8}, {1, 6, 7}),
    ({2, 3, 4, 8}, {2, 4, 8})]

/-- The value of an affine form at a point. -/
def value (f : Fin 4 → ℤ) (v : Fin 9) : ℤ :=
  f 0 * coord v 0 + f 1 * coord v 1 + f 2 * coord v 2 + f 3

/-- Forms vanishing at all vertices of a tetrahedron but one. -/
def facetForm : List (Fin 13 × Fin 9 × (Fin 4 → ℤ)) :=
  [
    (0, 2, ![-3, -4, -3, 18]), (0, 3, ![1, 2, 3, -12]), (0, 4, ![1, 1, 1, -6]),
    (0, 8, ![1, 0, 0, 0]), (1, 1, ![1, 2, 3, -12]), (1, 2, ![3, 4, 3, -18]),
    (1, 4, ![1, 1, 1, -6]), (1, 8, ![2, 2, 3, -12]), (2, 3, ![-1, 0, 3, -6]),
    (2, 4, ![-1, -2, -1, 6]), (2, 5, ![-3, -4, -3, 18]), (2, 8, ![-1, 0, 0, 0]),
    (3, 1, ![-1, 0, 3, -6]), (3, 4, ![1, 2, 1, -6]), (3, 5, ![3, 4, 3, -18]),
    (3, 8, ![1, 0, 3, -6]), (4, 1, ![1, 0, 0, 0]), (4, 4, ![0, -1, 1, 0]),
    (4, 5, ![1, -6, 12, -6]), (4, 6, ![1, 0, 3, -6]), (5, 0, ![1, -6, 12, -6]),
    (5, 1, ![1, 0, 0, 0]), (5, 4, ![0, -1, 1, 0]), (5, 6, ![0, -2, 3, 0]),
    (6, 3, ![-1, -1, 1, 0]), (6, 5, ![-1, -5, -1, 6]), (6, 6, ![-1, -2, -1, 6]),
    (6, 8, ![-1, 0, 0, 0]), (7, 1, ![-1, -1, 1, 0]), (7, 5, ![1, 5, 1, -6]),
    (7, 6, ![1, 2, 1, -6]), (7, 8, ![0, -1, 1, 0]), (8, 3, ![-1, 1, 2, -3]),
    (8, 6, ![0, -1, 0, 0]), (8, 7, ![-1, -5, -1, 6]), (8, 8, ![-4, -5, -1, 6]),
    (9, 1, ![-1, 1, 2, -3]), (9, 6, ![0, 1, 0, 0]), (9, 7, ![1, 5, 1, -6]),
    (9, 8, ![2, 7, 5, -12]), (10, 0, ![-4, -5, -1, 6]), (10, 3, ![2, 1, -1, 0]),
    (10, 6, ![0, 1, 0, 0]), (10, 7, ![-1, 0, 0, 0]), (11, 0, ![2, 7, 5, -12]),
    (11, 1, ![2, 1, -1, 0]), (11, 6, ![0, -1, 0, 0]), (11, 7, ![0, -1, 1, 0]),
    (12, 0, ![2, 2, 3, -12]), (12, 1, ![1, 0, 0, 0]), (12, 2, ![0, -2, 3, 0]),
    (12, 4, ![0, 0, 1, 0])]

/-- Forms separating two tetrahedra away from their common vertices. -/
def sepForm : List (Fin 13 × Fin 13 × (Fin 4 → ℤ)) :=
  [
    (0, 1, ![1, 2, 3, -12]), (0, 2, ![3, 4, 3, -18]), (0, 3, ![2, 3, 3, -15]),
    (0, 4, ![2, 3, 4, -17]), (0, 5, ![2, 3, 4, -17]), (0, 6, ![2, 3, 2, -12]),
    (0, 7, ![1, 2, 2, -9]), (0, 8, ![1, 2, 1, -6]), (0, 9, ![0, 1, 1, -3]),
    (0, 10, ![2, 2, 1, -6]), (0, 11, ![0, 1, 2, -5]), (0, 12, ![3, 4, 6, -24]),
    (1, 2, ![1, 1, 0, -3]), (1, 3, ![3, 4, 3, -18]), (1, 4, ![5, 6, 6, -30]),
    (1, 5, ![5, 6, 6, -30]), (1, 6, ![2, 2, -1, -3]), (1, 7, ![2, 3, 2, -12]),
    (1, 8, ![1, 2, 0, -3]), (1, 9, ![1, 2, 1, -6]), (1, 10, ![1, 1, 0, -2]),
    (1, 11, ![1, 2, 2, -6]), (1, 12, ![2, 2, 3, -12]), (2, 3, ![-1, 0, 3, -6]),
    (2, 4, ![0, 0, 1, -2]), (2, 5, ![0, -1, 3, -3]), (2, 6, ![1, 2, 1, -6]),
    (2, 7, ![0, 1, 2, -6]), (2, 8, ![1, 3, 1, -6]), (2, 9, ![0, 1, 1, -3]),
    (2, 10, ![2, 3, 1, -6]), (2, 11, ![0, 1, 2, -5]), (2, 12, ![0, -1, 2, -1]),
    (3, 4, ![1, 0, 3, -6]), (3, 5, ![1, -2, 6, -6]), (3, 6, ![2, 3, 0, -6]),
    (3, 7, ![1, 2, 1, -6]), (3, 8, ![1, 2, 0, -3]), (3, 9, ![1, 3, 1, -6]),
    (3, 10, ![2, 2, 0, -3]), (3, 11, ![1, 2, 2, -6]), (3, 12, ![1, -2, 6, -6]),
    (4, 5, ![1, -6, 12, -6]), (4, 6, ![1, 2, -2, 0]), (4, 7, ![0, 1, -1, 0]),
    (4, 8, ![1, 2, -1, -1]), (4, 9, ![1, 6, 0, -6]), (4, 10, ![1, 2, 0, -2]),
    (4, 11, ![1, 4, 2, -6]), (4, 12, ![1, -8, 15, -6]), (5, 6, ![0, 2, -3, 1]),
    (5, 7, ![-1, 7, -13, 6]), (5, 8, ![0, 2, -3, 1]), (5, 9, ![-1, 7, -13, 6]),
    (5, 10, ![1, 1, -1, 0]), (5, 11, ![0, 1, -1, 0]), (5, 12, ![0, -2, 3, 0]),
    (6, 7, ![-1, -1, 1, 0]), (6, 8, ![1, 5, 1, -6]), (6, 9, ![0, 2, 1, -3]),
    (6, 10, ![2, 5, 1, -6]), (6, 11, ![0, 3, 2, -5]), (6, 12, ![0, -4, 6, -1]),
    (7, 8, ![1, 3, 0, -3]), (7, 9, ![1, 5, 1, -6]), (7, 10, ![1, 2, 0, -2]),
    (7, 11, ![1, 4, 2, -6]), (7, 12, ![1, -14, 21, -6]), (8, 9, ![-1, 1, 2, -3]),
    (8, 10, ![4, 5, 1, -6]), (8, 11, ![0, 1, 1, -2]), (8, 12, ![0, -4, 6, -1]),
    (9, 10, ![1, 1, 0, -1]), (9, 11, ![2, 7, 5, -12]), (9, 12, ![1, -14, 21, -6]),
    (10, 11, ![-2, -1, 1, 0]), (10, 12, ![-1, -3, 4, 0]), (11, 12, ![0, -3, 4, 0])]

/-- The nonempty subsets of the sets of a family. -/
def closure (Δ : Finset (Finset (Fin 9))) : Finset (Finset (Fin 9)) :=
  (Δ.biUnion Finset.powerset).filter fun u => u.Nonempty

/-- The tetrahedra, as a family. -/
def tets : Finset (Finset (Fin 9)) :=
  Finset.univ.image tet

/-- The families met along the collapse. -/
def stage : ℕ → Finset (Finset (Fin 9))
  | 0 => closure tets
  | k + 1 => stage k \ {(collapses.getD k (∅, ∅)).1, (collapses.getD k (∅, ∅)).2}

/-- The sign of a listing of a triangle of the house, `0` for other triples. -/
def sign (a : Fin 3 → Fin 9) : ℤ :=
  if a 0 ≠ a 1 ∧ a 0 ≠ a 2 ∧ a 1 ≠ a 2 then
    ((houseSigned.lookup (Finset.univ.image a)).getD 0) *
      (if a 0 < a 1 then 1 else -1) * (if a 0 < a 2 then 1 else -1) *
        (if a 1 < a 2 then 1 else -1)
  else 0

/-- Tetrahedra covered by the thirteen, found by undoing the insertions. -/
def covered : Finset (Finset (Fin 9)) :=
  insertions.foldr (fun s S => if ∀ j, 0 < s.2.2 j →
      Finset.univ.image (Function.update s.1 j s.2.1) ∈ S
    then insert (Finset.univ.image s.1) S else S) tets

theorem corners_mem_covered : ({0, 1, 2, 3} : Finset (Fin 9)) ∈ covered := by
  decide +kernel

theorem forall_facetForm : ∀ i, ∀ k ∈ tet i, ∃ f ∈ facetForm, f.1 = i ∧ f.2.1 = k ∧
    value f.2.2 k ≠ 0 ∧ ∀ v ∈ tet i, v ≠ k → value f.2.2 v = 0 := by
  decide +kernel

theorem forall_sepForm : ∀ i j, i < j → ∃ f ∈ sepForm, f.1 = i ∧ f.2.1 = j ∧
    (∀ v ∈ tet i, v ∈ tet j → value f.2.2 v = 0) ∧
      (∀ v ∈ tet i, v ∉ tet j → 0 < value f.2.2 v) ∧
        ∀ v ∈ tet j, v ∉ tet i → value f.2.2 v < 0 := by
  decide +kernel

theorem forall_insertions : ∀ s ∈ insertions, (∀ j, 0 ≤ s.2.2 j) ∧ (∃ j, 0 < s.2.2 j) ∧
    ∀ i, ∑ j, s.2.2 j * (coord (s.1 j) i - coord s.2.1 i) = 0 := by
  decide +kernel

theorem forall_stage : ∀ k < collapses.length,
    (collapses.getD k (∅, ∅)).1 ∈ stage k ∧ (collapses.getD k (∅, ∅)).2 ∈ stage k ∧
      (collapses.getD k (∅, ∅)).2 ⊆ (collapses.getD k (∅, ∅)).1 ∧
      (collapses.getD k (∅, ∅)).1.card = (collapses.getD k (∅, ∅)).2.card + 1 ∧
      (∀ s ∈ stage k, (collapses.getD k (∅, ∅)).2 ⊆ s →
        s = (collapses.getD k (∅, ∅)).2 ∨ s = (collapses.getD k (∅, ∅)).1) ∧
      closure (stage (k + 1)) = stage (k + 1) := by
  decide +kernel

theorem stage_last : stage collapses.length = closure house ∧
    closure (closure tets) = closure tets := by
  decide +kernel

theorem house_subset : ∀ t ∈ house, t.card = 3 ∧ ∃ i, t ⊆ tet i := by
  decide +kernel

theorem two_le_house : ∀ t ∈ house, ∀ a ∈ t, ∀ b ∈ t, a ≠ b →
    2 ≤ (house.filter fun u => a ∈ u ∧ b ∈ u).card := by
  decide +kernel

theorem bottom_mem_house : ({0, 1, 2} : Finset (Fin 9)) ∈ house ∧
    (∀ v, (v = 0 ∨ v = 1 ∨ v = 2) ∨ 0 < coord v 2) ∧
      (∀ v, (∀ i, 0 ≤ coord v i) ∧ coord v 0 + coord v 1 + coord v 2 ≤ 6) ∧
        coord 0 = ![0, 0, 0] ∧ coord 1 = ![6, 0, 0] ∧ coord 2 = ![0, 6, 0] ∧
          coord 3 = ![0, 0, 6] := by
  decide +kernel

theorem sign_eq_one_or : ∀ a : Fin 3 → Fin 9, Function.Injective a →
    Finset.univ.image a ∈ house → sign a = 1 ∨ sign a = -1 := by
  decide +kernel

theorem sign_swap : ∀ a : Fin 3 → Fin 9, sign (a ∘ Equiv.swap 0 1) = -sign a ∧
    sign (a ∘ Equiv.swap 1 2) = -sign a := by
  decide +kernel

theorem sign_opposite : ∀ t ∈ house, ∀ u ∈ house, t ≠ u → ∀ x ∈ t, ∀ y ∈ t, x ≠ y → x ∈ u →
    y ∈ u → (house.filter fun w => x ∈ w ∧ y ∈ w).card < 3 →
      ∀ a ∈ t, a ≠ x → a ≠ y → ∀ b ∈ u, b ≠ x → b ≠ y → sign ![a, x, y] = -sign ![b, x, y] := by
  decide +kernel

end HandleCalculus.Shadow.Gadget
