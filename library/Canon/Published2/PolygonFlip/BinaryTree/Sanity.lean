/-
Tests of the triangulations given by binary trees and of rotations.
-/
import Canon.Lemmas.Links2.PolygonTree
import Canon.Published2.PolygonFlip.BinaryTree

/-!
# Tests of binary trees as triangulations of a polygon

Binary trees with `n + 1` nodes correspond to the triangulations of a polygon with `n + 3` vertices,
and under this correspondence rotations are flips.
-/

namespace Published2.PolygonFlip.TreeTest

open BinaryTree

variable {n : ℕ} {t t' : BinaryTree Unit}

/-! ### Examples -/

/-- A tree with one node gives a triangle. -/
theorem treeTriangles_one (i : ℕ) : treeTriangles (nil △ nil) i = {{i, i + 1, i + 2}} :=
  rfl

/-- The tree `(ab)c` cuts a square with the vertices `5, 6, 7, 8` by the diagonal from `5` to
`7`. -/
theorem treeTriangles_left : treeTriangles ((nil △ nil) △ nil) 5 = {{5, 7, 8}, {5, 6, 7}} := by
  decide

/-- The tree `a(bc)` cuts it by the diagonal from `6` to `8`. -/
theorem treeTriangles_right : treeTriangles (nil △ (nil △ nil)) 5 = {{5, 6, 8}, {6, 7, 8}} := by
  decide

/-- A right rotation changes `(ab)c` into `a(bc)`. -/
theorem isRightRotation_three : IsRightRotation ((nil △ nil) △ nil) (nil △ (nil △ nil)) :=
  .root () () nil nil nil

/-- A right rotation does not change `a(bc)` into `(ab)c`. -/
theorem not_isRightRotation_three :
    ¬IsRightRotation (nil △ (nil △ nil)) ((nil △ nil) △ nil) := by
  rintro (_ | h)

/-- A right rotation may take place inside a subtree. -/
theorem isRightRotation_right : IsRightRotation (nil △ ((nil △ nil) △ nil))
    (nil △ (nil △ (nil △ nil))) :=
  .right () nil isRightRotation_three

/-- A rotation can go in both directions. -/
theorem isRotation_three : IsRotation (nil △ (nil △ nil)) ((nil △ nil) △ nil) :=
  .inr isRightRotation_three

/-! ### Triangulations -/

/-- A set of vertices of the polygon as a set of natural numbers. -/
abbrev toNat (s : Finset (Fin (n + 3))) : Finset ℕ :=
  s.image Fin.val

/-- Every binary tree with `n + 1` nodes gives a triangulation of the polygon. -/
theorem exists_triangulation (ht : t.numNodes = n + 1) :
    ∃ T : PolygonTriangulation n, (triangles T).image toNat = treeTriangles t 0 :=
  ⟨ofTree t ht, triangles_ofTree ht⟩

/-- Every triangulation of the polygon is given by exactly one binary tree. -/
theorem existsUnique_tree (T : PolygonTriangulation n) : ∃! t : BinaryTree Unit,
    t.numNodes = n + 1 ∧ treeTriangles t 0 = (triangles T).image toNat := by
  obtain ⟨t, ht, rfl⟩ := exists_ofTree T
  refine ⟨t, ⟨ht, (triangles_ofTree ht).symm⟩, ?_⟩
  rintro t' ⟨ht', h⟩
  rw [← triangles_ofTree ht'] at h
  have h := triangles_injective (Finset.image_injective
    (Finset.image_injective Fin.val_injective) h)
  refine eq_of_edge (i := 0) (ht'.trans ht.symm) fun x y hxy => ?_
  rw [← joined_ofTree (ht := ht), ← h]
  exact joined_ofTree.2 hxy

/-- Two binary trees differ by a rotation exactly when their triangulations differ by a flip. -/
theorem isRotation_iff_isFlip {T T' : PolygonTriangulation n} (ht : t.numNodes = n + 1)
    (ht' : t'.numNodes = n + 1) (h : treeTriangles t 0 = (triangles T).image toNat)
    (h' : treeTriangles t' 0 = (triangles T').image toNat) : IsRotation t t' ↔ IsFlip T T' := by
  rw [← triangles_ofTree ht] at h
  rw [← triangles_ofTree ht'] at h'
  have hi : Function.Injective (Finset.image (toNat (n := n))) :=
    Finset.image_injective (Finset.image_injective Fin.val_injective)
  rw [← triangles_injective (hi h), ← triangles_injective (hi h')]
  exact isRotation_iff

/-- The triangles have their vertices in the polygon, and two of them are different. -/
theorem bounds_of_mem {i : ℕ} {s : Finset ℕ} (h : s ∈ treeTriangles t i) :
    (∀ x ∈ s, i ≤ x ∧ x ≤ i + t.numNodes + 1) ∧ ∃ x ∈ s, ∃ y ∈ s, x < y := by
  obtain ⟨x, y, z, rfl, h₁, h₂, -⟩ := mem_treeTriangles.1 h
  have k₁ := h₁.bounds
  have k₂ := h₂.bounds
  refine ⟨fun w hw => ?_, x, by simp, y, by simp, k₁.2.1⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  omega

/-- A triangulation has one triangle for each node of the tree. -/
theorem card_treeTriangles (t : BinaryTree Unit) (i : ℕ) :
    (treeTriangles t i).card = t.numNodes := by
  induction t generalizing i with
  | nil => rfl
  | node _ l r ihl ihr =>
    rw [treeTriangles, Finset.card_union_of_disjoint, Finset.card_union_of_disjoint, ihl, ihr,
      Finset.card_singleton, numNodes, add_comm 1]
    · refine Finset.disjoint_left.2 fun s hl hr => ?_
      obtain ⟨h, x, hx, y, hy, hxy⟩ := bounds_of_mem hl
      have h₁ := (h y hy).2
      have h₂ := ((bounds_of_mem hr).1 x hx).1
      omega
    · rw [Finset.disjoint_singleton_left, Finset.mem_union, not_or]
      refine ⟨fun h => ?_, fun h => ?_⟩
      · have := ((bounds_of_mem h).1 (i + l.numNodes + r.numNodes + 2) (by simp)).2
        omega
      · have := ((bounds_of_mem h).1 i (by simp)).1
        omega

/-- A polygon with `n + 3` vertices is cut into `n + 1` triangles. -/
theorem card_triangles (T : PolygonTriangulation n) : (triangles T).card = n + 1 := by
  obtain ⟨t, ht, rfl⟩ := exists_ofTree T
  rw [← ht, ← card_treeTriangles t 0, ← triangles_ofTree ht, Finset.card_image_of_injective _
    (Finset.image_injective Fin.val_injective)]

end Published2.PolygonFlip.TreeTest
