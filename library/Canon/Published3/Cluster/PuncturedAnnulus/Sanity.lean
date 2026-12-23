/-
Tests for the quivers of a once-punctured annulus and of a pair of pants.
-/
import Canon.Published3.Cluster.BlockDecomposable
import Canon.Published3.Cluster.PuncturedAnnulus
import Mathlib.Data.Fin.VecNotation
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Tests for the quivers of a once-punctured annulus and of a pair of pants
-/

namespace Published3.Cluster

/-- An ideal triangulation of the annulus with one puncture and `n₁ + n₂` marked points on its two
boundary circles has `3 * 2 + 3 * 1 + (n₁ + n₂) - 6` arcs, and this is the number of vertices of its
quiver. -/
theorem IsQuiverOfDiagram.card_puncturedAnnulus {V : Type*} {n₁ n₂ : ℕ} {B : Matrix V V ℤ}
    (h : IsQuiverOfDiagram (puncturedAnnulusDiagram n₁ n₂) B) :
    Nat.card V = 3 * 2 + 3 * 1 + (n₁ + n₂) - 6 := by
  obtain ⟨e, -⟩ := h
  rw [Nat.card_congr e, Nat.card_eq_fintype_card]
  simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_unit]
  omega

/-- An ideal triangulation of the pair of pants with `n₁ + n₂ + n₃` marked points on its three
boundary circles has `3 * 3 + (n₁ + n₂ + n₃) - 6` arcs, and this is the number of vertices of its
quiver. -/
theorem IsQuiverOfDiagram.card_pants {V : Type*} {n₁ n₂ n₃ : ℕ} {B : Matrix V V ℤ}
    (h : IsQuiverOfDiagram (pantsDiagram n₁ n₂ n₃) B) :
    Nat.card V = 3 * 3 + (n₁ + n₂ + n₃) - 6 := by
  obtain ⟨e, -⟩ := h
  rw [Nat.card_congr e, Nat.card_eq_fintype_card]
  simp only [Fintype.card_sum, Fintype.card_fin]
  omega

/-- The diagrams have no loops, and they do not depend on the order of the two vertices. -/
theorem puncturedAnnulusDiagram_comm (n₁ n₂ : ℕ) (x y : Fin n₁ ⊕ Fin (n₂ + 2) ⊕ Unit) :
    puncturedAnnulusDiagram n₁ n₂ x x = 0 ∧
      puncturedAnnulusDiagram n₁ n₂ x y = puncturedAnnulusDiagram n₁ n₂ y x := by
  have h1 (i : ℕ) : pathEdges i i = 0 := by simp [pathEdges]
  have h2 (i j : ℕ) : pathEdges i j = pathEdges j i := by simp [pathEdges, or_comm]
  constructor
  · rcases x with x | x | x <;> simp [puncturedAnnulusDiagram, h1]
  · rcases x with x | x | x <;> rcases y with y | y | y <;> first | rfl | exact h2 _ _

/-- The diagrams have no loops, and they do not depend on the order of the two vertices. -/
theorem pantsDiagram_comm (n₁ n₂ n₃ : ℕ) (x y : Fin n₁ ⊕ Fin (n₂ + 3) ⊕ Fin n₃) :
    pantsDiagram n₁ n₂ n₃ x x = 0 ∧ pantsDiagram n₁ n₂ n₃ x y = pantsDiagram n₁ n₂ n₃ y x := by
  have h1 (i : ℕ) : pathEdges i i = 0 := by simp [pathEdges]
  have h2 (i j : ℕ) : pathEdges i j = pathEdges j i := by simp [pathEdges, or_comm]
  constructor
  · rcases x with x | x | x <;> simp [pantsDiagram, h1]
  · rcases x with x | x | x <;> rcases y with y | y | y <;> first | rfl | exact h2 _ _

/-- The numbers of edges at the vertices of `Γ(2, 1)`, which has eight edges. -/
theorem sum_puncturedAnnulusDiagram :
    (fun x => ∑ y, puncturedAnnulusDiagram 2 1 x y) =
      Sum.elim ![4, 2] (Sum.elim ![4, 4, 1] fun _ => 1) := by
  decide

/-- The numbers of edges at the vertices of `Γ(2, 1, 1)`, which has eleven edges. -/
theorem sum_pantsDiagram :
    (fun x => ∑ y, pantsDiagram 2 1 1 x y) =
      Sum.elim ![4, 2] (Sum.elim ![4, 3, 3, 3] ![3]) := by
  decide

/-- The block of type `t` whose vertices are those in the list `l`. -/
def listBlock {V : Type*} [DecidableEq V] [Inhabited V] (t : BlockType) (l : List V)
    (h : ∀ a b : Fin t.card, l.getD a default = l.getD b default → a = b := by decide) : Block V :=
  ⟨t, fun a => l.getD a default, fun a b => h a b⟩

/-- Two triangles and a fork, glued. -/
def annulusBlocks : Fin 3 → Block (Fin 2 ⊕ Fin 3 ⊕ Unit) :=
  ![listBlock .II [.inl 0, .inr (.inl 0), .inl 1],
    listBlock .II [.inl 0, .inr (.inl 0), .inr (.inl 1)],
    listBlock .IIIb [.inr (.inl 1), .inr (.inl 2), .inr (.inr ())]]

/-- The quiver glued from two triangles with a common edge and a fork is a quiver of the diagram
`Γ(2, 1)`, so this diagram belongs to a triangulated surface. -/
theorem isQuiverOfDiagram_annulus :
    IsBlockDecomposition annulusBlocks (arrowMatrix (gluedGraph annulusBlocks)) ∧
      IsQuiverOfDiagram (puncturedAnnulusDiagram 2 1) (arrowMatrix (gluedGraph annulusBlocks)) := by
  exact ⟨⟨⟨by decide, by decide⟩, rfl⟩, Equiv.refl _, by decide +kernel, by decide +kernel⟩

/-- Two triangles and three edges, glued. -/
def pantsBlocks : Fin 5 → Block (Fin 1 ⊕ Fin 4 ⊕ Fin 1) :=
  ![listBlock .II [.inl 0, .inr (.inl 0), .inr (.inl 1)], listBlock .I [.inl 0, .inr (.inl 0)],
    listBlock .I [.inr (.inl 1), .inr (.inl 2)], listBlock .I [.inr (.inr 0), .inr (.inl 3)],
    listBlock .II [.inr (.inr 0), .inr (.inl 3), .inr (.inl 2)]]

/-- The quiver glued from two triangles, an edge between them and an edge doubling one of the edges
of each triangle is a quiver of the diagram `Γ(1, 1, 1)`, so this diagram belongs to a triangulated
surface. -/
theorem isQuiverOfDiagram_pants :
    IsBlockDecomposition pantsBlocks (arrowMatrix (gluedGraph pantsBlocks)) ∧
      IsQuiverOfDiagram (pantsDiagram 1 1 1) (arrowMatrix (gluedGraph pantsBlocks)) := by
  exact ⟨⟨⟨by decide, by decide⟩, rfl⟩, Equiv.refl _, by decide +kernel, by decide +kernel⟩

/-- Of the quivers which are an orientation of a triangle only the oriented cycle is a quiver of
this diagram. -/
theorem isQuiverOfDiagram_triangle :
    IsQuiverOfDiagram (fun i j : Fin 3 => if i = j then 0 else 1)
        (arrowMatrix fun i j : Fin 3 => if j = i + 1 then 1 else 0) ∧
      ¬ IsQuiverOfDiagram (fun i j : Fin 3 => if i = j then 0 else 1)
        (arrowMatrix fun i j : Fin 3 => if i < j then 1 else 0) := by
  constructor
  · exact ⟨Equiv.refl _, by decide, by decide⟩
  · rintro ⟨-, -, h⟩
    exact absurd (h 2 0 1 (by decide)) (by decide)

end Published3.Cluster
