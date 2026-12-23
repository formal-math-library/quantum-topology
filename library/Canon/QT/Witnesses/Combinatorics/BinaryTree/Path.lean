import Canon.Combinatorics.BinaryTree.Path

namespace QT.Witnesses.Combinatorics.BinaryTree.Path

open _root_.BinaryTree

/-- The tree `(−) ⊡ (−)`. -/
def cherry : _root_.BinaryTree Unit := .nil △ .nil

/-- The left leaf edge of `(−) ⊡ (−)`. -/
def leftLeaf : Edge cherry :=
  (WithTop.some (.inl (Edge.root .nil)) : WithTop (Edge .nil ⊕ Edge .nil))

/-- The right leaf edge of `(−) ⊡ (−)`. -/
def rightLeaf : Edge cherry :=
  (WithTop.some (.inr (Edge.root .nil)) : WithTop (Edge .nil ⊕ Edge .nil))

/-- The marked binary tree `((−) ⊡ (−), S)` with `S` all three edges: left leaf, right leaf and
root edge (Schommer-Pries, Definition 2.16). -/
def markedCherry : Marked := ⟨cherry, Set.univ⟩

/-- The path from `((−) ⊡ (−), {all edges})` to `((−) ⊡ (−), ∅)` with the three-letter word
`left leaf, right leaf, root edge` (Schommer-Pries, Definition 2.17). -/
def pathCherry : Marked.Path (Set.univ : Set (Edge cherry)) ∅ where
  subset := Set.empty_subset _
  word := [leftLeaf, rightLeaf, Edge.root cherry]
  nodup := by decide
  mem_word e := by
    simp only [Set.mem_sdiff, Set.mem_univ, Set.mem_empty_iff_false, not_false_eq_true,
      and_self, iff_true]
    revert e
    decide

/-- The word of `pathCherry` has three letters. -/
theorem pathCherry_word_length : pathCherry.word.length = 3 := rfl

end QT.Witnesses.Combinatorics.BinaryTree.Path

