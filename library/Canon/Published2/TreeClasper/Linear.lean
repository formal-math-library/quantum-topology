import Canon.Clasper.Adjacent
import Canon.Clasper.TreeClasper
import Canon.Lemmas.Clasper.BoxExample

/-!
# Linear tree claspers

## Main definitions

* `Published2.TreeClasper.IsLinear T`: the nodes of the tree clasper `T` lie in a row.
-/

open scoped Manifold

namespace Published2.TreeClasper

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] {o : Manifold.Orientation I M} {γ : Set M}

/-- A tree clasper is linear if its nodes lie in a row: they can be put in an order in which each of
them is adjacent to the next one.  Such a tree is a path through all the nodes, and every other
branch leads from a node of it directly to a leaf or a disk-leaf.

See more: habiro-claspers p.59
See more: habiro-claspers p.59
See more: habiro-claspers p.60 -/
def IsLinear (T : Clasper.TreeClasper o γ) : Prop :=
  ∃ s : Equiv.Perm (Fin T.numNodes), ∀ i j : Fin T.numNodes, (i : ℕ) + 1 = j →
    T.toBoxedClasper.Adjacent (.inr (.inr (s i))) (.inr (.inr (s j)))

end Published2.TreeClasper
