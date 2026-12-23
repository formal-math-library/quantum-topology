import Canon.Published3.PrincipalGraph.GraphPair

/-!
# Ocneanu's four-partite graph

The vertices of the principal graphs of a subfactor `A ⊆ B` stand for irreducible bimodules, with
`A` on the left in the first graph and `B` on the left in the second. The edges of the two graphs
describe products with the generating bimodule on the right. Together with the duality they
describe the products on the left as well.

## Main definitions

* `Published3.GraphPair.exchange`: the graph pair of the dual subfactor.
* `Published3.GraphPair.ocneanuGraph`: the four-partite graph of a graph pair.
-/

namespace Published3.GraphPair

universe u

variable {V : Bool → Type u}

/-- A vertex of the two graphs, when their names are exchanged. -/
def rename : (Σ s, V s) → Σ s, V !s
  | ⟨true, v⟩ => ⟨false, v⟩
  | ⟨false, v⟩ => ⟨true, v⟩

/-- The graph pair of the **dual subfactor**: the two graphs change places, and the duality stays.

See more: amp-classification-subfactors-index p.13 -/
def exchange (Γ : GraphPair V) : GraphPair fun s => V !s where
  graph s := Γ.graph !s
  depth s := Γ.depth !s
  dual x := rename (Γ.dual ⟨!x.1, x.2⟩)
  depth_eq_zero s := Γ.depth_eq_zero !s
  depth_adj s := Γ.depth_adj !s
  exists_lower s := Γ.exists_lower !s
  dual_dual x := by
    have h : ∀ y : Σ s, V s, (⟨!(rename y).1, (rename y).2⟩ : Σ s, V s) = y := by
      rintro ⟨_ | _, v⟩ <;> rfl
    rw [h, Γ.dual_dual]
    obtain ⟨_ | _, v⟩ := x <;> rfl
  depth_dual x := by
    have h : ∀ y : Σ s, V s, Γ.depth (!(rename y).1) (rename y).2 = Γ.depth y.1 y.2 := by
      rintro ⟨_ | _, v⟩ <;> rfl
    rw [h, Γ.depth_dual]
  dual_fst x := by
    have h : ∀ y : Σ s, V s, (rename y).1 = !y.1 := by
      rintro ⟨_ | _, v⟩ <;> rfl
    rw [h, Bool.not_eq_eq_eq_not, Γ.dual_fst]

/-- The number of edges between two vertices of the two graphs together. -/
def edgesBetween (Γ : GraphPair V) : (Σ s, V s) → (Σ s, V s) → ℕ
  | ⟨true, v⟩, ⟨true, w⟩ => (Γ.graph true).adj v w
  | ⟨false, v⟩, ⟨false, w⟩ => (Γ.graph false).adj v w
  | _, _ => 0

theorem edgesBetween_comm (Γ : GraphPair V) (x y : Σ s, V s) :
    Γ.edgesBetween x y = Γ.edgesBetween y x := by
  obtain ⟨_ | _, v⟩ := x <;> obtain ⟨_ | _, w⟩ := y
  exacts [(Γ.graph _).adj_comm v w, rfl, rfl, (Γ.graph _).adj_comm v w]

/-- **Ocneanu's four-partite graph** of a graph pair. Its vertices are those of both graphs. They
come in four kinds, after the graph of a vertex and the graph of its dual, that is after the
algebras on the left and on the right of a bimodule. Two vertices are joined by their edges in the
two graphs, which change the algebra on the right, and by the edges between their duals, which
change the algebra on the left.

See more: amp-classification-subfactors-index p.10
Convention: the graph is pointed at the base vertex of the first graph. -/
def ocneanuGraph (Γ : GraphPair V) : PointedGraph (Σ s, V s) where
  adj x y := Γ.edgesBetween x y + Γ.edgesBetween (Γ.dual x) (Γ.dual y)
  adj_comm x y := by rw [edgesBetween_comm, edgesBetween_comm _ (Γ.dual x)]
  base := ⟨true, (Γ.graph true).base⟩

end Published3.GraphPair
