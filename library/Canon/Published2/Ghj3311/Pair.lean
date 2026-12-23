/-
The pair of principal graphs of the 3311 subfactor of Goodman, de la Harpe and Jones.
-/
import Canon.PrincipalGraph.IndexBelowFive
import Canon.Published2.PrincipalGraphPair.Basic

/-!
# The 3311 pair

## Main definitions

* `Published2.Ghj3311.pair`: the principal graphs of the 3311 subfactor with their duality.
-/

open Published2.PointedGraph

namespace Published2.Ghj3311

/-- The depths of the vertices of the graph 3311. -/
private theorem isLevel_ghj3311 : IsLevel PointedGraph.ghj3311 ![0, 1, 2, 3, 4, 5, 6, 4, 4] :=
  ⟨rfl, by decide, by decide⟩

/-- The **3311 pair**: the principal graph and the dual principal graph of the subfactor of Goodman,
de la Harpe and Jones of index `3 + √3`, with the duality of their vertices.  Both graphs are the
graph 3311.  The even vertices are self-dual, and the odd vertices are dual to the vertices of the
same label in the other graph.

See more: amp-classification-subfactors-index p.75
See more: jones-morrison-snyder-index-5 p.26 -/
def pair : PrincipalGraphPair (Fin 9) (Fin 9) where
  principal := .ghj3311
  dualPrincipal := .ghj3311
  isConnected_principal := isLevel_ghj3311.isConnected
  isConnected_dualPrincipal := isLevel_ghj3311.isConnected
  depth_ne_principal _ _ := isLevel_ghj3311.depth_ne
  depth_ne_dualPrincipal _ _ := isLevel_ghj3311.depth_ne
  dual := Sum.elim ![.inl 0, .inr 1, .inl 2, .inr 3, .inl 4, .inr 5, .inl 6, .inl 7, .inl 8]
    ![.inr 0, .inl 1, .inr 2, .inl 3, .inr 4, .inl 5, .inr 6, .inr 7, .inr 8]
  dual_dual := by decide
  depth_dual := by
    have key (y : Fin 9 ⊕ Fin 9) : Sum.elim (depth .ghj3311) (depth .ghj3311) y =
        (Sum.elim ![0, 1, 2, 3, 4, 5, 6, 4, 4] ![0, 1, 2, 3, 4, 5, 6, 4, 4] y : ℕ) :=
      y.rec isLevel_ghj3311.depth_eq isLevel_ghj3311.depth_eq
    simp only [key, Nat.cast_inj]
    decide
  isLeft_dual_inl v := by
    rw [isLevel_ghj3311.mem_evenVertices]
    revert v
    decide
  isRight_dual_inr w := by
    rw [isLevel_ghj3311.mem_evenVertices]
    revert w
    decide

end Published2.Ghj3311
