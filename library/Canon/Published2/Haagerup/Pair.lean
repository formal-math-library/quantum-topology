/-
The pair of principal graphs of the Haagerup subfactor.
-/
import Canon.PrincipalGraph.Haagerup
import Canon.Published2.PrincipalGraphPair.Basic

/-!
# The Haagerup pair

## Main definitions

* `Published2.Haagerup.pair`: the principal graphs of the Haagerup subfactor with their duality.
-/

open Published2.PointedGraph

namespace Published2.Haagerup

/-- The depths of the vertices of the first Haagerup graph. -/
private theorem isLevel_haagerup : IsLevel PointedGraph.haagerup ![0, 1, 2, 3, 4, 5, 6, 4, 5, 6] :=
  ⟨rfl, by decide, by decide⟩

/-- The depths of the vertices of the second Haagerup graph. -/
private theorem isLevel_haagerupDual :
    IsLevel PointedGraph.haagerupDual ![0, 1, 2, 3, 4, 4, 5, 5] :=
  ⟨rfl, by decide, by decide⟩

/-- The **Haagerup pair**: the principal graph and the dual principal graph of the Haagerup
subfactor, with the duality of their vertices. The even vertices are self-dual except for the two
ends `6` and `9` of the principal graph, which are dual to each other; they stand for the
automorphisms `σ` and `σ²` of order three. Odd vertices are dual to the vertices of the same label
in the other graph.

See more: amp-classification-subfactors-index p.7
See more: asaeda-haagerup-exotic-subfactors p.28 -/
def pair : PrincipalGraphPair (Fin 10) (Fin 8) where
  principal := .haagerup
  dualPrincipal := .haagerupDual
  isConnected_principal := isLevel_haagerup.isConnected
  isConnected_dualPrincipal := isLevel_haagerupDual.isConnected
  depth_ne_principal _ _ := isLevel_haagerup.depth_ne
  depth_ne_dualPrincipal _ _ := isLevel_haagerupDual.depth_ne
  dual := Sum.elim
    ![.inl 0, .inr 1, .inl 2, .inr 3, .inl 4, .inr 6, .inl 9, .inl 7, .inr 7, .inl 6]
    ![.inr 0, .inl 1, .inr 2, .inl 3, .inr 4, .inr 5, .inl 5, .inl 8]
  dual_dual := by decide
  depth_dual := by
    have key (y : Fin 10 ⊕ Fin 8) : Sum.elim (depth .haagerup) (depth .haagerupDual) y =
        (Sum.elim ![0, 1, 2, 3, 4, 5, 6, 4, 5, 6] ![0, 1, 2, 3, 4, 4, 5, 5] y : ℕ) :=
      y.rec isLevel_haagerup.depth_eq isLevel_haagerupDual.depth_eq
    simp only [key, Nat.cast_inj]
    decide
  isLeft_dual_inl v := by
    rw [isLevel_haagerup.mem_evenVertices]
    revert v
    decide
  isRight_dual_inr w := by
    rw [isLevel_haagerupDual.mem_evenVertices]
    revert w
    decide

end Published2.Haagerup
