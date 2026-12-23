/-
The pair of principal graphs of Izumi's 2221 subfactor.
-/
import Canon.PrincipalGraph.IndexBelowFive
import Canon.Published2.PrincipalGraphPair.Basic

/-!
# The 2221 pair

## Main definitions

* `Published2.Izumi2221.pair`: the principal graphs of the 2221 subfactor with their duality.
-/

open Published2.PointedGraph

namespace Published2.Izumi2221

/-- The depths of the vertices of the graph 2221. -/
private theorem isLevel_izumi2221 : IsLevel PointedGraph.izumi2221 ![0, 1, 2, 3, 4, 3, 4, 3] :=
  ⟨rfl, by decide, by decide⟩

/-- The **2221 pair**: the principal graph and the dual principal graph of Izumi's subfactor of
index `(5 + √21) / 2`, with the duality of their vertices. Both graphs are the graph 2221. The two
ends `4` and `6` of a graph are dual to each other, since they stand for an automorphism of order
three and its inverse, and the even vertices `0` and `2` are self-dual. Odd vertices are dual to the
vertices of the same label in the other graph.

See more: amp-classification-subfactors-index p.75
See more: jones-morrison-snyder-index-5 p.26 -/
def pair : PrincipalGraphPair (Fin 8) (Fin 8) where
  principal := .izumi2221
  dualPrincipal := .izumi2221
  isConnected_principal := isLevel_izumi2221.isConnected
  isConnected_dualPrincipal := isLevel_izumi2221.isConnected
  depth_ne_principal _ _ := isLevel_izumi2221.depth_ne
  depth_ne_dualPrincipal _ _ := isLevel_izumi2221.depth_ne
  dual := Sum.elim ![.inl 0, .inr 1, .inl 2, .inr 3, .inl 6, .inr 5, .inl 4, .inr 7]
    ![.inr 0, .inl 1, .inr 2, .inl 3, .inr 6, .inl 5, .inr 4, .inl 7]
  dual_dual := by decide
  depth_dual := by
    have key (y : Fin 8 ⊕ Fin 8) : Sum.elim (depth .izumi2221) (depth .izumi2221) y =
        (Sum.elim ![0, 1, 2, 3, 4, 3, 4, 3] ![0, 1, 2, 3, 4, 3, 4, 3] y : ℕ) :=
      y.rec isLevel_izumi2221.depth_eq isLevel_izumi2221.depth_eq
    simp only [key, Nat.cast_inj]
    decide
  isLeft_dual_inl v := by
    rw [isLevel_izumi2221.mem_evenVertices]
    revert v
    decide
  isRight_dual_inr w := by
    rw [isLevel_izumi2221.mem_evenVertices]
    revert w
    decide

end Published2.Izumi2221
