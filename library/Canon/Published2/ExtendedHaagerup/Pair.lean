/-
The pair of principal graphs of the extended Haagerup subfactor.
-/
import Canon.PrincipalGraph.IndexBelowFive
import Canon.Published2.PrincipalGraphPair.Basic

/-!
# The extended Haagerup pair

## Main definitions

* `Published2.ExtendedHaagerup.pair`: the principal graphs of the extended Haagerup subfactor with
  their duality.
-/

open Published2.PointedGraph

namespace Published2.ExtendedHaagerup

/-- The depths of the vertices of the first graph. -/
private theorem isLevel_extendedHaagerup :
    IsLevel PointedGraph.extendedHaagerup ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 8, 9, 10] :=
  ⟨rfl, by decide, by decide⟩

/-- The depths of the vertices of the second graph. -/
private theorem isLevel_extendedHaagerupDual :
    IsLevel PointedGraph.extendedHaagerupDual ![0, 1, 2, 3, 4, 5, 6, 7, 8, 8, 9, 9] :=
  ⟨rfl, by decide, by decide⟩

/-- The **extended Haagerup pair**: the principal graph and the dual principal graph of the extended
Haagerup subfactor, with the duality of their vertices. The even vertices are self-dual except for
the two ends `10` and `13` of the principal graph, which are dual to each other. Odd vertices are
dual to the odd vertices of the other graph at the same depth: those at the depths `1`, `3`, `5` and
`7`, of which each graph has one, and the vertices `9` and `12` of the principal graph to the
vertices `10` and `11` of the dual one.

See more: amp-classification-subfactors-index p.73
See more: jones-morrison-snyder-index-5 p.21
Convention: the first source names the pair by two strings, which list the edges depth by depth and then the duals of the vertices at the even depths. -/
def pair : PrincipalGraphPair (Fin 14) (Fin 12) where
  principal := .extendedHaagerup
  dualPrincipal := .extendedHaagerupDual
  isConnected_principal := isLevel_extendedHaagerup.isConnected
  isConnected_dualPrincipal := isLevel_extendedHaagerupDual.isConnected
  depth_ne_principal _ _ := isLevel_extendedHaagerup.depth_ne
  depth_ne_dualPrincipal _ _ := isLevel_extendedHaagerupDual.depth_ne
  dual := Sum.elim
    ![.inl 0, .inr 1, .inl 2, .inr 3, .inl 4, .inr 5, .inl 6, .inr 7, .inl 8, .inr 10, .inl 13,
      .inl 11, .inr 11, .inl 10]
    ![.inr 0, .inl 1, .inr 2, .inl 3, .inr 4, .inl 5, .inr 6, .inl 7, .inr 8, .inr 9, .inl 9,
      .inl 12]
  dual_dual := by decide
  depth_dual := by
    have key (y : Fin 14 ⊕ Fin 12) :
        Sum.elim (depth .extendedHaagerup) (depth .extendedHaagerupDual) y =
        (Sum.elim ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 8, 9, 10]
          ![0, 1, 2, 3, 4, 5, 6, 7, 8, 8, 9, 9] y : ℕ) :=
      y.rec isLevel_extendedHaagerup.depth_eq isLevel_extendedHaagerupDual.depth_eq
    simp only [key, Nat.cast_inj]
    decide
  isLeft_dual_inl v := by
    rw [isLevel_extendedHaagerup.mem_evenVertices]
    revert v
    decide
  isRight_dual_inr w := by
    rw [isLevel_extendedHaagerupDual.mem_evenVertices]
    revert w
    decide

end Published2.ExtendedHaagerup
