/-
Tests for the reduced labellings.
-/
import Canon.Diagram.Witnesses.Standard
import Canon.Khovanov.Reduced
import Canon.Lemmas.LinkPoly.KauffmanWitness
import Canon.Published2.ReducedCube
import Canon.Published2.ReducedLabelling

/-!
# Tests for `Published2.reducedLabellings`

* For `n` circles there are `2 ^ (n - 1)` reduced labellings.
* Over all states they are the basis of the reduced Khovanov complex, and the functions on those of
  one state are the module of the reduced cube at that vertex.
* Values: one for the round circle, two for the state of the right-handed trefoil with three
  `0`-smoothings; on two disjoint circles with the first one marked, `1, x` is one and `x, 1` is
  not.
-/

namespace Published2.ReducedLabellingSanity

open Diagram KhovanovB
open LinkPoly.KauffmanWitness (unlink)

variable {D : PD}

/-- Property. For `n` circles there are `2 ^ (n - 1)` reduced labellings. -/
theorem ncard_reducedLabellings (s : D.State) (p : D.Edge) :
    (reducedLabellings D s p).ncard = 2 ^ (Fintype.card (D.Circle s) - 1) := by
  let e : reducedLabellings D s p ≃ ({C // C ≠ D.circleOf s p} → Bool) :=
    { toFun := fun f C => f.1 C.1
      invFun := fun g => ⟨fun C => if h : C = D.circleOf s p then false else g ⟨C, h⟩, dif_pos rfl⟩
      left_inv := fun f => Subtype.ext (funext fun C => by
        by_cases h : C = D.circleOf s p
        · exact (dif_pos h).trans ((congrArg f.1 h).trans f.2).symm
        · exact dif_neg h)
      right_inv := fun g => funext fun C => dif_neg C.2 }
  rw [← Nat.card_coe_set_eq, Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_fun,
    Fintype.card_bool, Fintype.card_subtype_compl, Fintype.card_subtype_eq]

/-- The reduced labellings of all the states together are the basis of the reduced Khovanov
complex. -/
theorem exists_reducedState_iff (p : D.Edge) (S : EnhancedState D) :
    (∃ T : ReducedState D p, T.1 = S) ↔ S.label ∈ reducedLabellings D S.state p :=
  ⟨fun ⟨T, h⟩ => h ▸ T.2, fun h => ⟨⟨S, h⟩, rfl⟩⟩

/-- The module of the reduced cube at a vertex is free on the reduced labellings. -/
theorem vertexModule_eq (R : Type*) [CommRing R] (p : D.Edge) (s : D.State) :
    ReducedCube.VertexModule R D p s = (reducedLabellings D s p → R) :=
  rfl

/-- Value. The round circle has one reduced labelling, and the state of the right-handed trefoil
with three `0`-smoothings has two. -/
theorem ncard_values (p : Example.unknot.Edge) (q : Example.trefoilRight.Edge) :
    (reducedLabellings Example.unknot (fun c => c.elim0) p).ncard = 1 ∧
      (reducedLabellings Example.trefoilRight (fun _ => false) q).ncard = 2 := by
  rw [ncard_reducedLabellings, ncard_reducedLabellings,
    show Fintype.card (Example.unknot.Circle fun c => c.elim0) = 1 by decide,
    show Fintype.card (Example.trefoilRight.Circle fun _ => false) = 2 by decide]
  exact ⟨rfl, rfl⟩

/-- Value. On two disjoint circles with the marked point on the first one, `1, x` is a reduced
labelling and `x, 1` is not. -/
theorem mem_twoCircles :
    (Sum.elim (fun _ => false) fun i : Fin 2 => decide (i = 1)) ∈
        reducedLabellings (unlink 2) (fun c => c.elim0) (Sum.inr (0 : Fin 2)) ∧
      (Sum.elim (fun _ => false) fun i : Fin 2 => decide (i = 0)) ∉
        reducedLabellings (unlink 2) (fun c => c.elim0) (Sum.inr (0 : Fin 2)) :=
  ⟨rfl, Bool.noConfusion⟩

end Published2.ReducedLabellingSanity
