/-
Tests of the disjoint unions of bordisms.
-/
import Canon.Bordism.Ends
import Canon.Bordism.TwoDim
import Canon.Bordism.Unoriented.Ends
import Canon.Bordism.Unoriented.Forget
import Canon.Lemmas.Bordism.Cospan
import Canon.Lemmas.Bordism.RoundDisc
import Canon.Lemmas.Bordism.TwoDim
import Canon.Published2.Bordism.DisjointUnion

/-!
# Tests of `Canon.Published2.Bordism.DisjointUnion`

The disjoint union represents the monoidal product of the bordism category.  Its ends are the
disjoint unions of the ends, its components those of the two bordisms, and up to the exchange of
the ends it does not depend on the order.  Forgetting orientations turns one disjoint union into the
other.  Two discs have two components, so they are not a connected bordism.
-/

namespace Published2.BordismDisjointUnionSanity

open CategoryTheory MonoidalCategory
open scoped Manifold ContDiff

section Oriented

open BordismB

variable {m : ℕ} {M N P M' N' P' : ClosedOrientedManifold m}

/-- The disjoint union is the one with which the library builds the bordism category. -/
theorem disjointUnion_eq (W : BordismB M N) (W' : BordismB M' N') :
    Bordism.disjointUnion W W' = W.sum W' :=
  rfl

/-- The disjoint union represents the monoidal product of the bordism category. -/
theorem mk_disjointUnion (W : BordismB M N) (W' : BordismB M' N') :
    Hom.mk (Bordism.disjointUnion W W') = (Hom.mk W ⊗ₘ Hom.mk W' : M ⊗ M' ⟶ N ⊗ N') :=
  rfl

/-- The incoming end of the disjoint union is the disjoint union of the incoming ends. -/
theorem inEnd_disjointUnion (W : BordismB M N) (W' : BordismB M' N') (x : M.carrier)
    (x' : M'.carrier) : (Bordism.disjointUnion W W').inEnd (Sum.inl x) = Sum.inl (W.inEnd x) ∧
      (Bordism.disjointUnion W W').inEnd (Sum.inr x') = Sum.inr (W'.inEnd x') :=
  ⟨rfl, rfl⟩

/-- The outgoing end of the disjoint union is the disjoint union of the outgoing ends. -/
theorem outEnd_disjointUnion (W : BordismB M N) (W' : BordismB M' N') (y : N.carrier)
    (y' : N'.carrier) : (Bordism.disjointUnion W W').outEnd (Sum.inl y) = Sum.inl (W.outEnd y) ∧
      (Bordism.disjointUnion W W').outEnd (Sum.inr y') = Sum.inr (W'.outEnd y') :=
  ⟨rfl, rfl⟩

/-- The disjoint union has as many components as the two bordisms together. -/
theorem card_components_disjointUnion (W : BordismB M N) (W' : BordismB M' N') :
    Nat.card (ConnectedComponents (Bordism.disjointUnion W W').carrier) =
      Nat.card (ConnectedComponents W.carrier) + Nat.card (ConnectedComponents W'.carrier) :=
  (Nat.card_congr (ConnectedComponents.equivSum W.carrier W'.carrier)).trans Nat.card_sum

/-- Gluing two disjoint unions gives the disjoint union of the two gluings. -/
theorem glue_disjointUnion_equiv (W₁ : BordismB M N) (W₂ : BordismB N P) (W₁' : BordismB M' N')
    (W₂' : BordismB N' P') :
    (glue (Bordism.disjointUnion W₁ W₁') (Bordism.disjointUnion W₂ W₂')).Equiv
      (Bordism.disjointUnion (glue W₁ W₂) (glue W₁' W₂')) :=
  (isGluing_glue _ _).equiv ((isGluing_glue W₁ W₂).sum (isGluing_glue W₁' W₂'))

/-- Up to the exchange of the ends the disjoint union does not depend on the order. -/
theorem disjointUnion_comm_equiv (W : BordismB M N) (W' : BordismB M' N') :
    ((Bordism.disjointUnion W W').relabelOut (ClosedOrientedManifold.sumComm N N')
        (ClosedOrientedManifold.preserves_sumComm N N')).Equiv
      ((Bordism.disjointUnion W' W).relabelIn (ClosedOrientedManifold.sumComm M M')
        (ClosedOrientedManifold.preserves_sumComm M M')) :=
  sum_comm_equiv W W'

/-- Two discs, a bordism from the empty manifold to two circles, have two components. -/
theorem card_components_disjointUnion_disc :
    Nat.card (ConnectedComponents (Bordism.disjointUnion disc disc).carrier) = 2 := by
  have := connectedSpace_disc
  rw [card_components_disjointUnion, Nat.card_unique]

end Oriented

section Unoriented

open Unoriented.BordismB

variable {m : ℕ} {M N M' N' : ClosedManifold m}

/-- The disjoint union without orientation is the one with which the library builds the bordism
category. -/
theorem unoriented_disjointUnion_eq (W : Unoriented.BordismB M N) (W' : Unoriented.BordismB M' N') :
    UnorientedBordism.disjointUnion W W' = W.sum W' :=
  rfl

/-- The disjoint union represents the monoidal product of the category of bordisms without
orientation. -/
theorem mk_unoriented_disjointUnion (W : Unoriented.BordismB M N)
    (W' : Unoriented.BordismB M' N') :
    Hom.mk (UnorientedBordism.disjointUnion W W') =
      (Hom.mk W ⊗ₘ Hom.mk W' : M ⊗ M' ⟶ N ⊗ N') :=
  rfl

/-- The disjoint union has as many components as the two bordisms together. -/
theorem card_components_unoriented_disjointUnion (W : Unoriented.BordismB M N)
    (W' : Unoriented.BordismB M' N') :
    Nat.card (ConnectedComponents (UnorientedBordism.disjointUnion W W').carrier) =
      Nat.card (ConnectedComponents W.carrier) + Nat.card (ConnectedComponents W'.carrier) := by
  have := ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace (m + 1)) W.carrier
  have := ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace (m + 1)) W'.carrier
  exact (Nat.card_congr (ConnectedComponents.equivSum W.carrier W'.carrier)).trans Nat.card_sum

/-- Forgetting orientations turns the disjoint union of oriented bordisms into that of the
bordisms. -/
theorem forget_disjointUnion {M N M' N' : BordismB.ClosedOrientedManifold m} (W : BordismB M N)
    (W' : BordismB M' N') : (Bordism.disjointUnion W W').forget =
      UnorientedBordism.disjointUnion W.forget W'.forget :=
  BordismB.forget_sum W W'

end Unoriented

end Published2.BordismDisjointUnionSanity
