/-
Tests for the connected sums of grid diagrams.
-/
import Canon.Published3.Grid.ConnectedSum
import Canon.Grid.Moves
import Canon.Lemmas.Grid.HopfFour
import Canon.Lemmas.Grid.UnknotTwo
import Canon.Lemmas.Links3.Grid.ConnectedSum
import Mathlib.Data.Finset.Card
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Order.Hom.Set

/-!
# Tests for the connected sums of grid diagrams

A connected sum of two trefoil diagrams; the number of components; the Hopf link, which is no
connected sum of two knots; a connected sum with the diagram of the unknot of grid number two is a
stabilization, so it does not change the link.
-/

namespace Published3

namespace Grid

namespace ConnectedSumSanity

open Equiv

variable {m n p : ℕ} {G₁ : Grid.Diagram m} {G₂ : Grid.Diagram n} {G : Grid.Diagram p}

/-- The trefoil diagram with the `O`s on the diagonal and the `X`s two rows higher. -/
def trefoil : Grid.Diagram 5 := ⟨1, finRotate 5 ^ 2, by decide⟩

/-- The rows of the `X`s of a connected sum of two trefoil diagrams. -/
def doubleTrefoilX : Perm (Fin 9) where
  toFun := ![2, 3, 6, 0, 1, 7, 8, 4, 5]
  invFun := ![3, 4, 0, 1, 7, 8, 2, 5, 6]
  left_inv := by decide
  right_inv := by decide

/-- A connected sum of two trefoil diagrams: the first five columns are those of the first diagram,
the third column and the last four are those of the second. -/
theorem isConnectedSum_trefoil :
    IsConnectedSum trefoil trefoil ⟨1, doubleTrefoilX, by decide⟩ := by
  refine ⟨rfl, OrderEmbedding.ofStrictMono ![0, 1, 2, 3, 4] (by decide),
    OrderEmbedding.ofStrictMono ![2, 5, 6, 7, 8] (by decide), 2, 0, ?_⟩
  decide

/-- In a connected sum two components are joined. -/
theorem card_component (h : IsConnectedSum G₁ G₂ G) :
    Fintype.card G.Component + 1 = Fintype.card G₁.Component + Fintype.card G₂.Component :=
  h.card_component

/-- The diagram of the Hopf link of grid number four is no connected sum of diagrams of two knots.
-/
theorem not_isConnectedSum_hopfFour (h₁ : Fintype.card G₁.Component = 1)
    (h₂ : Fintype.card G₂.Component = 1) : ¬ IsConnectedSum G₁ G₂ Grid.Diagram.hopfFour := by
  intro h
  have h3 := h.card_component
  rw [h₁, h₂, Grid.Diagram.hopfFour_card_component] at h3
  omega

/-- **A connected sum with the unknot.** If `G` is a connected sum of the diagram of the unknot of
grid number two and of `G₂`, then `G` is a stabilization of `G₂`. -/
theorem isStabilization {G : Grid.Diagram (n + 1)}
    (h : IsConnectedSum Grid.Diagram.unknotTwo G₂ G) : G₂.IsStabilization G := by
  obtain ⟨-, c₁, c₂, i, j, hc, hi, hj, hO₁, hX₁, hX₂, hO₂⟩ := h
  have hi0 : ∀ i : Fin 2, (Grid.Diagram.unknotTwo.X i : ℕ) + 1 = 2 → i = 0 := by decide
  obtain rfl := hi0 i hi
  have h01 : c₁ 0 = c₂ j := (hc 0 j).2 ⟨rfl, rfl⟩
  have hne : ∀ b, c₂ b ≠ c₁ 1 := fun b hb => absurd ((hc 1 b).1 hb.symm).1 (by decide)
  have hc₂ : ∀ b, c₂ b = (c₁ 1).succAbove b := by
    have h1 : Set.range c₂ = {c₁ 1}ᶜ := by
      refine Set.eq_of_subset_of_ncard_le (Set.range_subset_iff.2 hne) ?_
      rw [Set.ncard_compl, Set.ncard_singleton, Set.ncard_range_of_injective c₂.injective]
      simp
    have h2 : c₂ = Fin.succAboveOrderEmb (c₁ 1) :=
      OrderEmbedding.range_inj.1 (h1.trans (Fin.range_succAbove _).symm)
    exact fun b => congrFun (congrArg DFunLike.coe h2) b
  have hO0 := hO₁ 0
  have hO1 := hO₁ 1
  have hX1 := hX₁ 1 (by decide)
  rw [h01] at hO0
  have hsplit : ∀ (t : Fin (n + 1)) (r : Fin n), r ≠ G₂.O j →
      Grid.Diagram.splitRow (G₂.O j) t r = r.succ := fun t r hr => by
    have h1 : ¬ r < G₂.O j := fun h => by
      rw [Fin.lt_def, hj] at h
      exact Nat.not_lt_zero _ h
    rw [Grid.Diagram.splitRow, if_neg hr, if_neg h1]
  refine ⟨G₂.O j, c₁ 1, (G₂.O j).castSucc, (G₂.O j).succ, Or.inl ⟨rfl, rfl⟩, fun b => ?_,
    fun b => ?_, Fin.ext ?_, Fin.ext ?_⟩
  · rw [← hc₂]
    rcases eq_or_ne b j with rfl | hb
    · rw [Grid.Diagram.splitRow, if_pos rfl]
      exact Fin.ext (hO0.trans hj.symm)
    · rw [hsplit _ _ fun h => hb (G₂.O.injective h)]
      have h1 := hO₂ b hb
      exact Fin.ext (by rw [Fin.val_succ]; omega)
  · have h1 := hX₂ b
    rw [← hc₂]
    by_cases hb : G₂.X b = G₂.O j
    · rw [Grid.Diagram.splitRow, if_pos hb, ← hb]
      exact Fin.ext (by rw [Fin.val_succ]; omega)
    · rw [hsplit _ _ hb]
      exact Fin.ext (by rw [Fin.val_succ]; omega)
  · rw [hO1, Fin.val_succ, hj]
    rfl
  · rw [hX1, Fin.val_castSucc, hj]
    rfl

end ConnectedSumSanity

end Grid

end Published3
