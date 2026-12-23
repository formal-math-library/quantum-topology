/-
Tests for split unions of grid diagrams and for connected sums by a merge.
-/
import Canon.Grid.Moves
import Canon.Lemmas.Grid.Diagram
import Canon.Lemmas.LinkPoly.FoamEvaluation.SuccessorParity
import Canon.Lemmas.Links3.Grid.ConnectedSum
import Canon.Lemmas.Perm.CycleCount
import Canon.Lemmas.Perm.CycleTransfer
import Canon.Published3.Grid.Saddle
import Canon.Published3.Grid.SplitUnion
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Order.Hom.Set

/-!
# Tests for split unions and connected sums of grid diagrams

* The decorations of the two diagrams are those of their split union, shifted in the second one, and
  the components of the split union are those of the two diagrams.
* Two diagrams of grid number two give one of the unlink of two components, and the merge gives the
  unknot.
* A connected sum by a merge arises from the split union by a merge move, so that it has one
  component fewer, and any two diagrams with positive grid numbers have exactly one.
-/

namespace Published3.Grid.SplitUnionSanity

open Equiv

variable {m n : ℕ} (G₁ : Grid.Diagram m) (G₂ : Grid.Diagram n)

/-- The decorations in the columns of the first diagram. -/
theorem castAdd (i : Fin m) : (splitUnion G₁ G₂).O (i.castAdd n) = (G₁.O i).castAdd n ∧
    (splitUnion G₁ G₂).X (i.castAdd n) = (G₁.X i).castAdd n := by
  simp [splitUnion, permCongr_apply]

/-- The decorations in the columns of the second diagram. -/
theorem natAdd (j : Fin n) : (splitUnion G₁ G₂).O (j.natAdd m) = (G₂.O j).natAdd m ∧
    (splitUnion G₁ G₂).X (j.natAdd m) = (G₂.X j).natAdd m := by
  simp [splitUnion, permCongr_apply]

/-- The link of the split union runs through the columns of each diagram as the link of this
diagram. -/
theorem next_apply (y : Fin m ⊕ Fin n) : (splitUnion G₁ G₂).next (finSumFinEquiv y) =
    finSumFinEquiv (Perm.sumCongr G₁.next G₂.next y) := by
  rw [Grid.Diagram.next, Perm.mul_apply, Perm.inv_eq_iff_eq]
  rcases y with a | b <;> simp [splitUnion, permCongr_apply, Grid.Diagram.next]

/-- The components of the split union are those of the two diagrams. -/
theorem card_component : Fintype.card (splitUnion G₁ G₂).Component =
    Fintype.card G₁.Component + Fintype.card G₂.Component := by
  simp only [← Nat.card_eq_fintype_card]
  refine Eq.trans ?_ (Perm.card_cycles_sumCongr G₁.next G₂.next)
  refine Perm.card_cycles_eq_of_semiconj _ _ finSumFinEquiv.symm finSumFinEquiv (fun x => ?_)
    (fun y => ?_) (fun y => ?_) (fun x => ?_)
  · obtain ⟨y, rfl⟩ := finSumFinEquiv.surjective x
    rw [next_apply, symm_apply_apply, symm_apply_apply]
    exact Perm.sameCycle_apply_right.2 (.refl _ _)
  · rw [← next_apply]
    exact Perm.sameCycle_apply_right.2 (.refl _ _)
  · rw [symm_apply_apply]
  · rw [apply_symm_apply]

/-- Two unknots. -/
def unknot : Grid.Diagram 2 := ⟨1, swap 0 1, by decide⟩

/-- The split union of two unknots is a diagram of the unlink of two components. -/
theorem splitUnion_unknot : (splitUnion unknot unknot).O = 1 ∧
    (splitUnion unknot unknot).X = swap 0 1 * swap 2 3 := by
  decide

/-- The connected sum of two unknots by a merge. -/
theorem isMergeSum_unknot :
    IsMergeSum unknot unknot ⟨1, swap 0 1 * swap 2 3 * swap 1 2, by decide⟩ := by
  decide

/-- The split union of two unknots is no connected sum of them. -/
theorem not_isMergeSum_unknot : ¬ IsMergeSum unknot unknot (splitUnion unknot unknot) := by
  decide

variable {G₁ G₂} {G : Grid.Diagram (m + n)}

/-- Columns of the two diagrams lie on different components of the split union. -/
theorem not_sameCycle (i : Fin m) (j : Fin n) :
    ¬ (splitUnion G₁ G₂).next.SameCycle (i.castAdd n) (j.natAdd m) := by
  intro h
  have h1 := Perm.SameCycle.rel_of_forall_rel_apply
    (r := fun k l : Fin (m + n) => (k : ℕ) < m ↔ (l : ℕ) < m)
    ⟨fun _ => Iff.rfl, fun h => h.symm, fun h h' => h.trans h'⟩ (fun k => ?_) h
  · simp at h1
  · obtain ⟨a | b, rfl⟩ := finSumFinEquiv.surjective k <;> rw [next_apply] <;> simp

/-- A connected sum by a merge arises from the split union by a merge move. -/
theorem isMerge (h : IsMergeSum G₁ G₂ G) : IsMerge (splitUnion G₁ G₂) G := by
  obtain ⟨hO, i, j, hi, hj, hX⟩ := h
  refine ⟨⟨hO, i.castAdd n, j.natAdd m, ?_, ?_, hX⟩, ?_⟩
  · rw [Fin.lt_def, Fin.val_castAdd, Fin.val_natAdd]
    omega
  · rw [Fin.val_castAdd, Fin.val_natAdd]
    omega
  · have h1 : G.next = swap (i.castAdd n) (j.natAdd m) * (splitUnion G₁ G₂).next := by
      rw [Grid.Diagram.next, Grid.Diagram.next, hO, hX, mul_inv_rev, swap_inv, mul_assoc]
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
    have h2 := Perm.card_cycles_swap_mul_of_not_sameCycle _
      (not_sameCycle (G₁ := G₁) (G₂ := G₂) i j)
    rwa [← h1] at h2

/-- The number of components of a connected sum. -/
theorem card_component_of_isMergeSum (h : IsMergeSum G₁ G₂ G) :
    Fintype.card G.Component + 1 = Fintype.card G₁.Component + Fintype.card G₂.Component :=
  (isMerge h).2.trans (card_component G₁ G₂)

/-- A connected sum by a merge has as many components as a connected sum of diagrams that overlap in
a square. -/
theorem card_component_eq {p : ℕ} {G' : Grid.Diagram p} (h : IsMergeSum G₁ G₂ G)
    (h' : IsConnectedSum G₁ G₂ G') : Fintype.card G.Component = Fintype.card G'.Component :=
  Nat.succ_injective ((card_component_of_isMergeSum h).trans h'.card_component.symm)

/-- The connected sum of two unknots by a merge is a stabilization of the connected sum in which the
two diagrams overlap in a square. -/
theorem isStabilization_unknot : IsConnectedSum unknot unknot ⟨1, (finRotate 3)⁻¹, by decide⟩ ∧
    Grid.Diagram.IsStabilization ⟨1, (finRotate 3)⁻¹, by decide⟩
      ⟨1, swap 0 1 * swap 2 3 * swap 1 2, by decide⟩ := by
  refine ⟨⟨rfl, OrderEmbedding.ofStrictMono ![0, 1] (by decide),
    OrderEmbedding.ofStrictMono ![0, 2] (by decide), 0, 0, ?_⟩, ?_⟩ <;> decide

/-- Two diagrams with positive grid numbers have exactly one connected sum by a merge. -/
theorem existsUnique (hm : 0 < m) (hn : 0 < n) : ∃! G, IsMergeSum G₁ G₂ G := by
  obtain ⟨i, hi⟩ : ∃ i : Fin m, (i : ℕ) + 1 = m := ⟨⟨m - 1, by omega⟩, Nat.sub_add_cancel hm⟩
  obtain ⟨j, hj⟩ : ∃ j : Fin n, (j : ℕ) = 0 := ⟨⟨0, hn⟩, rfl⟩
  refine ⟨⟨(splitUnion G₁ G₂).O, (splitUnion G₁ G₂).X * swap (i.castAdd n) (j.natAdd m),
    fun k => ?_⟩, ⟨rfl, i, j, hi, hj, rfl⟩, ?_⟩
  · rw [Perm.mul_apply]
    rcases eq_or_ne k (i.castAdd n) with rfl | hi'
    · rw [swap_apply_left, (castAdd G₁ G₂ i).1, (natAdd G₁ G₂ j).2, Ne, Fin.ext_iff,
        Fin.val_castAdd, Fin.val_natAdd]
      omega
    · rcases eq_or_ne k (j.natAdd m) with rfl | hj'
      · rw [swap_apply_right, (natAdd G₁ G₂ j).1, (castAdd G₁ G₂ i).2, Ne, Fin.ext_iff,
          Fin.val_castAdd, Fin.val_natAdd]
        omega
      · rw [swap_apply_of_ne_of_ne hi' hj']
        exact (splitUnion G₁ G₂).O_ne_X k
  · rintro ⟨O, X, hOX⟩ ⟨hO, i', j', hi', hj', hX⟩
    obtain rfl : i' = i := Fin.ext (by omega)
    obtain rfl : j' = j := Fin.ext (hj'.trans hj.symm)
    dsimp at hO hX
    subst hO hX
    rfl

end Published3.Grid.SplitUnionSanity
