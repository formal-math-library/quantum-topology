import Canon.Other.Proofs.Lemmas.Skein.Splitting.Triangle.ColouringCount
import Canon.Other.Proofs.Lemmas.Skein.StatedSpanning.EndOrder
import Canon.Other.Proofs.Lemmas.Skein.TangleGeneralPosition.LayeredMap

/-!
# Numbers of ends on three boundary edges

The numbers of ends and of signs `+` on a boundary edge are additive for stacking and depend only
on the edge. When three points name all boundary edges, they are determined by their values at
these points, and if every arc joins two different edges these values are those of arcs at the
corners of a triangle.

## Main results

* `Canon.Skein.StatedTangle.endsOn_stack`
* `Canon.Skein.IsEdgeSystem`: three points, one on each boundary edge.
* `Canon.Skein.IsEdgeSystem.exists_sideCounts`
-/

noncomputable section

open Set Finset
open scoped Manifold ContDiff

namespace Canon.Skein

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F]

namespace Tangle

/-- No end is on the edge of an interior point. -/
lemma endsOn_eq_zero (T : Tangle F) {x : F} (h : x ∉ (𝓡∂ 2).boundary F) : T.endsOn x = 0 :=
  Nat.card_eq_zero.2 (.inl ⟨fun p => h p.2.mem_boundary⟩)

end Tangle

namespace StatedTangle

/-- Points on one boundary edge have as many signs `+` on their edges. -/
lemma plusOn_eq_of_sameBoundaryEdge (α : StatedTangle F) {x y : F} (h : SameBoundaryEdge x y) :
    α.plusOn x = α.plusOn y :=
  Nat.card_congr (Equiv.subtypeEquivRight fun _ =>
    and_congr ⟨h.symm.trans, h.trans⟩ Iff.rfl)

/-- No sign is on the edge of an interior point. -/
lemma plusOn_eq_zero (α : StatedTangle F) {x : F} (h : x ∉ (𝓡∂ 2).boundary F) :
    α.plusOn x = 0 :=
  Nat.card_eq_zero.2 (.inl ⟨fun p => h p.2.1.mem_boundary⟩)

/-- There are at most as many signs `+` as ends. -/
lemma plusOn_le_endsOn (α : StatedTangle F) : α.plusOn ≤ α.endsOn := fun _ =>
  Nat.card_le_card_of_injective
    (fun p => ⟨p.1, p.2.1⟩) fun _ _ e => Subtype.ext (congrArg Subtype.val e :)

/-- The numbers of ends of a stack are the sums. -/
lemma endsOn_stack (α β : StatedTangle F) :
    (α.stack β).endsOn = α.endsOn + β.endsOn := by
  classical
  funext x
  simp only [Tangle.endsOn, Pi.add_apply, Nat.card_eq_fintype_card, Fintype.card_subtype,
    Finset.card_filter, Fintype.sum_prod_type, Fin.sum_univ_add, Tangle.endPoint, Fin.append_left,
    Fin.append_right]
  refine congrArg₂ _
    (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun c _ => if_congr Iff.rfl rfl rfl)
    (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun c _ => if_congr Iff.rfl rfl rfl)

end StatedTangle

/-- Three points, one on each boundary edge. -/
structure IsEdgeSystem (y : Fin 3 → F) : Prop where
  cover : ∀ x ∈ (𝓡∂ 2).boundary F, ∃ j, SameBoundaryEdge (y j) x
  eq_of_sameBoundaryEdge : ∀ i j, SameBoundaryEdge (y i) (y j) → i = j

/-- An arc between two different sides ends on a side exactly when the side it misses is another
one. -/
private lemma corner_count : ∀ a b j : Fin 3, a ≠ b →
    ((if b = j then 1 else 0) + if a = j then 1 else 0) =
      (if -(a + b) = j + 1 then 1 else 0) + if -(a + b) = j + 2 then 1 else 0 := by
  decide

namespace IsEdgeSystem

variable {y : Fin 3 → F} (hy : IsEdgeSystem y)

include hy

/-- The numbers of ends are determined by their values at the three points. -/
lemma endsOn_le_iff {T T' : Tangle F} :
    T.endsOn ≤ T'.endsOn ↔ ∀ j, T.endsOn (y j) ≤ T'.endsOn (y j) := by
  refine ⟨fun h j => h _, fun h x => ?_⟩
  by_cases hx : x ∈ (𝓡∂ 2).boundary F
  · obtain ⟨j, hj⟩ := hy.cover x hx
    rw [← T.endsOn_eq_of_sameBoundaryEdge hj, ← T'.endsOn_eq_of_sameBoundaryEdge hj]
    exact h j
  · rw [T.endsOn_eq_zero hx, T'.endsOn_eq_zero hx]

/-- Equal numbers of ends at the three points are equal numbers everywhere. -/
lemma endsOn_eq_iff {T T' : Tangle F} :
    T.endsOn = T'.endsOn ↔ ∀ j, T.endsOn (y j) = T'.endsOn (y j) :=
  ⟨fun h _ => congrFun h _, fun h => le_antisymm (hy.endsOn_le_iff.2 fun j => (h j).le)
    (hy.endsOn_le_iff.2 fun j => (h j).ge)⟩

/-- Equal numbers of signs `+` at the three points are equal numbers everywhere. -/
lemma plusOn_eq_iff {α β : StatedTangle F} :
    α.plusOn = β.plusOn ↔ ∀ j, α.plusOn (y j) = β.plusOn (y j) := by
  refine ⟨fun h j => congrFun h _, fun h => funext fun x => ?_⟩
  by_cases hx : x ∈ (𝓡∂ 2).boundary F
  · obtain ⟨j, hj⟩ := hy.cover x hx
    rw [← α.plusOn_eq_of_sameBoundaryEdge hj, ← β.plusOn_eq_of_sameBoundaryEdge hj]
    exact h j
  · rw [α.plusOn_eq_zero hx, β.plusOn_eq_zero hx]

/-- When every arc joins two different edges, the numbers of ends and of signs `+` are those of
arcs at the three corners with their signs. -/
lemma exists_sideCounts {α : StatedTangle F}
    (hne : ∀ i, ¬SameBoundaryEdge (α.endPoint (i, false)).proj.1 (α.endPoint (i, true)).proj.1) :
    ∃ x : QuantumTrace.SideCounts,
      x.1.1 = (fun j => α.endsOn (y j)) ∧ x.1.2 = fun j => α.plusOn (y j) := by
  classical
  choose σ hσ using fun p : α.End =>
    hy.cover _ (α.isTangleBand.end_boundary p.1 p.2 :)
  have hiff : ∀ p j, SameBoundaryEdge (y j) (α.endPoint p).proj.1 ↔ σ p = j := fun p j =>
    ⟨fun h => hy.eq_of_sameBoundaryEdge _ _ ((hσ p).trans h.symm), fun h => h ▸ hσ p⟩
  have hσne : ∀ i, σ (i, false) ≠ σ (i, true) := fun i e =>
    hne i ((hσ (i, false)).symm.trans (e ▸ hσ (i, true)))
  -- the corner of an arc is opposite the side it misses
  let m : Fin α.numArcs → Fin 3 := fun i => -(σ (i, false) + σ (i, true))
  have hends : ∀ j, α.endsOn (y j) = #{i | m i = j + 1} + #{i | m i = j + 2} := fun j => by
    simp only [Tangle.endsOn, Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter,
      Fintype.sum_prod_type, Fintype.sum_bool, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [hiff, m]
    convert corner_count (σ (i, false)) (σ (i, true)) j (hσne i) using 3
  refine ⟨⟨(fun j => α.endsOn (y j), fun j => α.plusOn (y j)),
    fun j => α.plusOn_le_endsOn (y j), #{i | m i = 2}, #{i | m i = 1}, #{i | m i = 0}, ?_⟩,
    rfl, rfl⟩
  funext j
  show α.endsOn (y j) = _
  rw [hends]
  fin_cases j <;> simp [Nat.add_comm]

end IsEdgeSystem

end Canon.Skein

end
