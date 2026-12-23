import Canon.Other.Proofs.Lemmas.Skein.GFiniteness.ProbeGraphs

/-!
# Congruence and emptiness of graphs of probes

The low and the high graph depend only on their strands and squares, and the graph of a mode
without pieces is empty.

## Main statements

* `Canon.Skein.ProbeBoxes.hasPieces_lowGraph_congr`, `hasPieces_highGraph_congr`: equal pieces
  give the same low or high graph.
* `Canon.Skein.ProbeBoxes.hasPieces_graph_empty`: a mode without vertices gives the empty graph.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon.Skein

universe u v

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  {o : ManifoldOrientation I N} {Vertex Edge : Type} {endPoint : Edge × Bool → Vertex}
  {low : Set N} {P : ProbeCharts o endPoint low}
  {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
  [Finite Vertex] [Finite Edge]

namespace ProbeBoxes

variable (B : ProbeBoxes P κ Coupon)

variable (B' : ProbeBoxes P κ Coupon)

/-- Parts of the probes on a set of squares with the same strands and squares have graphs with the
same pieces. -/
private lemma hasPieces_part_congr
    {Q : Fin (Nat.card {c // (ProbeMode.allLoop endPoint).HasSquare c}) → Prop}
    (hP : ∀ i, Q (((ProbeMode.allLoop endPoint).layout B).attach (i, false)).1 ↔
      Q (((ProbeMode.allLoop endPoint).layout B).attach (i, true)).1)
    (hP' : ∀ i, Q (((ProbeMode.allLoop endPoint).layout B').attach (i, false)).1 ↔
      Q (((ProbeMode.allLoop endPoint).layout B').attach (i, true)).1)
    (he : ∀ i, Q (((ProbeMode.allLoop endPoint).layout B).attach (i, false)).1 ↔
      Q (((ProbeMode.allLoop endPoint).layout B').attach (i, false)).1)
    (hS : ∀ i, Q (((ProbeMode.allLoop endPoint).layout B).attach (i, false)).1 →
      ((ProbeMode.allLoop endPoint).layout B').strand i =
        ((ProbeMode.allLoop endPoint).layout B).strand i)
    (hQ : ∀ c, Q c → ((ProbeMode.allLoop endPoint).layout B').square c =
      ((ProbeMode.allLoop endPoint).layout B).square c) :
    (StepLayout.graph (StepLayout.isLaidOut_part (hP := hP')
      ((ProbeMode.allLoop endPoint).isLaidOut_layout B'))).1.HasPieces
      (StepLayout.graph (StepLayout.isLaidOut_part (hP := hP)
        ((ProbeMode.allLoop endPoint).isLaidOut_layout B))).1
      (StepLayout.graph (StepLayout.isLaidOut_part (hP := hP)
        ((ProbeMode.allLoop endPoint).isLaidOut_layout B))).1.loop
      (StepLayout.graph (StepLayout.isLaidOut_part (hP := hP)
        ((ProbeMode.allLoop endPoint).isLaidOut_layout B))).1.edge
      (StepLayout.graph (StepLayout.isLaidOut_part (hP := hP)
        ((ProbeMode.allLoop endPoint).isLaidOut_layout B))).1.coupon := by
  have key : ∀ {α β : Type} [Finite α] [Finite β] (e : α ≃ β) (i : Fin (Nat.card α)),
      (Finite.equivFin β).symm (((Finite.equivFin α).symm.trans (e.trans (Finite.equivFin β))) i) =
        e ((Finite.equivFin α).symm i) := fun e i => by simp
  let eS := (Finite.equivFin {i // Q
      (((ProbeMode.allLoop endPoint).layout B).attach (i, false)).1}).symm.trans
    ((Equiv.subtypeEquivRight he).trans (Finite.equivFin {i // Q
      (((ProbeMode.allLoop endPoint).layout B').attach (i, false)).1}))
  have hs : ∀ i, (((ProbeMode.allLoop endPoint).layout B').part Q hP').strand (eS i) =
      (((ProbeMode.allLoop endPoint).layout B).part Q hP).strand i ∧
      (((ProbeMode.allLoop endPoint).layout B').part Q hP').strandChart (eS i) =
      (((ProbeMode.allLoop endPoint).layout B).part Q hP).strandChart i := by
    intro i
    simp only [StepLayout.part, StepLayout.ofPlaces, eS]
    erw [key]
    exact ⟨hS _ ((Finite.equivFin _).symm i).2, rfl⟩
  refine StepLayout.hasPieces_of_equiv
    (StepLayout.isLaidOut_part ((ProbeMode.allLoop endPoint).isLaidOut_layout B))
    (StepLayout.isLaidOut_part ((ProbeMode.allLoop endPoint).isLaidOut_layout B')) eS
    (Equiv.refl _) (fun i => ?_) (fun i t _ => ?_) (fun c => ?_) fun c p _ => ?_
  · exact congrArg StepStrand.colour (hs i).1
  · exact congrArg₂ (fun (S : StepStrand κ) (χ : RibbonExamples.Space → N) => (S.arc χ).band I t)
      (hs i).1 (hs i).2
  · exact congrArg FlatSquare.label (hQ _ ((Finite.equivFin {c // Q c}).symm c).2)
  · exact congrArg (fun S : FlatSquare κ Coupon =>
      ((ProbeMode.allLoop endPoint).layout B).squareChart ((Finite.equivFin {c // Q c}).symm c).1
        (S.map p)) (hQ _ ((Finite.equivFin {c // Q c}).symm c).2)

/-- Probes with the same low strands and squares have low graphs with the same pieces. -/
theorem hasPieces_lowGraph_congr
    (hS : ∀ i, (ProbeMode.allLoop endPoint).HasStrand i → i.IsLow → B'.strand i = B.strand i)
    (hQ : ∀ c, (ProbeMode.allLoop endPoint).HasSquare c → c.IsLow → B'.square c = B.square c) :
    B'.lowGraph.1.HasPieces B.lowGraph.1 B.lowGraph.1.loop B.lowGraph.1.edge
      B.lowGraph.1.coupon :=
  B.hasPieces_part_congr B' _ _
    (fun i => (B.lowSquares_attach i false).trans (B'.lowSquares_attach i false).symm)
    (fun i h => hS _ (Subtype.prop _) ((B.lowSquares_attach i false).1 h))
    fun _ h => hQ _ (Subtype.prop _) h

/-- Probes with the same high strands and squares have high graphs with the same pieces. -/
theorem hasPieces_highGraph_congr
    (hS : ∀ i, (ProbeMode.allLoop endPoint).HasStrand i → ¬i.IsLow → B'.strand i = B.strand i)
    (hQ : ∀ c, (ProbeMode.allLoop endPoint).HasSquare c → ¬c.IsLow → B'.square c = B.square c) :
    B'.highGraph.1.HasPieces B.highGraph.1 B.highGraph.1.loop B.highGraph.1.edge
      B.highGraph.1.coupon :=
  B.hasPieces_part_congr B' _ _
    (fun i => not_congr ((B.lowSquares_attach i false).trans (B'.lowSquares_attach i false).symm))
    (fun i h => hS _ (Subtype.prop _) fun h' => h ((B.lowSquares_attach i false).2 h'))
    fun _ h => hQ _ (Subtype.prop _) h

/-- A mode in which all edges are cut and no vertex is present gives the empty graph. -/
theorem hasPieces_graph_empty {m : ProbeMode endPoint} (hc : m.cut = univ) (hv : m.present = ∅) :
    (B.graph m).1.HasPieces (ClosedEmbeddedRibbonGraph.empty κ Coupon I N).1
      (ClosedEmbeddedRibbonGraph.empty κ Coupon I N).1.loop
      (ClosedEmbeddedRibbonGraph.empty κ Coupon I N).1.edge
      (ClosedEmbeddedRibbonGraph.empty κ Coupon I N).1.coupon := by
  have hS : IsEmpty {i // m.HasStrand i} := ⟨fun ⟨i, hi⟩ => by
    cases i <;> simp_all [ProbeMode.HasStrand]⟩
  have hQ : IsEmpty {c // m.HasSquare c} := ⟨fun ⟨c, hc⟩ => by
    cases c <;> simp_all [ProbeMode.HasSquare]⟩
  exact ⟨Equiv.refl (Fin 0), finCongr Nat.card_of_isEmpty.symm, finCongr Nat.card_of_isEmpty.symm,
    fun i => i.elim0, fun i => i.elim0, fun c => c.elim0, fun i => i.elim0, fun i => i.elim0,
    fun c => c.elim0⟩

end ProbeBoxes

end Canon.Skein

end
