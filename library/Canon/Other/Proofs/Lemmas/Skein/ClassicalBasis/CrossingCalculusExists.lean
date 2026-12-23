import Canon.Other.Proofs.Lemmas.Skein.ClassicalBasis.CrossingCalculusProof
import Canon.Other.Proofs.Lemmas.Skein.ClassicalBasis.Invariance

/-!
# The crossing calculus of a marked surface

With the empty diagram as reference, isotopy invariance of what graph moves keep says that
isotopic diagrams without crossings bound the same discs. So every marked surface has its crossing
calculus.
-/

noncomputable section

open Set Filter Metric
open scoped Manifold ContDiff Topology

namespace Canon.MarkedSurface

variable {S : MarkedSurface}

namespace CurveDiagram

variable {A B B' : CurveDiagram S}

/-- A graph move can be undone. -/
lemma IsGraphMove.symm (h : A.IsGraphMove B B') : A.IsGraphMove B' B := by
  obtain ⟨R, g, g', hg, hg', hb, ha, hB, hB', hoff, hA⟩ := h
  refine ⟨R, g', g, hg', hg, hb.symm, fun hlt => (ha hlt).symm, hB', hB, hoff.symm, ?_⟩
  refine hA.imp_right fun ⟨f, h1, h2, h3, h4⟩ => ⟨f, h1, h2, ?_, fun hlt => ?_⟩
  · rwa [← hb.self_of_nhdsWithin (right_mem_Icc.2 R.lt.le)]
  · rw [← (ha hlt).self_of_nhdsWithin (left_mem_Icc.2 R.lt.le)]
    exact h4 hlt

/-- Every diagram is in general position with the diagram without curves. -/
lemma isInGeneralPosition_empty (D : CurveDiagram S) :
    (CurveDiagram.empty S).IsInGeneralPosition D := by
  refine IsUnion.isInGeneralPosition (D := D) ⟨?_, fun x => ?_⟩
  · rw [show (CurveDiagram.empty S).image = ∅ from iUnion_eq_empty.2 fun i => i.elim0,
      empty_union]
  · exact disjoint_left.2 fun u ⟨i, _⟩ => i.elim0

/-- Isotopic diagrams without crossings bound the same discs. -/
theorem exists_disc_of_isIsotopic (hB : B.IsCrossingless) (h : B.IsIsotopic B') {k : ℕ}
    (hd : ∃ f : closedBall (0 : ℂ) 1 → S.carrier, Topology.IsEmbedding f ∧
      f '' {z | ‖(z : ℂ)‖ = 1} = B.image ∧
      (f '' {z | ‖(z : ℂ)‖ < 1} ∩ S.marked).ncard = k) :
    ∃ f : closedBall (0 : ℂ) 1 → S.carrier, Topology.IsEmbedding f ∧
      f '' {z | ‖(z : ℂ)‖ = 1} = B'.image ∧
      (f '' {z | ‖(z : ℂ)‖ < 1} ∩ S.marked).ncard = k := by
  have := eq_of_isIsotopic_of_isGraphMove (A := CurveDiagram.empty S) (fun i => i.elim0)
    (F := fun D : CurveDiagram S => ∃ f : closedBall (0 : ℂ) 1 → S.carrier,
      Topology.IsEmbedding f ∧ f '' {z | ‖(z : ℂ)‖ = 1} = D.image ∧
      (f '' {z | ‖(z : ℂ)‖ < 1} ∩ S.marked).ncard = k)
    (fun D D' _ e => by rw [e]) (fun D D' _ _ _ _ hm => propext ⟨fun hd => hm.exists_disc hd,
      fun hd => hm.symm.exists_disc hd⟩)
    hB (isInGeneralPosition_empty B) (isInGeneralPosition_empty B') h
  exact this ▸ hd

end CurveDiagram

/-- Every marked surface has its crossing calculus. -/
theorem crossingCalculus (S : MarkedSurface) : CrossingCalculus S :=
  crossingCalculus_of fun {_ _} hB _ h _ => CurveDiagram.exists_disc_of_isIsotopic hB h

end Canon.MarkedSurface

end
