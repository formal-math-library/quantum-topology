import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SpaceValue.Invariance
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SpaceValue.MiddleLinear
import Canon.Other.Proofs.Lemmas.Skein.RibbonGraph.StrandLabels
import Canon.Other.Proofs.Lemmas.Skein.RibbonGraph.UnionIsotopy
import Canon.Other.Proofs.Lemmas.Skein.RibbonLinking.LoopFlow

/-!
# A drawing with one label for each strand

A graph with a loop beside it gets one label for the loop and one for each strand of the graph.
A drawing of the labelled graph, with the colours put back, computes the values of the graph with
the loop in every colour.

## Main definitions

* `Canon.SpaceRibbonGraph.withLabelledLoop`
* `Canon.SpaceRibbonGraph.labelColour`, `Canon.SpaceRibbonGraph.labelBox`

## Main results

* `Canon.SpaceRibbonGraph.substitute_withLabelledLoop_isIsotopic`
* `Canon.SpaceRibbonGraph.isLevelValue_mapColours_labelColour`
-/

noncomputable section

open CategoryTheory Set
open scoped Manifold ContDiff

namespace Canon.SpaceRibbonGraph

open UnrolledWeightModule RenormalizedInvariant Skein

variable {r : ℕ} [r.AtLeastTwo] (R : SpaceRibbonGraph r) (U : SpatialFramedLink)
  (hd : Disjoint U.toFramedLink.image R.1.image)

include hd in
/-- The loops stay off the labelled graph. -/
lemma disjoint_labelled :
    Disjoint (U.toFramedLink.toRibbonGraph (Coupon := R.1.RelabelledBox Option.some)
      fun _ => (none : Option R.1.Strand)).1.image (R.relabel Option.some).1.image := by
  rw [FramedLink.image_toRibbonGraph, EmbeddedRibbonGraph.image_relabel]
  exact hd

/-- The graph with the loops, labelled by its strands: `none` is the label of the loops. -/
abbrev withLabelledLoop :
    ClosedEmbeddedRibbonGraph (Option R.1.Strand) (R.1.RelabelledBox Option.some) (𝓡 3)
      (EuclideanSpace ℝ (Fin 3)) :=
  RibbonLinking.withLoop U none (R.relabel Option.some) (R.disjoint_labelled U hd)

/-- The colours of the labels, `X` being that of the loops. -/
def labelColour (X : UnrolledWeightModule r) : Option R.1.Strand → UnrolledWeightModule r :=
  fun c => c.elim X R.1.strandColour

/-- The colours of the labelled coupons. -/
def labelBox (X : UnrolledWeightModule r) {s t : List (TangleEnd (Option R.1.Strand))}
    (b : R.1.RelabelledBox Option.some s t) :
    CouponColour (UnrolledWeightModule r) (s.map (Prod.map (R.labelColour X) _root_.id))
      (t.map (Prod.map (R.labelColour X) _root_.id)) :=
  R.1.originalBox (σ := Option.some) (f := R.labelColour X) (fun _ => rfl) b

/-- **The colours put back give the graph with the loops of that colour.** -/
theorem substitute_withLabelledLoop_isIsotopic (X : UnrolledWeightModule r) :
    ((R.withLabelledLoop U hd).substitute (R.labelColour X) (R.labelBox X)).IsIsotopic
      (R.withLoops U.toFramedLink (fun _ => X) hd) := by
  refine Relation.EqvGen.symm _ _ (.rel _ _ (ClosedEmbeddedRibbonGraph.IsotopyStep.of_hasPieces
    ⟨Equiv.refl _, Equiv.refl _, Equiv.refl _, fun i => ?_, fun i => ?_, fun j => ?_,
      fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl⟩))
  · refine Fin.addCases (m := U.numComponents) (n := R.1.numLoops) (fun i => ?_) (fun i => ?_) i
    · show R.labelColour X (Fin.append (fun _ => none) (R.relabel Option.some).1.loopColour
        (Fin.castAdd _ i)) = Fin.append (fun _ => X) R.1.loopColour (Fin.castAdd _ i)
      rw [Fin.append_left, Fin.append_left]
      rfl
    · show R.labelColour X (Fin.append (fun _ => none) (R.relabel Option.some).1.loopColour
        (Fin.natAdd _ i)) = Fin.append (fun _ => X) R.1.loopColour (Fin.natAdd _ i)
      rw [Fin.append_right]
      erw [Fin.append_right]
      rfl
  · have key : ∀ z : Fin 0 ⊕ Fin R.1.numEdges,
        R.labelColour X (Sum.elim (fun i => i.elim0) (R.relabel Option.some).1.edgeColour z) =
          Sum.elim (fun i => i.elim0) R.1.edgeColour z
      | .inl i => i.elim0
      | .inr _ => rfl
    exact key (finSumFinEquiv.symm i)
  · have key : ∀ z : Fin 0 ⊕ Fin R.1.numCoupons,
        CouponLabel.mapColours (R.labelColour X) (R.labelBox X)
            (Sum.elim (fun j => j.elim0) (R.relabel Option.some).1.label z) =
          Sum.elim (fun j => j.elim0) R.1.label z
      | .inl j => j.elim0
      | .inr j => R.1.mapColours_relabelLabel (σ := Option.some) (f := R.labelColour X)
          (fun _ => rfl) j
    exact key (finSumFinEquiv.symm j)

variable {R U hd} {W : ClosedEmbeddedRibbonGraph (Option R.1.Strand)
    (R.1.RelabelledBox Option.some) (𝓡 3) (EuclideanSpace ℝ (Fin 3))}
  {d : SlicedTangle (Option R.1.Strand) (R.1.RelabelledBox Option.some) [] []}

/-- **A drawing of the labelled graph computes the values of all colours of the loops.** -/
theorem isLevelValue_mapColours_labelColour (hW : (R.withLabelledLoop U hd).IsIsotopic W)
    (hdraw : IsDrawing (RibbonPicture.ofGraph W.1) d) (X : UnrolledWeightModule r)
    (hP : (R.withLoops U.toFramedLink (fun _ => X) hd).HasProjectiveStrand) :
    IsLevelValue (typicalTrace r) (d.mapColours (R.labelColour X) (R.labelBox X))
      (R.withLoops U.toFramedLink (fun _ => X) hd).value := by
  let G : SpaceRibbonGraph r := W.substitute (R.labelColour X) (R.labelBox X)
  have hG : (R.withLoops U.toFramedLink (fun _ => X) hd).IsIsotopic G :=
    Relation.EqvGen.trans _ _ _
      (Relation.EqvGen.symm _ _ (R.substitute_withLabelledLoop_isIsotopic U hd X))
      (hW.substitute (f := R.labelColour X) (g := R.labelBox X))
  have hd' : IsDrawing (RibbonPicture.ofGraph G.1)
      (d.mapColours (R.labelColour X) (R.labelBox X)) := by
    show IsDrawing (RibbonPicture.ofGraph (W.substitute (R.labelColour X) (R.labelBox X)).1) _
    rw [RibbonPicture.ofGraph_substitute]
    exact hdraw.mapColours
  obtain ⟨e, he⟩ := (hasProjectiveStrand_iff_of_isIsotopic hG).1 hP
  obtain ⟨x, hx, a, ha, hac⟩ := RibbonLevel.exists_end_of_isDrawing hd' e
  obtain ⟨v, hv⟩ := exists_isProjectiveRenormalizedValue _ ⟨x, hx, a, ha, by rwa [hac]⟩
  rw [HasValue.value_eq ⟨G, _, hG, hd', hv⟩]
  exact isLevelValue_of_isProjectiveRenormalizedValue hv

end Canon.SpaceRibbonGraph

end
