/-
The split union of two link diagrams.
-/
import Canon.Diagram.Basic
import Canon.Lemmas.FurtherTheory.SawollekSplit

/-!
# Split unions of link diagrams

Two link diagrams drawn in disjoint discs of the plane form one diagram, a diagram of the split
union of the two links.

## Main definitions

* `Published3.splitUnion`: the split union of two link diagrams.
* `Published3.orientedSplitUnion`: the split union of two oriented link diagrams.
-/

namespace Published3

open Diagram

/-- The **split union** `D₁ ⊔ D₂` of two link diagrams: the two diagrams are drawn in two disjoint
discs of the plane.  Its crossings are those of `D₁`, in their order, followed by those of `D₂`;
every crossing keeps the cyclic order of its four ends and its over strand, every arc joins the
same two ends as before, and the circles without crossings of both diagrams are kept.

See more: cdm-vassiliev-book p.59
Convention: the source speaks of links in two disjoint balls; here the two diagrams are drawn in two disjoint discs, which are the projections of such balls. -/
def splitUnion (D₁ D₂ : PD) : PD where
  numCrossings := D₁.numCrossings + D₂.numCrossings
  edge d := PD.sumDart D₁ D₂ (Sum.map D₁.edge D₂.edge ((PD.sumDart D₁ D₂).symm d))
  edge_edge := FurtherTheory.Sawollek.splitEdge_splitEdge
  edge_ne := FurtherTheory.Sawollek.splitEdge_ne
  isOver d := Sum.elim D₁.isOver D₂.isOver ((PD.sumDart D₁ D₂).symm d)
  isOver_rot := (FurtherTheory.Sawollek.splitCode D₁ D₂).isOver_rot
  loops := D₁.loops + D₂.loops
  planar := ⟨FurtherTheory.Sawollek.isPlanarPairing_splitEdge D₁ D₂⟩

/-- The directions of the strands of two oriented diagrams, on their split union: every strand and
every circle without crossings keeps its direction, those of the first diagram coming first. -/
def splitOrientation {D₁ D₂ : PD} (o₁ : D₁.Orientation) (o₂ : D₂.Orientation) :
    (splitUnion D₁ D₂).Orientation where
  out d := Sum.elim o₁.out o₂.out ((PD.sumDart D₁ D₂).symm d)
  out_edge d := by
    obtain ⟨x, rfl⟩ := (PD.sumDart D₁ D₂).surjective d
    simp only [splitUnion, Equiv.symm_apply_apply]
    cases x with
    | inl d => exact o₁.out_edge d
    | inr d => exact o₂.out_edge d
  out_opp := fun (d : Fin (D₁.numCrossings + D₂.numCrossings) × ZMod 4) => by
    change Sum.elim o₁.out o₂.out ((PD.sumDart D₁ D₂).symm (d.1, d.2 + 2)) =
      !Sum.elim o₁.out o₂.out ((PD.sumDart D₁ D₂).symm (d.1, d.2))
    rw [PD.sumDart_symm_add]
    rcases (PD.sumDart D₁ D₂).symm (d.1, d.2) with d | d
    · exact o₁.out_opp d
    · exact o₂.out_opp d
  loopDir := Fin.addCases o₁.loopDir o₂.loopDir

/-- The **split union** of two oriented link diagrams: the split union of the two diagrams, in
which every component keeps the direction that it has in its own diagram.

See more: cdm-vassiliev-book p.59
Convention: an oriented diagram is a diagram with an orientation of its strands; the two diagrams are drawn in two disjoint discs. -/
def orientedSplitUnion (X Y : Σ D : PD, D.Orientation) : Σ D : PD, D.Orientation :=
  ⟨splitUnion X.1 Y.1, splitOrientation X.2 Y.2⟩

end Published3
