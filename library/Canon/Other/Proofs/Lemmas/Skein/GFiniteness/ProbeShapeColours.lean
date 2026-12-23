import Canon.Other.Proofs.Lemmas.Skein.GFiniteness.ProbeBandRelation
import Canon.Other.Proofs.Lemmas.Skein.GFiniteness.ProbeLowGraph

/-!
# Colourings of the shape of probes

The high graphs of probes are colourings of one shape, whatever the colours of the high strands
and the loops; with a low graph they make the graph with no edge cut.

## Main definitions

* `Canon.Skein.ProbeCharts.probeShape`: the shape of the high graphs.

## Main statements

* `Canon.Skein.SkeinColours.exists_isColouring_highGraph`: high graphs as colourings of it.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff
open CategoryTheory MonoidalCategory

namespace Canon.Skein

open RibbonSkeinModule (classOver)

universe w v u

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {o : ManifoldOrientation I M} {Vertex Edge : Type} {endPoint : Edge × Bool → Vertex}
  {low : Set M} (P : ProbeCharts o endPoint low) [Finite Vertex] [Finite Edge]

namespace ProbeCharts

/-- The number of colours of the shape: a low, a high and a loop colour for each edge. -/
abbrev numShapeColours (_P : ProbeCharts o endPoint low) : ℕ := Nat.card (Fin 3 × Edge)

/-- The probes of the shape: a colour of its own on each strand, no coupon colours. -/
def shapeBoxes : ProbeBoxes P (Fin P.numShapeColours) (fun _ _ => PUnit.{1}) where
  lowColour e := Finite.equivFin _ (0, e)
  highColour e := Finite.equivFin _ (1, e)
  loopColour e := Finite.equivFin _ (2, e)
  band _ := ⟨⟨⟩, ⟨⟩, ⟨⟩, ⟨⟩, ⟨⟩, ⟨⟩, ⟨⟩⟩
  turnStart _ := ⟨⟩
  passStart _ := ⟨⟩
  bandStart _ := ⟨⟩
  bandEnd _ := ⟨⟩
  passEnd _ := ⟨⟩
  turnEnd _ := ⟨⟩
  high _ := ⟨⟩
  lowBox _ := ⟨⟩

/-- The shape of the high graphs. -/
def probeShape :
    ClosedEmbeddedRibbonGraph (Fin P.numShapeColours) (fun _ _ => PUnit.{1}) I M :=
  P.shapeBoxes.highGraph

/-- The shape misses the low points. -/
theorem disjoint_image_probeShape : Disjoint P.probeShape.1.image low :=
  P.shapeBoxes.disjoint_image_highGraph

end ProbeCharts

variable {R : Type w} [CommRing R] {V : Type u} [Category.{v} V] [MonoidalCategory V]
  [RightRigidCategory V] [BraidedCategory V] [RibbonCategory V] [Preadditive V] [Linear R V]

namespace SkeinColours

variable {P} (C : SkeinColours V R) {K : Type*} [Field K] [Algebra R K]

/-- The high graph of probes with the given colours on the high strands and the loops is, up to
numbering, a colouring of the shape, whatever the low strands carry. -/
theorem exists_isColouring_highGraph (y : Edge → C.Colour) (L : Edge → Σ W : V, W ⟶ W)
    (φ : ∀ v, 𝟙_ V ⟶ C.lineObject (C.probeLine P y v)) {N : ℕ}
    (hy : ∀ e, C.lvl (C.obj (y e)) ≤ N) (hL : ∀ e, C.lvl (L e).1 ≤ N) :
    ∃ l, P.probeShape.IsColouring C.lvl N l ∧
      ∀ (x : Edge → C.Colour) (ψ : ∀ v, C.lineObject (C.probeLine P x v) ⟶ 𝟙_ V),
        (C.loopBoxes P x y L φ ψ).highGraph.1.HasPieces l.1 l.1.loop l.1.edge l.1.coupon := by
  let B := C.loopBoxes P y y L φ 0
  let f : Fin P.numShapeColours → V := fun i =>
    ![C.obj (y ((Finite.equivFin _).symm i).2), C.obj (y ((Finite.equivFin _).symm i).2),
      (L ((Finite.equivFin _).symm i).2).1] ((Finite.equivFin _).symm i).1
  obtain ⟨g, hg⟩ := P.shapeBoxes.exists_recolour_highGraph f (B' := B)
    (fun e => by simp [f, B, ProbeCharts.shapeBoxes, probeBoxes])
    (fun e => by simp [f, B, ProbeCharts.shapeBoxes, probeBoxes])
    (fun e => by simp [f, B, ProbeCharts.shapeBoxes, probeBoxes])
  refine ⟨_, ⟨f, g, fun i => ?_, rfl⟩, fun x ψ => ?_⟩
  · obtain ⟨⟨k, e⟩, rfl⟩ := (Finite.equivFin (Fin 3 × Edge)).surjective i
    fin_cases k <;> simp [f, hy, hL]
  refine hg.trans (B.hasPieces_highGraph_congr _ ?_ ?_)
  · rintro (⟨⟨e, s⟩, _ | _⟩ | ⟨e, k⟩ | ⟨a, k⟩) hi hn
    · simp only [ProbeBoxes.strand, loopBoxes, probeBoxes, B]
    · exact absurd rfl hn
    · fin_cases k <;>
        simp [ProbeBoxes.strand, loopBoxes, probeBoxes, B, ProbeLayout.loopStrand,
            ProbeStrand.IsLow] at hn ⊢
    · exact absurd hi ProbeMode.not_hasStrand_cut
  · rintro (⟨v, _ | _⟩ | ⟨⟨e, s⟩, t⟩ | ⟨e, k⟩ | a) hc hn
    · simp only [ProbeBoxes.square, loopBoxes, probeBoxes, B]
    · exact absurd rfl hn
    · cases s <;> cases t <;> simp [ProbeBoxes.square, ProbeBoxes.portBox, loopBoxes, probeBoxes, B,
        PortBox.passLabel, PortBox.turnLabel, ProbeSquare.IsLow] at hn ⊢
    · fin_cases k <;> simp
          [ProbeBoxes.square, loopBoxes, probeBoxes, bandBoxes, B, ProbeLayout.loopSquare,
        ProbeSquare.IsLow] at hn ⊢
    · exact absurd trivial hn

/-- Probes with given low colours have, up to numbering, one low graph. -/
theorem hasPieces_lowGraph (x y y' : Edge → C.Colour) (L L' : Edge → Σ W : V, W ⟶ W)
    (φ : ∀ v, 𝟙_ V ⟶ C.lineObject (C.probeLine P y v))
    (φ' : ∀ v, 𝟙_ V ⟶ C.lineObject (C.probeLine P y' v))
    (ψ : ∀ v, C.lineObject (C.probeLine P x v) ⟶ 𝟙_ V) :
    (C.loopBoxes P x y L φ ψ).lowGraph.1.HasPieces (C.loopBoxes P x y' L' φ' ψ).lowGraph.1
      (C.loopBoxes P x y' L' φ' ψ).lowGraph.1.loop (C.loopBoxes P x y' L' φ' ψ).lowGraph.1.edge
      (C.loopBoxes P x y' L' φ' ψ).lowGraph.1.coupon := by
  refine ProbeBoxes.hasPieces_lowGraph_congr _ _ ?_ ?_
  · rintro (⟨⟨e, s⟩, _ | _⟩ | ⟨e, k⟩ | ⟨a, k⟩) hi hn
    · exact absurd hn Bool.false_ne_true
    · simp only [ProbeBoxes.strand, loopBoxes, probeBoxes]
    · fin_cases k <;>
        simp [ProbeBoxes.strand, loopBoxes, probeBoxes, ProbeLayout.loopStrand, ProbeStrand.IsLow]
            at hn ⊢
    · exact absurd hi ProbeMode.not_hasStrand_cut
  · rintro (⟨v, _ | _⟩ | ⟨⟨e, s⟩, t⟩ | ⟨e, k⟩ | a) hc hn
    · exact absurd hn Bool.false_ne_true
    · simp only [ProbeBoxes.square, loopBoxes, probeBoxes]
    · cases s <;> cases t <;> simp [ProbeBoxes.square, ProbeBoxes.portBox, loopBoxes, probeBoxes,
        PortBox.passLabel, PortBox.turnLabel, ProbeSquare.IsLow] at hn ⊢
    · fin_cases k <;> simp
          [ProbeBoxes.square, loopBoxes, probeBoxes, bandBoxes, ProbeLayout.loopSquare,
        ProbeSquare.IsLow] at hn ⊢
    · exact absurd hc.1 (notMem_empty _)

/-- A colouring of the shape with a low graph has the class of the graph with no edge cut. -/
theorem classOver_union_eq {x y y' : Edge → C.Colour} {L L' : Edge → Σ W : V, W ⟶ W}
    {φ : ∀ v, 𝟙_ V ⟶ C.lineObject (C.probeLine P y v)}
    {φ' : ∀ v, 𝟙_ V ⟶ C.lineObject (C.probeLine P y' v)}
    {ψ : ∀ v, C.lineObject (C.probeLine P x v) ⟶ 𝟙_ V}
    {l : ClosedEmbeddedRibbonGraph V (CouponColour V) I M}
    (hl : (C.loopBoxes P x y L φ ψ).highGraph.1.HasPieces l.1 l.1.loop l.1.edge l.1.coupon)
    (h : Disjoint l.1.image (C.loopBoxes P x y' L' φ' ψ).lowGraph.1.image) :
    classOver o R K (l.union (C.loopBoxes P x y' L' φ' ψ).lowGraph h) =
      classOver o R K ((C.loopBoxes P x y L φ ψ).graph (.cutEdges endPoint ∅)) :=
  RibbonSkeinModule.classOver_eq_of_hasPieces ((hl.union
    (C.hasPieces_lowGraph x y y' L L' φ φ' ψ)
    (C.loopBoxes P x y L φ ψ).disjoint_highGraph_lowGraph h).trans
      (C.loopBoxes P x y L φ ψ).hasPieces_union)

end SkeinColours

end Canon.Skein

end
