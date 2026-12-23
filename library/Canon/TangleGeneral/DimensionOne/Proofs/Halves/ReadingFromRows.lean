import Canon.TangleGeneral.DimensionOne.Proofs.Halves.FarValue
import Canon.TangleGeneral.DimensionOne.Proofs.Halves.GridOuter
import Canon.TangleGeneral.DimensionOne.Proofs.Halves.LongRow
import Canon.TangleGeneral.DimensionOne.Proofs.Halves.ShapeNear
import Canon.TangleGeneral.DimensionOne.Proofs.Halves.TwoRows

/-!
# The reading of a configuration from its rows

Let values `f` on a configuration give values on the end of the upper row, on the long cell those
of the lower row and, outside the interiors of the halves, the outer reading.  Then they are
fillers of the maximum, read as the long cell at the start with the far value.

## Main results

* `TangleGeneral.DimensionOne.exists_reading_of_rows`: **the fillers and their reading.**
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits HomotopicalAlgebra HigherCat
  HigherBord HigherTangle
open CartesianMonoidalCategory (lift)
open CobordismLow.Local (Face hullBoundary topFace embFace)
open CobordismGeneral.Generation (cubeIndex cubeBox)
open TangleGeneral.Local (Sub Diagram insertAt nonSpanning sigmaι)
open TangleGeneral.Generation (IsAligned axisStart signedTurnsVal forgetSign relBoundary_mono)
open TangleGeneral.Values (Faces shape fillersAt endPart_le_boundary)
open Canon (mapSpace)

noncomputable section

namespace TangleGeneral.DimensionOne

variable {j : ℕ} {r sgn : Bool}
  {w : Bool → ∀ i, Fin ((cubeIndex (j + 2) i).len + 1) ↪o Fin ((rowIndex j i).len + 1)}
  (hw : ∀ b, IsExtremumBox (b == r) (w b)) {s : Bool → Faces (rowIndex j)}
  (hs : ∀ b, s b ≤ hullBoundary 1 (rowIndex j))
  (hmeet : ∀ b G, embFace (q := cubeIndex (j + 2)) (w b) (Function.Embedding.refl (Fin 1)) G ∈
    s b ↔ G ∈ hullBoundary 1 (cubeIndex (j + 2)))
  {Z Reg : Diagram (j + 2)}

/-- A half at the start is that half of the near piece. -/
theorem sigmaι_halfPiecesMap_lift (b : Bool) :
    sigmaι b ≫ Sub.lift (halfPiecesMap (j + 1)) (birthShape (j + 1))
        (fun w ↦ birthShapeSplit_le (j + 1) _ (mem_birthShapeSplit_halfPieces w)) =
      halfNonSpanning (j + 1) b ≫ (nonSpanning (longCell (j + 1))).ι ≫ nearPiece (j + 1) :=
  rfl

include hs in
/-- **The fillers and their reading from values on a configuration.** -/
theorem exists_reading_of_rows (hZ : Local.IsTarget Z)
    {γ : pullback (forgetSign 0 (j + 1)) (cappedTurn (j + 1) Z) ⟶
      mapSpace (lowerFaces (j + 1)).toDiagram Z}
    (hγa : γ ≫ mapSpace.precomp (lowerFacesBoundary (j + 1)) Z = signedEnds (j + 1) Z)
    {φ : pullback (signedEnds (j + 1) Z) (mapSpace.precomp (cellEdgeι (j + 1)) Z) ⟶
      mapSpace (birthBoundary (j + 1)).toDiagram Z}
    (hφ : ∀ {L : SSet.{0}}
      (ψ : L ⟶ pullback (signedEnds (j + 1) Z) (mapSpace.precomp (cellEdgeι (j + 1)) Z))
      (θ : L ⟶ mapSpace (halfSource (j + 1) ⋙ tensorRight (Δ[1] : SSet.{0})) Z)
      (q : L ⟶ mapSpace (birthShape (j + 1)).toDiagram Z),
      θ ≫ mapSpace.precomp (lowerFaces (j + 1)).ι Z = ψ ≫ pullback.fst _ _ ≫ γ →
      θ ≫ mapSpace.precomp (halfCell (j + 1) false ≫ shiftStart _) Z =
        ψ ≫ pullback.snd _ _ →
      q ≫ mapSpace.precomp
          (Sub.homOfLE ((birthShapeOuter_le (j + 1)).trans (birthShapeSplit_le (j + 1)))) Z =
        ψ ≫ pullback.fst _ _ ≫ outerReading (j + 1) Z →
      q ≫ mapSpace.precomp (Sub.lift (halfPiecesMap (j + 1)) (birthShape (j + 1))
          fun w ↦ birthShapeSplit_le (j + 1) _ (mem_birthShapeSplit_halfPieces w)) Z =
        lift (ψ ≫ pullback.fst _ _ ≫
            pullback.fst (forgetSign 0 (j + 1)) (cappedTurn (j + 1) Z)) θ ≫
          valueAt (halfConfigurations (j + 1)) →
      Canon.IsHomotopic (ψ ≫ φ) (q ≫ mapSpace.precomp (boundaryToShape (j + 1)) Z))
    (hαy : outerReading (j + 1) Z ≫
        mapSpace.precomp (Sub.lift ((halfOverlap (j + 1)).ι ≫ halfPiecesMap (j + 1))
          (birthShapeOuter (j + 1)) fun z ↦ z.2) Z =
      turnsWith (j + 1) γ ≫ valueAt (overlapShifted (j + 1) (halfLower (j + 1)).ι))
    (v : (pullback (forgetSign 0 (j + 1)) (cappedTurn (j + 1) Z) : SSet.{0}) _⦋0⦌)
    (ha : IsAligned (signedTurnsVal ((pullback.fst (forgetSign 0 (j + 1))
      (cappedTurn (j + 1) Z)).app _ v) (ExtSimplex.vertex 0)).1)
    (hsgn : sgn = (signedTurnsVal ((pullback.fst (forgetSign 0 (j + 1))
      (cappedTurn (j + 1) Z)).app _ v) (ExtSimplex.vertex 0)).2)
    (hr : signOf sgn * axisStart (signedTurnsVal ((pullback.fst (forgetSign 0 (j + 1))
      (cappedTurn (j + 1) Z)).app _ v) (ExtSimplex.vertex 0)).1 = signOf r)
    (hbox : ∀ b, embFace (q := cubeIndex (j + 2)) (w b) (Function.Embedding.refl (Fin 1))
      (topFace 1 _) ∈ hullBoundary 1 (rowIndex j))
    (hcover : ∀ b, ∀ G ∈ hullBoundary 1 (rowIndex j), G ∈ s b ∨
      G ≤ embFace (q := cubeIndex (j + 2)) (w b) (Function.Embedding.refl (Fin 1))
        (topFace 1 _))
    (hlong : ∀ b, ∀ G ∈ hullBoundary 1 (cubeIndex (j + 2)), embFace (q := cubeIndex (j + 2))
      (cubeBox j longInRow) (Function.Embedding.refl (Fin 1)) G ∈ s b)
    (G : (mapSpace (mapSpace.corep (op (rowIndex j)) ⋙ tensorRight (Δ[1] : SSet.{0})) Z) _⦋0⦌)
    (hG₁ : (mapSpace.precomp (Functor.whiskerRight (shape (s true)).ι (tensorRight Δ[1])) Z).app
      _ G = (mapSpace.precomp (rowSides sgn hw hs hmeet true) Z).app _ (γ.app _ v))
    (hG₂ : (mapSpace.precomp (extremumBox (w true) ≫ insertAt _ (edgeVertex 0)) Z).app _ G =
      (mapSpace.precomp (lowerMinimum (j + 1)) Z).app _ (γ.app _ v))
    {L : SSet.{0}} (f : L ⟶ mapSpace Reg Z) {rowT : mapSpace.corep (op (rowIndex j)) ⟶ Reg}
    (ω₀ : L ⟶ mapSpace (endWithSides (shape (s false)) 1) Z)
    (hω₀ : ω₀ ≫ mapSpace.precomp (pushout.inl _ _) Z =
      SSet.const ((mapSpace.precomp (rowSides sgn hw hs hmeet false) Z).app _ (γ.app _ v)))
    (hω₀' : ω₀ ≫ mapSpace.precomp (pushout.inr _ _) Z = f ≫ mapSpace.precomp rowT Z)
    {y : (mapSpace (cellEdge (j + 1)) Z) _⦋0⦌}
    (box : L ⟶ pullback (mapSpace.precomp (cellEdgeι (j + 1)) Z) (SSet.const (X := Δ[0]) y))
    (hbox₀ : box ≫ pullback.fst _ _ =
      ω₀ ≫ mapSpace.precomp (extremumBox (w false) ≫ pushout.inr _ _) Z)
    (hy : (mapSpace.precomp (extremumBoxBoundary (hmeet false) ≫ insertAt _ (edgeVertex 1) ≫
      rowSides sgn hw hs hmeet false) Z).app _ (γ.app _ v) = y)
    (hboxW : Canon.IsWeakEquivalence box)
    (m : representable.{0} (longCell (j + 1)) ⟶ Reg)
    (hm₀ : halfFace (j + 1) false ≫ m = rowLong j ≫ rowT)
    (hm₁ : f ≫ mapSpace.precomp (halfFace (j + 1) true ≫ m) Z =
      SSet.const ((mapSpace.precomp (rowLong j ≫ insertAt _ (edgeVertex 1)) Z).app _ G))
    (hmB : f ≫ mapSpace.precomp ((halvesBoundary (j + 1)).ι ≫ m) Z =
      SSet.const ((mapSpace.precomp (halvesToOuter (j + 1)) Z).app _
        ((outerReading (j + 1) Z).app _ v))) :
    ∃ (upper : L ⟶ pullback (mapSpace.precomp (cellEdgeι (j + 1)) Z)
        (SSet.const (X := Δ[0]) ((signedEnds (j + 1) Z).app _ v)))
      (q : L ⟶ mapSpace (birthShape (j + 1)).toDiagram Z),
      Canon.IsWeakEquivalence upper ∧
      q ≫ mapSpace.precomp (Sub.homOfLE (relBoundary_mono _ (endPart_le_boundary 1)) ≫
          boundaryToShape (j + 1)) Z = SSet.const (farOuterValue v) ∧
      f ≫ mapSpace.precomp ((nonSpanning (longCell (j + 1))).ι ≫ m) Z =
        q ≫ mapSpace.precomp ((nonSpanning (longCell (j + 1))).ι ≫ nearPiece (j + 1)) Z ∧
      Canon.IsHomotopic (upper ≫ fillersAt (cellEdgeι (j + 1)) (signedEnds (j + 1) Z) v ≫ φ)
        (q ≫ mapSpace.precomp (boundaryToShape (j + 1)) Z) := by
  obtain ⟨upper, q, h₀, ht, hf, hh, hW⟩ := exists_upper_of_twoRows sgn hw hs hmeet
    (fun b _ _ _ hz ↦ cutLongFace_cutToRow_mem j (hlong b) hz) hZ hγa hφ hαy v ha hsgn hr hbox
    hcover G hG₁ hG₂ ω₀ hω₀
  refine ⟨upper, q, hW box hbox₀ hy hboxW, ?_, ?_, hh⟩
  · rw [farToOuter_comp, Canon.mapSpace.precomp_comp, reassoc_of% h₀, SSet.const_comp]
  refine precomp_nonSpanning_ext (j + 1) (fun b ↦ ?_) ?_
  · simp only [Category.assoc, ← Canon.mapSpace.precomp_comp]
    rw [← sigmaι_halfPiecesMap_lift,
      show halfNonSpanning (j + 1) b ≫ (nonSpanning (longCell (j + 1))).ι ≫ m =
        halfFace (j + 1) b ≫ m from rfl]
    cases b
    · rw [hf, hm₀, Canon.mapSpace.precomp_comp, ← reassoc_of% hω₀',
        ← Canon.mapSpace.precomp_comp]
    · exact hm₁.trans ht.symm
  · simp only [Category.assoc, ← Canon.mapSpace.precomp_comp]
    rw [show Sub.homOfLE (halvesBoundary_le (j + 1)) ≫ (nonSpanning (longCell (j + 1))).ι ≫
        nearPiece (j + 1) = halvesToOuter (j + 1) ≫
          Sub.homOfLE ((birthShapeOuter_le (j + 1)).trans (birthShapeSplit_le (j + 1))) from rfl]
    refine hmB.trans ?_
    rw [Canon.mapSpace.precomp_comp, reassoc_of% h₀, SSet.const_comp]

end TangleGeneral.DimensionOne
