/-
The square cut by its diagonal into two ideal triangles, and the lifts of two arcs to them.
-/
import Canon.QuantumTrace.Trace.Sanity
import Canon.Lemmas.QuantumTrace.CrossTransverse
import Canon.Lemmas.Skein.TriangleCut

/-!
# The square cut by its diagonal

The ideal square, triangulated by a diagonal, is a surface with two faces that are glued to each
other along one side of each.  Here are the characteristic maps of its two faces, read on the
ideal triangle, and the lifts to the two faces of two arcs of the thickened square: an arc that
stays in one face, and an arc that crosses the diagonal.

## Main results

* `Skein.SquareCut.squareFace`, `Skein.SquareCut.isFaceMapFamily_squareFace`: the characteristic
  maps of the two faces of the square.
* `Skein.SquareCut.isFaceLift_squareCornerArc_iff`: the arc around a corner of the face `0` has
  one lift, its copy in the triangle for the face `0` and the empty tangle for the face `1`.
* `Skein.SquareCut.isFaceLift_squareArc_iff`: the arc across the diagonal has one lift for each
  state at the point where it crosses the diagonal, the same state on both sides.
* `Skein.SquareCut.squareArc_isVerticallyTransverse`,
  `Skein.SquareCut.squareCornerArc_notMem_edgeSet`: the arc across the diagonal is vertically
  transverse to it, and the corner arc does not pass over it.
-/

namespace Skein.SquareCut

open scoped Manifold ContDiff
open QuantumTraceSanity Surface Surface.IdealTriangulation Surface.IdealRealization
open GluingSanity (squareSide square)

/-- The square cut by its diagonal is two copies of the ideal triangle glued along the side `0`
of each: the faces `0` and `1` of the square, with the edges `0, 1, 2` and `0, 3, 4`. -/
def squareCut : Gluing triangle triangle square where
  edge₁ := 0
  edge₂ := 0
  faceMap₁ := fun _ => 0
  faceMap₂ := fun _ => 1
  edgeMap₁ := ![0, 1, 2]
  edgeMap₂ := ![0, 3, 4]
  map₁ := IdealRealization.map (fun _ => 0) (by decide) ![0, 1, 2] (by decide)
  map₂ := IdealRealization.map (fun _ => 1) (by decide) ![0, 3, 4] (by decide)
  isBoundaryEdge₁ := by unfold IsBoundaryEdge ExistsUnique; decide
  isBoundaryEdge₂ := by unfold IsBoundaryEdge ExistsUnique; decide
  faceMap_bijective := by decide
  side_faceMap₁ := by decide
  side_faceMap₂ := by decide
  edgeMap₁_injective := by decide
  edgeMap₂_injective := by decide
  edgeMap_eq_iff := by decide
  map₁_faceMap := fun _ _ => rfl
  map₂_faceMap := fun _ _ => rfl

/-- The characteristic maps of the two faces of the square, read on the ideal triangle. -/
def squareFace : Fin 2 → IdealRealization triangleSide → IdealRealization squareSide :=
  ![squareCut.map₁, squareCut.map₂]

/-- The two maps are the characteristic maps of the faces of the square. -/
theorem isFaceMapFamily_squareFace : square.IsFaceMapFamily triangle squareFace := by
  intro f x
  fin_cases f
  · exact squareCut.map₁_faceMap () x
  · exact squareCut.map₂_faceMap () x

/-- No side of the ideal triangle is glued to another side. -/
theorem isBoundarySide_triangleSide (k : Fin 3) : IsBoundarySide triangleSide () k :=
  isBoundarySide_of_injective (fun _ _ _ h => h) () k

/-- The arc of the thickened ideal triangle around the corner between the sides `2` and `1`,
from the middle of the side `2`, at the height `0` with state `ε₁`, to the middle of the side
`1`, at the height `1` with state `ε₂`. -/
noncomputable def cornerArc (ε₁ ε₂ : ℤˣ) :
    StatedSurfaceTangle (𝓡∂ 2) (IdealRealization triangleSide) :=
  arcTangle ((isFaceArc_cornerPath (k := 1) (isBoundarySide_triangleSide _)
    (isBoundarySide_triangleSide _)).isTangleParam (h₀ := 0) (h₁ := 1) (r := 1 / 5)
    (by norm_num) (by norm_num)) ε₁ ε₂

/-- The corner arc of the triangle is a vertical arc from a point of the side `2` to a point of
the side `1`. -/
theorem cornerArc_isVerticalArc (ε₁ ε₂ : ℤˣ) :
    ∃ p₁ p₂ : IdealRealization triangleSide × ℝ, (cornerArc ε₁ ε₂).IsVerticalArc p₁ p₂ ε₁ ε₂ ∧
      p₁.1 ∈ triangle.edgeSet (triangle.side () (1 + 1)) ∧
      p₂.1 ∈ triangle.edgeSet (triangle.side () 1) := by
  have h : (cornerArc ε₁ ε₂).IsVerticalArc _ _ ε₁ ε₂ :=
    isVerticalArc_arcTangle_verticalBand (by norm_num) _
      ((isFaceArc_cornerPath (isBoundarySide_triangleSide _)
        (isBoundarySide_triangleSide _)).injOn_faceCurve Fact.out) ε₁ ε₂
  rw [faceCurve_cornerPath_zero, faceCurve_cornerPath_one] at h
  exact ⟨_, _, h,
    (triangle.isSidePoint_faceMap_sideAt () (1 + 1) (t := 1 / 2) (by norm_num)
      (by norm_num)).mem_edgeSet,
    (triangle.isSidePoint_faceMap_sideAt () 1 (t := 1 / 2) (by norm_num)
      (by norm_num)).mem_edgeSet⟩

/-- **The lifts of an arc that does not meet the diagonal.**  When the square is cut into its
two faces, the corner arc of the square, which lies in the face `0`, has exactly one lift: the
corner arc of the triangle, with the same states, for the face `0`, and the empty tangle for the
face `1`. -/
theorem isFaceLift_squareCornerArc_iff (ε₁ ε₂ : ℤˣ)
    (K₀ : Fin 2 → StatedSurfaceTangle (𝓡∂ 2) (IdealRealization triangleSide)) :
    StatedTangle.IsFaceLift squareFace (squareCornerArc ε₁ ε₂) K₀ ↔
      K₀ = ![cornerArc ε₁ ε₂, StatedTangle.empty (𝓡∂ 2) _ ℤˣ] := by
  have key : StatedTangle.IsGluing squareCut.map₁ squareCut.map₂ (squareCornerArc ε₁ ε₂)
      (K₀ 0) (K₀ 1) ↔ K₀ 0 = cornerArc ε₁ ε₂ ∧ K₀ 1 = StatedTangle.empty (𝓡∂ 2) _ ℤˣ :=
    isGluing_faceArc_iff (side₁ := triangleSide) (side₂ := triangleSide) (side := squareSide)
      (φ₁ := fun _ => 0) (φ₂ := fun _ => 1) (ψ₁ := ![0, 1, 2]) (ψ₂ := ![0, 3, 4]) (f₁ := ())
      (by decide) (by decide) (by decide) (by decide) squareCut.boundaryGluing (by decide)
      (isFaceArc_cornerPath (isBoundarySide_square _ (by decide))
        (isBoundarySide_square _ (by decide))) (by norm_num) _ _ ε₁ ε₂ (K₀ 0) (K₀ 1)
  constructor
  · rintro ⟨h1, h2, h3⟩
    obtain ⟨e0, e1⟩ := key.1 ⟨squareCut.boundaryGluing, h1 0, h1 1, h2 0, h2 1,
      fun l p₁ p₂ hp hh => h3 0 1 l p₁ p₂ hp hh⟩
    funext f
    fin_cases f
    · exact e0
    · exact e1
  · rintro rfl
    obtain ⟨h0, h1, h2, h3, h4, h5⟩ := key.2 ⟨rfl, rfl⟩
    have hj₁ : Function.Injective squareCut.map₁ := h0.1.injective
    have hj₂ : Function.Injective squareCut.map₂ := h0.2.1.injective
    refine ⟨fun f => ?_, fun f => ?_, fun f g l p q hpq hh => ?_⟩
    · fin_cases f
      · exact h1
      · exact h2
    · fin_cases f
      · exact h3
      · exact h4
    · fin_cases f <;> fin_cases g
      · rw [show p = q from Prod.ext (hj₁ hpq) hh]
      · exact h5 l p q hpq hh
      · exact (h5 l q p hpq.symm hh.symm).symm
      · rw [show p = q from Prod.ext (hj₂ hpq) hh]


/-- The corner arc of the square does not pass over the diagonal, the interior edge of the
square. -/
theorem squareCornerArc_notMem_edgeSet (ε₁ ε₂ : ℤˣ) :
    ∀ p ∈ (squareCornerArc ε₁ ε₂).1.1, p.1 ∉ square.edgeSet 0 := by
  intro p hp hc
  have hB := hp
  rw [squareCornerArc, arcTangle_verticalBand_bands (by norm_num)] at hB
  obtain ⟨t, ht, hpt, -⟩ := hB
  have hd : p.1 ∈ squareCut.map₂ '' triangle.edgeSet 0 := by
    rw [squareCut.image_edgeSet₂]
    exact hc
  obtain ⟨z, -, hz⟩ := hd
  exact (isFaceArc_cornerPath (isBoundarySide_square _ (by decide))
    (isBoundarySide_square _ (by decide))).map_ne_faceCurve (side₁ := triangleSide)
    (φ := fun _ => 1) (ψ := ![0, 3, 4]) Fact.out (by decide) (by decide) (by decide) ht z
    (hz.trans hpt)

/-- The lower piece of the arc across the diagonal of the square: the arc of the thickened ideal
triangle around the corner between the sides `1` and `0`, from the middle of the side `1`, at
the height `0` with state `ε`, to the middle of the side `0`, at the height `1 / 2` with state
`μ`. -/
noncomputable def lowerPiece (ε μ : ℤˣ) :
    StatedSurfaceTangle (𝓡∂ 2) (IdealRealization triangleSide) :=
  arcTangle ((isFaceArc_cornerPath (k := 0) (isBoundarySide_triangleSide _)
    (isBoundarySide_triangleSide _)).isTangleParam (h₀ := 0) (h₁ := (0 + 1) / 2) (r := 1 / 5)
    (by norm_num) (by norm_num)) ε μ

/-- The upper piece of the arc across the diagonal of the square: the arc of the thickened ideal
triangle around the corner between the sides `1` and `0`, from the middle of the side `1`, at
the height `1` with state `ε`, to the middle of the side `0`, at the height `1 / 2` with state
`μ`. -/
noncomputable def upperPiece (ε μ : ℤˣ) :
    StatedSurfaceTangle (𝓡∂ 2) (IdealRealization triangleSide) :=
  arcTangle ((isFaceArc_cornerPath (k := 0) (isBoundarySide_triangleSide _)
    (isBoundarySide_triangleSide _)).isTangleParam (h₀ := 1) (h₁ := (0 + 1) / 2) (r := 1 / 5)
    (by norm_num) (by norm_num)) ε μ

/-- The lower piece is a vertical arc of the triangle from a point of the side `1`, at the
height `0`, to a point of the side `0`, at the height `1 / 2`. -/
theorem lowerPiece_isVerticalArc (ε μ : ℤˣ) :
    ∃ p₁ p₂ : IdealRealization triangleSide × ℝ, p₁.2 = 0 ∧ p₂.2 = 1 / 2 ∧
      (lowerPiece ε μ).IsVerticalArc p₁ p₂ ε μ ∧
      p₁.1 ∈ triangle.edgeSet (triangle.side () (0 + 1)) ∧
      p₂.1 ∈ triangle.edgeSet (triangle.side () 0) := by
  have h : (lowerPiece ε μ).IsVerticalArc _ _ ε μ :=
    isVerticalArc_arcTangle_verticalBand (by norm_num) _
      ((isFaceArc_cornerPath (isBoundarySide_triangleSide _)
        (isBoundarySide_triangleSide _)).injOn_faceCurve Fact.out) ε μ
  rw [faceCurve_cornerPath_zero, faceCurve_cornerPath_one] at h
  exact ⟨_, _, by norm_num, by norm_num, h,
    (triangle.isSidePoint_faceMap_sideAt () (0 + 1) (t := 1 / 2) (by norm_num)
      (by norm_num)).mem_edgeSet,
    (triangle.isSidePoint_faceMap_sideAt () 0 (t := 1 / 2) (by norm_num)
      (by norm_num)).mem_edgeSet⟩

/-- The upper piece is a vertical arc of the triangle from a point of the side `1`, at the
height `1`, to a point of the side `0`, at the height `1 / 2`. -/
theorem upperPiece_isVerticalArc (ε μ : ℤˣ) :
    ∃ p₁ p₂ : IdealRealization triangleSide × ℝ, p₁.2 = 1 ∧ p₂.2 = 1 / 2 ∧
      (upperPiece ε μ).IsVerticalArc p₁ p₂ ε μ ∧
      p₁.1 ∈ triangle.edgeSet (triangle.side () (0 + 1)) ∧
      p₂.1 ∈ triangle.edgeSet (triangle.side () 0) := by
  have h : (upperPiece ε μ).IsVerticalArc _ _ ε μ :=
    isVerticalArc_arcTangle_verticalBand (by norm_num) _
      ((isFaceArc_cornerPath (isBoundarySide_triangleSide _)
        (isBoundarySide_triangleSide _)).injOn_faceCurve Fact.out) ε μ
  rw [faceCurve_cornerPath_zero, faceCurve_cornerPath_one] at h
  exact ⟨_, _, by norm_num, by norm_num, h,
    (triangle.isSidePoint_faceMap_sideAt () (0 + 1) (t := 1 / 2) (by norm_num)
      (by norm_num)).mem_edgeSet,
    (triangle.isSidePoint_faceMap_sideAt () 0 (t := 1 / 2) (by norm_num)
      (by norm_num)).mem_edgeSet⟩

/-- The lower pieces with the two states at the diagonal are different stated tangles. -/
theorem lowerPiece_ne (ε : ℤˣ) : lowerPiece ε 1 ≠ lowerPiece ε (-1) := fun e => by
  have h : ∀ μ : ℤˣ, (lowerPiece ε μ).IsVerticalArc _ _ ε μ := fun μ =>
    isVerticalArc_arcTangle_verticalBand (by norm_num) _
      ((isFaceArc_cornerPath (isBoundarySide_triangleSide _)
        (isBoundarySide_triangleSide _)).injOn_faceCurve Fact.out) ε μ
  exact absurd (VerticalArcSanity.label_eq (h 1) (e ▸ h (-1))).2 (by decide)

/-- The upper pieces with the two states at the diagonal are different stated tangles. -/
theorem upperPiece_ne (ε : ℤˣ) : upperPiece ε 1 ≠ upperPiece ε (-1) := fun e => by
  have h : ∀ μ : ℤˣ, (upperPiece ε μ).IsVerticalArc _ _ ε μ := fun μ =>
    isVerticalArc_arcTangle_verticalBand (by norm_num) _
      ((isFaceArc_cornerPath (isBoundarySide_triangleSide _)
        (isBoundarySide_triangleSide _)).injOn_faceCurve Fact.out) ε μ
  exact absurd (VerticalArcSanity.label_eq (h 1) (e ▸ h (-1))).2 (by decide)

/-- **The lifts of the arc across the diagonal.**  When the square is cut into its two faces,
the arc across the diagonal has exactly two lifts, one for each state `μ` at the point where it
crosses the diagonal: its lower piece, with the states `ε₁` and `μ`, for the face `0`, and its
upper piece, with the states `ε₂` and `μ`, for the face `1`. -/
theorem isFaceLift_squareArc_iff (ε₁ ε₂ : ℤˣ)
    (K₀ : Fin 2 → StatedSurfaceTangle (𝓡∂ 2) (IdealRealization triangleSide)) :
    StatedTangle.IsFaceLift squareFace (squareArc ε₁ ε₂) K₀ ↔
      ∃ μ : ℤˣ, K₀ = ![lowerPiece ε₁ μ, upperPiece ε₂ μ] := by
  have key : StatedTangle.IsGluing squareCut.map₁ squareCut.map₂ (squareArc ε₁ ε₂)
      (K₀ 0) (K₀ 1) ↔ ∃ μ : ℤˣ, K₀ 0 = lowerPiece ε₁ μ ∧ K₀ 1 = upperPiece ε₂ μ :=
    isGluing_crossArc_iff (side₁ := triangleSide) (side₂ := triangleSide) (side := squareSide)
      (φ₁ := fun _ => 0) (φ₂ := fun _ => 1) (ψ₁ := ![0, 1, 2]) (ψ₂ := ![0, 3, 4]) (f₁ := ())
      (f₂ := ()) (k := 0) (l := 0) (by decide) (by decide) (by decide) (by decide)
      squareCut.boundaryGluing (by decide) isCrossing_square (isBoundarySide_triangleSide 0)
      (isBoundarySide_triangleSide 0) (by norm_num) _ _ _ ε₁ ε₂ (K₀ 0) (K₀ 1)
  constructor
  · rintro ⟨h1, h2, h3⟩
    obtain ⟨μ, e0, e1⟩ := key.1 ⟨squareCut.boundaryGluing, h1 0, h1 1, h2 0, h2 1,
      fun l p₁ p₂ hp hh => h3 0 1 l p₁ p₂ hp hh⟩
    refine ⟨μ, funext fun f => ?_⟩
    fin_cases f
    · exact e0
    · exact e1
  · rintro ⟨μ, rfl⟩
    obtain ⟨h0, h1, h2, h3, h4, h5⟩ := key.2 ⟨μ, rfl, rfl⟩
    have hj₁ : Function.Injective squareCut.map₁ := h0.1.injective
    have hj₂ : Function.Injective squareCut.map₂ := h0.2.1.injective
    refine ⟨fun f => ?_, fun f => ?_, fun f g l p q hpq hh => ?_⟩
    · fin_cases f
      · exact h1
      · exact h2
    · fin_cases f
      · exact h3
      · exact h4
    · fin_cases f <;> fin_cases g
      · rw [show p = q from Prod.ext (hj₁ hpq) hh]
      · exact h5 l p q hpq hh
      · exact (h5 l q p hpq.symm hh.symm).symm
      · rw [show p = q from Prod.ext (hj₂ hpq) hh]

/-- **The arc across the diagonal is vertically transverse to the diagonal**, the interior edge
of the square: it crosses the diagonal once, transversally, and its band is vertical. -/
theorem squareArc_isVerticallyTransverse (ε₁ ε₂ : ℤˣ) (e : Fin 5)
    (he : ¬ square.IsBoundaryEdge e) :
    (squareArc ε₁ ε₂).IsVerticallyTransverse (square.edgeSet e) := by
  obtain rfl : e = 0 := not_not.1 fun h => he ((GluingSanity.square_isBoundaryEdge_iff e).2 h)
  exact isVerticallyTransverse_arcTangle_crossCurve (side := squareSide) (by decide)
    isCrossing_square (by norm_num) (by norm_num) ε₁ ε₂

end Skein.SquareCut
