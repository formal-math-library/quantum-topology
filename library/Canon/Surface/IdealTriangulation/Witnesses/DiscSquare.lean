/-
The closed disc with four marked points on its boundary, cut into two ideal triangles.
-/
import Canon.Lemmas.Surface.DiscSquare
import Canon.Surface.IdealTriangulation.Vertex
import Canon.Surface.IdealTriangulation.Witnesses.Disc
import Canon.Surface.IdealTriangulation.Witnesses.Square

/-!
# The disc with four marked points on its boundary is a triangulated square

Mark the four points `(0, -1)`, `(1, 0)`, `(0, 1)` and `(-1, 0)` of the boundary circle of the
closed unit disc `Manifold.ClosedBall 2`.  The complement of the marked points is cut by the
vertical diameter into two ideal triangles: it is a square whose vertices are the marked points,
whose sides are the four arcs into which they cut the circle, and whose diagonal is the
diameter.  This file transports the triangulated unit square
`Surface.IdealTriangulation.square` to the disc and proves that its two triangles are smooth and
positively oriented.

A point `(u, v)` of the unit square first goes to the point `(a, b) = (u - v, u + v - 1)` of the
square inscribed in the circle, and then to `(a, b) / √(den a b)`, where
`den a b = a ^ 2 + b ^ 2 + 16 u (1 - u) v (1 - v)`.  The correction vanishes on the sides, which
therefore go to the circle.  The real analysis is in `Canon/Lemmas/Surface/DiscSquare.lean`.

## Main definitions and statements

* `Surface.MarkedSquare.squareHomeomorph`: the homeomorphism from the closed unit square onto
  the closed disc.
* `Surface.MarkedSquare.marks`, `Surface.MarkedSquare.opens`: the four marked points and their
  complement, as an open subset of the disc.
* `Surface.MarkedSquare.triangulation`: the ideal triangulation of `opens` by two triangles; the
  edge `0` is the diagonal and the edges `1, 2, 3, 4` are the boundary edges
  (`triangulation_isBoundaryEdge_iff`), and every ideal vertex is an end of a boundary edge
  (`triangulation_isBoundaryVertex`).
* `Surface.MarkedSquare.planeFace`, `contMDiffOn_planeFace`,
  `exists_basis_mfderivWithin_planeFace`: each face read in the plane is smooth up to its sides,
  and its differential sends the standard basis of the plane to a positive basis for the
  standard orientation of the disc.
* `Surface.MarkedSquare.flipTriangulation`: the same disc cut by the horizontal diameter, the
  image of `Surface.IdealTriangulation.squareFlip`; the four boundary edges keep their labels
  (`flipTriangulation_side`, `flipTriangulation_isBoundaryEdge_iff`), and its two faces are
  again smooth and positively oriented (`flipPlaneFace`, `contMDiffOn_flipPlaneFace`,
  `exists_basis_mfderivWithin_flipPlaneFace`).
-/

open scoped Manifold ContDiff Topology
open Manifold Module Set

noncomputable section

namespace Surface

namespace MarkedSquare

open DiscSquare IdealTriangulation
open MarkedDisc (norm_le_one_of_sq_add_sq_le disc_ext norm_sq_eq basePoint)

/-! ### The map from the closed square onto the closed disc -/

/-- The first coordinate of the point of the inscribed square over a point of the unit
square. -/
def sqA (p : unitInterval × unitInterval) : ℝ := (p.1 : ℝ) - p.2

/-- The second coordinate of the point of the inscribed square over a point of the unit
square. -/
def sqB (p : unitInterval × unitInterval) : ℝ := (p.1 : ℝ) + p.2 - 1

/-- The first diagonal coordinate of a point of the inscribed square. -/
theorem add_sq_le (p : unitInterval × unitInterval) : (sqA p + sqB p) ^ 2 ≤ 1 := by
  have h0 := p.1.2.1
  have h1 := p.1.2.2
  unfold sqA sqB
  nlinarith

/-- The second diagonal coordinate of a point of the inscribed square. -/
theorem sub_sq_le (p : unitInterval × unitInterval) : (sqA p - sqB p) ^ 2 ≤ 1 := by
  have h0 := p.2.2.1
  have h1 := p.2.2.2
  unfold sqA sqB
  nlinarith

/-- A point of the unit square over a vertex of the inscribed square is a corner. -/
theorem mem_squareCorners_of_sq_eq {p : unitInterval × unitInterval}
    (h1 : (sqA p + sqB p) ^ 2 = 1) (h2 : (sqA p - sqB p) ^ 2 = 1) : p ∈ squareCorners := by
  unfold sqA sqB at h1 h2
  have h3 : (p.1 : ℝ) * ((p.1 : ℝ) - 1) = 0 := by nlinarith
  have h4 : (p.2 : ℝ) * ((p.2 : ℝ) - 1) = 0 := by nlinarith
  refine ⟨?_, ?_⟩
  · rcases mul_eq_zero.1 h3 with h | h
    · exact Or.inl h
    · exact Or.inr (by linarith)
  · rcases mul_eq_zero.1 h4 with h | h
    · exact Or.inl h
    · exact Or.inr (by linarith)

/-- The map from the closed unit square onto the closed unit disc. -/
def toDisc (p : unitInterval × unitInterval) : ClosedBall 2 :=
  ClosedBall.mk !₂[discX (sqA p) (sqB p), discY (sqA p) (sqB p)]
    (norm_le_one_of_sq_add_sq_le (sq_add_sq_le (add_sq_le p) (sub_sq_le p)))

/-- The first coordinate of the image of a point of the square. -/
theorem toDisc_val_zero (p : unitInterval × unitInterval) :
    (toDisc p).val 0 = discX (sqA p) (sqB p) := rfl

/-- The second coordinate of the image of a point of the square. -/
theorem toDisc_val_one (p : unitInterval × unitInterval) :
    (toDisc p).val 1 = discY (sqA p) (sqB p) := rfl

/-- The point of the inscribed square over the quarter turn of a point of the unit square: first
coordinate. -/
theorem sqA_squareTurn (p : unitInterval × unitInterval) : sqA (squareTurn p) = -sqB p := by
  obtain ⟨h1, h2⟩ := squareTurn_coords p
  rw [sqA, sqB, h1, h2]
  ring

/-- The point of the inscribed square over the quarter turn of a point of the unit square:
second coordinate. -/
theorem sqB_squareTurn (p : unitInterval × unitInterval) : sqB (squareTurn p) = sqA p := by
  obtain ⟨h1, h2⟩ := squareTurn_coords p
  rw [sqA, sqB, h1, h2]
  ring

/-- The quarter turn of the unit square goes to the quarter turn `(x, y) ↦ (-y, x)` of the disc:
first coordinate. -/
theorem toDisc_squareTurn_val_zero (p : unitInterval × unitInterval) :
    (toDisc (squareTurn p)).val 0 = -(toDisc p).val 1 := by
  rw [toDisc_val_zero, toDisc_val_one, sqA_squareTurn, sqB_squareTurn, discX_neg_swap]

/-- The quarter turn of the unit square goes to the quarter turn `(x, y) ↦ (-y, x)` of the disc:
second coordinate. -/
theorem toDisc_squareTurn_val_one (p : unitInterval × unitInterval) :
    (toDisc (squareTurn p)).val 1 = (toDisc p).val 0 := by
  rw [toDisc_val_zero, toDisc_val_one, sqA_squareTurn, sqB_squareTurn, discY_neg_swap]

/-- The map from the closed square to the closed disc is continuous. -/
theorem continuous_toDisc : Continuous toDisc := by
  have h1 : Continuous fun p : unitInterval × unitInterval => (p.1 : ℝ) :=
    continuous_subtype_val.comp continuous_fst
  have h2 : Continuous fun p : unitInterval × unitInterval => (p.2 : ℝ) :=
    continuous_subtype_val.comp continuous_snd
  have hA : Continuous sqA := h1.sub h2
  have hB : Continuous sqB := (h1.add h2).sub continuous_const
  have hden : Continuous fun p : unitInterval × unitInterval => √(den (sqA p) (sqB p)) := by
    unfold den
    exact Real.continuous_sqrt.comp
      ((continuous_const.sub ((hA.pow 2).add (hB.pow 2))).add (((hA.pow 2).sub (hB.pow 2)).pow 2))
  have hne : ∀ p : unitInterval × unitInterval, √(den (sqA p) (sqB p)) ≠ 0 := fun p =>
    (Real.sqrt_pos.2 (den_pos (add_sq_le p) (sub_sq_le p))).ne'
  have h : Continuous fun p : unitInterval × unitInterval =>
      (![discX (sqA p) (sqB p), discY (sqA p) (sqB p)] : Fin 2 → ℝ) := by
    refine continuous_pi fun i => ?_
    fin_cases i
    · exact hA.div hden hne
    · exact hB.div hden hne
  exact Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp h) _

/-- The coordinates of a point of the closed disc have squares of sum at most one. -/
theorem sq_add_sq_val_le (y : ClosedBall 2) : y.val 0 ^ 2 + y.val 1 ^ 2 ≤ 1 := by
  rw [← norm_sq_eq]
  have h1 := y.norm_val_le
  have h0 := norm_nonneg y.val
  nlinarith

/-- The inverse map, from the closed disc onto the closed unit square. -/
def ofDisc (y : ClosedBall 2) : unitInterval × unitInterval :=
  (⟨(scale (y.val 0) (y.val 1) * y.val 0 + scale (y.val 0) (y.val 1) * y.val 1 + 1) / 2, by
      have h := abs_le.1 ((sq_le_one_iff_abs_le_one _).1 (scale_add_sq_le (sq_add_sq_val_le y)))
      constructor <;> linarith [h.1, h.2]⟩,
    ⟨(scale (y.val 0) (y.val 1) * y.val 1 - scale (y.val 0) (y.val 1) * y.val 0 + 1) / 2, by
      have h := abs_le.1 ((sq_le_one_iff_abs_le_one _).1 (scale_sub_sq_le (sq_add_sq_val_le y)))
      constructor <;> linarith [h.1, h.2]⟩)

/-- The point of the inscribed square over the image of a point of the disc: first
coordinate. -/
theorem sqA_ofDisc (y : ClosedBall 2) : sqA (ofDisc y) = scale (y.val 0) (y.val 1) * y.val 0 := by
  simp only [sqA, ofDisc]
  ring

/-- The point of the inscribed square over the image of a point of the disc: second
coordinate. -/
theorem sqB_ofDisc (y : ClosedBall 2) : sqB (ofDisc y) = scale (y.val 0) (y.val 1) * y.val 1 := by
  simp only [sqB, ofDisc]
  ring

/-- The closed unit square is homeomorphic to the closed unit disc. -/
def squareHomeomorph : unitInterval × unitInterval ≃ₜ ClosedBall 2 :=
  continuous_toDisc.homeoOfEquivCompactToT2
    (f := { toFun := toDisc
            invFun := ofDisc
            left_inv := fun p => by
              have hA := scale_mul_discX (add_sq_le p) (sub_sq_le p)
              have hB := scale_mul_discY (add_sq_le p) (sub_sq_le p)
              refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
              · change (scale ((toDisc p).val 0) ((toDisc p).val 1) * (toDisc p).val 0 +
                  scale ((toDisc p).val 0) ((toDisc p).val 1) * (toDisc p).val 1 + 1) / 2 = p.1
                rw [toDisc_val_zero, toDisc_val_one, hA, hB, sqA, sqB]
                ring
              · change (scale ((toDisc p).val 0) ((toDisc p).val 1) * (toDisc p).val 1 -
                  scale ((toDisc p).val 0) ((toDisc p).val 1) * (toDisc p).val 0 + 1) / 2 = p.2
                rw [toDisc_val_zero, toDisc_val_one, hA, hB, sqA, sqB]
                ring
            right_inv := fun y => by
              refine disc_ext ?_ ?_
              · rw [toDisc_val_zero, sqA_ofDisc, sqB_ofDisc, discX_scale (sq_add_sq_val_le y)]
              · rw [toDisc_val_one, sqA_ofDisc, sqB_ofDisc, discY_scale (sq_add_sq_val_le y)] })

/-- The homeomorphism from the closed square onto the closed disc is the map `toDisc`. -/
theorem squareHomeomorph_apply (p : unitInterval × unitInterval) :
    squareHomeomorph p = toDisc p :=
  rfl

/-- The norm of the image of a point of the closed square is one exactly on the four sides of
the square. -/
theorem norm_toDisc_eq_one_iff (p : unitInterval × unitInterval) :
    ‖(toDisc p).val‖ = 1 ↔ (sqA p + sqB p) ^ 2 = 1 ∨ (sqA p - sqB p) ^ 2 = 1 := by
  rw [← sq_add_sq_eq_one_iff (add_sq_le p) (sub_sq_le p), ← toDisc_val_zero, ← toDisc_val_one,
    ← norm_sq_eq]
  constructor
  · intro h
    rw [h]
    norm_num
  · intro h
    have h0 := norm_nonneg (toDisc p).val
    nlinarith

/-! ### The marked points -/

/-- The four marked points of the closed disc: the points `(0, -1)`, `(1, 0)`, `(0, 1)` and
`(-1, 0)` of the unit circle. -/
def marks : Set (ClosedBall 2) :=
  {y | (y.val 0 = 0 ∧ y.val 1 = -1) ∨ (y.val 0 = 1 ∧ y.val 1 = 0) ∨
    (y.val 0 = 0 ∧ y.val 1 = 1) ∨ (y.val 0 = -1 ∧ y.val 1 = 0)}

/-- The marked points have norm one. -/
theorem norm_eq_one_of_mem_marks {y : ClosedBall 2} (hy : y ∈ marks) : ‖y.val‖ = 1 := by
  have h : ‖y.val‖ ^ 2 = 1 := by
    rw [norm_sq_eq]
    rcases hy with ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> rw [h0, h1] <;> norm_num
  have h0 := norm_nonneg y.val
  nlinarith

/-- The marked points lie on the boundary circle. -/
theorem marks_subset_boundary : marks ⊆ (𝓡∂ 2).boundary (ClosedBall 2) := by
  intro y hy
  rw [ClosedBall.boundary_eq]
  exact norm_eq_one_of_mem_marks hy

/-- The set of marked points is closed. -/
theorem isClosed_marks : IsClosed marks := by
  have hc : ∀ i : Fin 2, Continuous fun y : ClosedBall 2 => y.val i := fun i =>
    (EuclideanSpace.proj i).continuous.comp ClosedBall.continuous_val
  have h : ∀ a b : ℝ, IsClosed {y : ClosedBall 2 | y.val 0 = a ∧ y.val 1 = b} := fun a b =>
    (isClosed_eq (hc 0) continuous_const).inter (isClosed_eq (hc 1) continuous_const)
  exact (h 0 (-1)).union ((h 1 0).union ((h 0 1).union (h (-1) 0)))

/-- The complement of the four marked points in the closed disc. -/
def opens : TopologicalSpace.Opens (ClosedBall 2) :=
  ⟨marksᶜ, isClosed_marks.isOpen_compl⟩

/-- The complement of `opens` consists of the four marked points. -/
theorem compl_opens : ((opens : Set (ClosedBall 2))ᶜ) = marks :=
  compl_compl _

/-- A point of the closed square goes to a marked point exactly when it is a corner. -/
theorem toDisc_mem_marks_iff (p : unitInterval × unitInterval) :
    toDisc p ∈ marks ↔ p ∈ squareCorners := by
  have hN := den_pos (add_sq_le p) (sub_sq_le p)
  have hs : √(den (sqA p) (sqB p)) ≠ 0 := (Real.sqrt_pos.2 hN).ne'
  constructor
  · intro h
    have h1 := (norm_toDisc_eq_one_iff p).1 (norm_eq_one_of_mem_marks h)
    have h2 : sqA p = 0 ∨ sqB p = 0 := by
      rcases h with ⟨h0, -⟩ | ⟨-, h0⟩ | ⟨h0, -⟩ | ⟨-, h0⟩
      · exact Or.inl ((div_eq_zero_iff.1 h0).resolve_right hs)
      · exact Or.inr ((div_eq_zero_iff.1 h0).resolve_right hs)
      · exact Or.inl ((div_eq_zero_iff.1 h0).resolve_right hs)
      · exact Or.inr ((div_eq_zero_iff.1 h0).resolve_right hs)
    have ha := add_sq_le p
    have hb := sub_sq_le p
    refine mem_squareCorners_of_sq_eq ?_ ?_
    · rcases h1 with h1 | h1
      · exact h1
      · rcases h2 with h2 | h2
        · rw [h2] at h1 ⊢
          nlinarith
        · rw [h2] at h1 ⊢
          nlinarith
    · rcases h1 with h1 | h1
      · rcases h2 with h2 | h2
        · rw [h2] at h1 ⊢
          nlinarith
        · rw [h2] at h1 ⊢
          nlinarith
      · exact h1
  · rintro ⟨h1 | h1, h2 | h2⟩
    · refine Or.inl ⟨?_, ?_⟩
      · rw [toDisc_val_zero, discX, sqA, h1, h2]
        norm_num
      · rw [toDisc_val_one, discY, den, sqA, sqB, h1, h2]
        norm_num
    · refine Or.inr (Or.inr (Or.inr ⟨?_, ?_⟩))
      · rw [toDisc_val_zero, discX, den, sqA, sqB, h1, h2]
        norm_num
      · rw [toDisc_val_one, discY, sqB, h1, h2]
        norm_num
    · refine Or.inr (Or.inl ⟨?_, ?_⟩)
      · rw [toDisc_val_zero, discX, den, sqA, sqB, h1, h2]
        norm_num
      · rw [toDisc_val_one, discY, sqB, h1, h2]
        norm_num
    · refine Or.inr (Or.inr (Or.inl ⟨?_, ?_⟩))
      · rw [toDisc_val_zero, discX, sqA, h1, h2]
        norm_num
      · rw [toDisc_val_one, discY, den, sqA, sqB, h1, h2]
        norm_num

/-! ### The triangulation by two ideal triangles -/

/-- The unit square without its corners is homeomorphic to the closed disc without its four
marked points. -/
def cornerHomeomorph : (squareCornersᶜ : Set (unitInterval × unitInterval)) ≃ₜ opens :=
  squareHomeomorph.subtype fun p => (toDisc_mem_marks_iff p).not.symm

/-- The closed disc with its four marked points, triangulated by two ideal triangles: the face
`0` has its vertices `0, 1, 2` at the marked points `(0, -1)`, `(1, 0)`, `(0, 1)` and the face
`1` at `(0, -1)`, `(0, 1)`, `(-1, 0)`.  The edge `0` is the vertical diameter, and the edges
`1, 2, 3, 4` are the arcs of the boundary circle from `(0, -1)` to `(1, 0)`, from `(1, 0)` to
`(0, 1)`, from `(0, 1)` to `(-1, 0)` and from `(-1, 0)` to `(0, -1)`. -/
def triangulation : Surface.IdealTriangulation opens (Fin 2) (Fin 5) :=
  square.congr cornerHomeomorph

/-- The sides of the two faces of the triangulated disc. -/
theorem triangulation_side : triangulation.side = squareSide :=
  rfl

/-- The face maps of the triangulated disc. -/
theorem triangulation_faceMap (f : Fin 2) (x : idealTriangle) :
    (triangulation.faceMap f x : ClosedBall 2) =
      toDisc (square.faceMap f x : unitInterval × unitInterval) :=
  rfl

/-- The point of the inscribed square over a point of the face `0`: first coordinate. -/
theorem sqA_faceMap_zero (x : idealTriangle) :
    sqA (square.faceMap 0 x : unitInterval × unitInterval) = (x : Fin 3 → ℝ) 1 := by
  obtain ⟨h1, h2, -, -⟩ := square_faceMap_coords x
  rw [sqA, h1, h2]
  ring

/-- The point of the inscribed square over a point of the face `0`: second coordinate. -/
theorem sqB_faceMap_zero (x : idealTriangle) :
    sqB (square.faceMap 0 x : unitInterval × unitInterval) =
      (x : Fin 3 → ℝ) 1 + 2 * (x : Fin 3 → ℝ) 2 - 1 := by
  obtain ⟨h1, h2, -, -⟩ := square_faceMap_coords x
  rw [sqB, h1, h2]
  ring

/-- The point of the inscribed square over a point of the face `1`: first coordinate. -/
theorem sqA_faceMap_one (x : idealTriangle) :
    sqA (square.faceMap 1 x : unitInterval × unitInterval) = -(x : Fin 3 → ℝ) 2 := by
  obtain ⟨-, -, h1, h2⟩ := square_faceMap_coords x
  rw [sqA, h1, h2]
  ring

/-- The point of the inscribed square over a point of the face `1`: second coordinate. -/
theorem sqB_faceMap_one (x : idealTriangle) :
    sqB (square.faceMap 1 x : unitInterval × unitInterval) =
      2 * (x : Fin 3 → ℝ) 1 + (x : Fin 3 → ℝ) 2 - 1 := by
  obtain ⟨-, -, h1, h2⟩ := square_faceMap_coords x
  rw [sqB, h1, h2]
  ring

/-- The four sides of the square are boundary edges of the triangulated disc, and the diagonal
is not. -/
theorem triangulation_isBoundaryEdge_iff (e : Fin 5) : triangulation.IsBoundaryEdge e ↔ e ≠ 0 := by
  have key : ∀ e : Fin 5, (∃! p : Fin 2 × Fin 3, squareSide p.1 p.2 = e) ↔ e ≠ 0 := by
    unfold ExistsUnique
    decide
  exact key e

/-- Every ideal vertex of the triangulated disc is an end of a boundary edge: the four marked
points lie on the boundary circle. -/
theorem triangulation_isBoundaryVertex (p : triangulation.Vertex) :
    triangulation.IsBoundaryVertex p := by
  refine Quot.inductionOn p fun q => ?_
  obtain ⟨f, k⟩ := q
  have hb : ∀ e : Fin 5, e ≠ 0 → triangulation.IsBoundaryEdge e := fun e he =>
    (triangulation_isBoundaryEdge_iff e).2 he
  fin_cases f <;> fin_cases k
  · exact ⟨0, 0, hb _ (by rw [triangulation_side]; decide), Or.inl rfl⟩
  · exact ⟨0, 1, hb _ (by rw [triangulation_side]; decide), Or.inl rfl⟩
  · exact ⟨0, 1, hb _ (by rw [triangulation_side]; decide), Or.inr rfl⟩
  · exact ⟨1, 2, hb _ (by rw [triangulation_side]; decide), Or.inr rfl⟩
  · exact ⟨1, 1, hb _ (by rw [triangulation_side]; decide), Or.inl rfl⟩
  · exact ⟨1, 2, hb _ (by rw [triangulation_side]; decide), Or.inl rfl⟩

/-! ### The two triangles are smooth and positively oriented -/

/-- The first coordinate of the point of the inscribed square over a point of the face `f`, as
an affine function of the plane coordinates of the triangle. -/
def chartA : Fin 2 → ℝ × ℝ × ℝ := ![(0, 1, 0), (0, 0, -1)]

/-- The second coordinate of the point of the inscribed square over a point of the face `f`, as
an affine function of the plane coordinates of the triangle. -/
def chartB : Fin 2 → ℝ × ℝ × ℝ := ![(-1, 1, 2), (-1, 2, 1)]

/-- The charts of the two faces preserve the orientation of the plane. -/
theorem chart_det_pos (f : Fin 2) :
    0 < (chartA f).2.1 * (chartB f).2.2 - (chartA f).2.2 * (chartB f).2.1 := by
  fin_cases f <;> norm_num [chartA, chartB]

/-- The first affine function of the chart of a face is the first coordinate of the point of
the inscribed square. -/
theorem aff_chartA (f : Fin 2) {p : EuclideanSpace ℝ (Fin 2)}
    (hp : planeToTriangle p ∈ idealTriangle) :
    aff (chartA f) p =
      sqA (square.faceMap f ⟨planeToTriangle p, hp⟩ : unitInterval × unitInterval) := by
  fin_cases f
  · rw [Fin.zero_eta, sqA_faceMap_zero]
    simp [aff, chartA, planeToTriangle]
  · rw [Fin.mk_one, sqA_faceMap_one]
    simp [aff, chartA, planeToTriangle]

/-- The second affine function of the chart of a face is the second coordinate of the point of
the inscribed square. -/
theorem aff_chartB (f : Fin 2) {p : EuclideanSpace ℝ (Fin 2)}
    (hp : planeToTriangle p ∈ idealTriangle) :
    aff (chartB f) p =
      sqB (square.faceMap f ⟨planeToTriangle p, hp⟩ : unitInterval × unitInterval) := by
  fin_cases f
  · rw [Fin.zero_eta, sqB_faceMap_zero]
    simp [aff, chartB, planeToTriangle]
    ring
  · rw [Fin.mk_one, sqB_faceMap_one]
    simp [aff, chartB, planeToTriangle]
    ring

/-- The denominator is positive at the points of the plane triangle. -/
theorem den_chart_pos (f : Fin 2) {p : EuclideanSpace ℝ (Fin 2)}
    (hp : planeToTriangle p ∈ idealTriangle) : 0 < den (aff (chartA f) p) (aff (chartB f) p) := by
  rw [aff_chartA f hp, aff_chartB f hp]
  exact den_pos (add_sq_le _) (sub_sq_le _)

open Classical in
/-- The face `f` of the triangulated disc, read in the plane through
`Surface.planeToTriangle`. -/
def planeFace (f : Fin 2) (p : EuclideanSpace ℝ (Fin 2)) : opens :=
  if h : planeToTriangle p ∈ idealTriangle then triangulation.faceMap f ⟨planeToTriangle p, h⟩
  else triangulation.faceMap f basePoint

/-- The face map read in the plane, at a point of the plane triangle minus its vertices. -/
theorem planeFace_of_mem (f : Fin 2) {p : EuclideanSpace ℝ (Fin 2)}
    (hp : planeToTriangle p ∈ idealTriangle) :
    planeFace f p = triangulation.faceMap f ⟨planeToTriangle p, hp⟩ :=
  dif_pos hp

/-- The point of the plane under a point of a face read in the plane. -/
theorem planeFace_val (f : Fin 2) {p : EuclideanSpace ℝ (Fin 2)}
    (hp : planeToTriangle p ∈ idealTriangle) :
    (planeFace f p : ClosedBall 2).val = planeMap (chartA f) (chartB f) p := by
  rw [planeFace, dif_pos hp, triangulation_faceMap, planeMap, aff_chartA f hp, aff_chartB f hp]
  rfl

/-- The inclusion of the disc without its marked points into the plane is smooth. -/
theorem contMDiff_opens_val :
    ContMDiff (𝓡∂ 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞
      (fun y : opens => (y : ClosedBall 2).val) :=
  ClosedBall.contMDiff_val.comp contMDiff_subtype_val

/-- The inclusion of the disc without its marked points into the plane preserves the standard
orientations. -/
theorem preserves_opens_val :
    ((ClosedBall.orientation 2).restrictOpens opens).Preserves (Orientation.euclidean 2)
      (fun y : opens => (y : ClosedBall 2).val) := by
  intro y
  exact (ClosedBall.preserves_val (y : ClosedBall 2)).comp
    ((ClosedBall.orientation 2).restrictOpens_preserves opens y)
    ((ClosedBall.contMDiff_val (y : ClosedBall 2)).mdifferentiableAt (by simp))
    ((contMDiff_subtype_val (n := 1) y).mdifferentiableAt one_ne_zero)

/-- A map from the plane to the disc without its marked points which, on the plane triangle
minus its vertices, is the map from the square to the disc read in an affine chart, is smooth
there, sides included. -/
theorem contMDiffOn_of_val_eq_planeMap {g : EuclideanSpace ℝ (Fin 2) → opens}
    {cA cB : ℝ × ℝ × ℝ}
    (hden : ∀ p, planeToTriangle p ∈ idealTriangle → 0 < den (aff cA p) (aff cB p))
    (hval : ∀ p, planeToTriangle p ∈ idealTriangle →
      (g p : ClosedBall 2).val = planeMap cA cB p) :
    ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡∂ 2) ∞ g
      (planeToTriangle ⁻¹' idealTriangle) := by
  intro p hp
  rw [← ContMDiffWithinAt.subtypeVal_comp_iff]
  refine ClosedBall.contMDiffWithinAt_of_val ?_
  have h1 : ContMDiffWithinAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞
      (planeMap cA cB) (planeToTriangle ⁻¹' idealTriangle) p :=
    (contDiffAt_planeMap (hden p hp)).contMDiffAt.contMDiffWithinAt
  refine h1.congr_of_eventuallyEq_of_mem ?_ hp
  filter_upwards [self_mem_nhdsWithin] with q hq
  exact hval q hq

/-- Let a map from the plane to the disc without its marked points be, on the plane triangle
minus its vertices, the map from the square to the disc read in an orientation preserving affine
chart.  At a point of the triangle which the chart sends to a point of the square other than its
four vertices, the differential of the map sends the standard basis of the plane to a basis of
the tangent space which defines the standard orientation of the disc. -/
theorem exists_basis_mfderivWithin_of_val_eq_planeMap {g : EuclideanSpace ℝ (Fin 2) → opens}
    {cA cB : ℝ × ℝ × ℝ} (hΔ : 0 < cA.2.1 * cB.2.2 - cA.2.2 * cB.2.1)
    (hden : ∀ p, planeToTriangle p ∈ idealTriangle → 0 < den (aff cA p) (aff cB p))
    (hval : ∀ p, planeToTriangle p ∈ idealTriangle →
      (g p : ClosedBall 2).val = planeMap cA cB p)
    {p : EuclideanSpace ℝ (Fin 2)} (hp : planeToTriangle p ∈ idealTriangle)
    (h1 : (aff cA p + aff cB p) ^ 2 ≤ 1) (h2 : (aff cA p - aff cB p) ^ 2 ≤ 1)
    (hne : ¬ ((aff cA p + aff cB p) ^ 2 = 1 ∧ (aff cA p - aff cB p) ^ 2 = 1)) :
    ∃ b : Basis (Fin 2) ℝ (TangentSpace (𝓡∂ 2) (g p)),
      (∀ i : Fin 2, b i = mfderivWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡∂ 2) g
        (planeToTriangle ⁻¹' idealTriangle) p (EuclideanSpace.single i (1 : ℝ))) ∧
      (b.reindex (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2)).symm)).orientation
        = ((ClosedBall.orientation 2).restrictOpens opens).toFun (g p) := by
  have hιd : MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
      (fun y : opens => (y : ClosedBall 2).val) (g p) :=
    (contMDiff_opens_val (g p)).mdifferentiableAt (by simp)
  have hfd : MDifferentiableWithinAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡∂ 2) g
      (planeToTriangle ⁻¹' idealTriangle) p :=
    (contMDiffOn_of_val_eq_planeMap hden hval p hp).mdifferentiableWithinAt (by simp)
  have huniq : UniqueMDiffWithinAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
      (planeToTriangle ⁻¹' idealTriangle) p :=
    uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.2 (uniqueDiffOn_planeTriangle p hp)
  have hchain := mfderiv_comp_mfderivWithin p hιd hfd huniq
  have hcomp : mfderivWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
      ((fun y : opens => (y : ClosedBall 2).val) ∘ g)
      (planeToTriangle ⁻¹' idealTriangle) p = fderiv ℝ (planeMap cA cB) p := by
    rw [mfderivWithin_eq_fderivWithin]
    have hdiff : DifferentiableAt ℝ (planeMap cA cB) p :=
      (contDiffAt_planeMap (hden p hp)).differentiableAt (by simp)
    rw [← hdiff.fderivWithin (uniqueDiffOn_planeTriangle p hp)]
    exact fderivWithin_congr (fun q hq => hval q hq) (hval p hp)
  obtain ⟨A, hA, hAo⟩ := preserves_opens_val (g p)
  have hdet : 0 < (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.det fun i =>
      fderiv ℝ (planeMap cA cB) p (EuclideanSpace.single i 1) :=
    det_fderiv_planeMap_pos hΔ h1 h2 hne
  have hAw : ∀ i : Fin 2, A (mfderivWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡∂ 2) g
      (planeToTriangle ⁻¹' idealTriangle) p (EuclideanSpace.single i (1 : ℝ))) =
      fderiv ℝ (planeMap cA cB) p (EuclideanSpace.single i 1) := by
    intro i
    rw [hA, ← hcomp, hchain]
    rfl
  let e : Basis (Fin 2) ℝ (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
      ((fun y : opens => (y : ClosedBall 2).val) (g p))) :=
    (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  refine exists_basis_orientation_eq_of_det_pos
    (V := TangentSpace (𝓡∂ 2) (g p))
    (W := TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
      ((fun y : opens => (y : ClosedBall 2).val) (g p)))
    (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2)) (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2))
    A.finrank_eq e A _ ?_ _ ?_
  · exact hAo.trans (Basis.orientation_reindex _ _).symm
  · exact lt_of_lt_of_eq hdet (congrArg e.det (funext fun i => (hAw i).symm))

/-- Each face of the triangulated disc, read in the plane, is smooth on the plane triangle minus
its vertices, sides included. -/
theorem contMDiffOn_planeFace (f : Fin 2) :
    ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡∂ 2) ∞ (planeFace f)
      (planeToTriangle ⁻¹' idealTriangle) :=
  contMDiffOn_of_val_eq_planeMap (fun _ hp => den_chart_pos f hp) fun _ hp => planeFace_val f hp

/-- At every point of the plane triangle minus its vertices, the differential of each face of
the triangulated disc, read in the plane, sends the standard basis of the plane to a basis of
the tangent space which defines the standard orientation of the disc: the two faces are immersed
and positively oriented. -/
theorem exists_basis_mfderivWithin_planeFace (f : Fin 2) {p : EuclideanSpace ℝ (Fin 2)}
    (hp : planeToTriangle p ∈ idealTriangle) :
    ∃ b : Basis (Fin 2) ℝ (TangentSpace (𝓡∂ 2) (planeFace f p)),
      (∀ i : Fin 2, b i = mfderivWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡∂ 2) (planeFace f)
        (planeToTriangle ⁻¹' idealTriangle) p (EuclideanSpace.single i (1 : ℝ))) ∧
      (b.reindex (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2)).symm)).orientation
        = ((ClosedBall.orientation 2).restrictOpens opens).toFun (planeFace f p) := by
  refine exists_basis_mfderivWithin_of_val_eq_planeMap (chart_det_pos f)
    (fun _ hq => den_chart_pos f hq) (fun _ hq => planeFace_val f hq) hp ?_ ?_ ?_
  · rw [aff_chartA f hp, aff_chartB f hp]
    exact add_sq_le _
  · rw [aff_chartA f hp, aff_chartB f hp]
    exact sub_sq_le _
  · rw [aff_chartA f hp, aff_chartB f hp]
    rintro ⟨h1, h2⟩
    exact (square.faceMap f ⟨planeToTriangle p, hp⟩).2 (mem_squareCorners_of_sq_eq h1 h2)

/-! ### The triangulation by the other diameter -/

/-- The closed disc with its four marked points, triangulated by the horizontal diameter: the
quarter turn of `triangulation`, with the four boundary edges keeping their labels.  The face
`0` has its vertices `0, 1, 2` at the marked points `(1, 0)`, `(0, 1)`, `(-1, 0)` and the face
`1` at `(1, 0)`, `(-1, 0)`, `(0, -1)`; the edge `0` is the horizontal diameter. -/
def flipTriangulation : Surface.IdealTriangulation opens (Fin 2) (Fin 5) :=
  squareFlip.congr cornerHomeomorph

/-- The sides of the two faces of the disc triangulated by the horizontal diameter. -/
theorem flipTriangulation_side : flipTriangulation.side = ![![2, 3, 0], ![0, 4, 1]] :=
  squareFlip_side

/-- The face maps of the disc triangulated by the horizontal diameter. -/
theorem flipTriangulation_faceMap (f : Fin 2) (x : idealTriangle) :
    (flipTriangulation.faceMap f x : ClosedBall 2) =
      toDisc (squareTurn (square.faceMap f x : unitInterval × unitInterval)) :=
  rfl

/-- The four arcs of the circle are the boundary edges of the disc triangulated by the
horizontal diameter, and the diameter is not. -/
theorem flipTriangulation_isBoundaryEdge_iff (e : Fin 5) :
    flipTriangulation.IsBoundaryEdge e ↔ e ≠ 0 := by
  have key : ∀ e : Fin 5,
      (∃! p : Fin 2 × Fin 3, (![![2, 3, 0], ![0, 4, 1]] : Fin 2 → Fin 3 → Fin 5) p.1 p.2 = e) ↔
        e ≠ 0 := by
    unfold ExistsUnique
    decide
  have h := key e
  rw [← flipTriangulation_side] at h
  exact h

/-- Every ideal vertex of the disc triangulated by the horizontal diameter is an end of a
boundary edge. -/
theorem flipTriangulation_isBoundaryVertex (p : flipTriangulation.Vertex) :
    flipTriangulation.IsBoundaryVertex p := by
  refine Quot.inductionOn p fun q => ?_
  obtain ⟨f, k⟩ := q
  have hb : ∀ e : Fin 5, e ≠ 0 → flipTriangulation.IsBoundaryEdge e := fun e he =>
    (flipTriangulation_isBoundaryEdge_iff e).2 he
  fin_cases f <;> fin_cases k
  · exact ⟨0, 0, hb _ (by rw [flipTriangulation_side]; decide), Or.inl rfl⟩
  · exact ⟨0, 1, hb _ (by rw [flipTriangulation_side]; decide), Or.inl rfl⟩
  · exact ⟨0, 1, hb _ (by rw [flipTriangulation_side]; decide), Or.inr rfl⟩
  · exact ⟨1, 2, hb _ (by rw [flipTriangulation_side]; decide), Or.inr rfl⟩
  · exact ⟨1, 1, hb _ (by rw [flipTriangulation_side]; decide), Or.inl rfl⟩
  · exact ⟨1, 2, hb _ (by rw [flipTriangulation_side]; decide), Or.inl rfl⟩

/-- The first coordinate of the point of the inscribed square over a point of the face `f` of
the disc triangulated by the horizontal diameter, as an affine function of the plane
coordinates of the triangle; the second coordinate is `chartA f`. -/
def flipChartA : Fin 2 → ℝ × ℝ × ℝ := ![(1, -1, -2), (1, -2, -1)]

/-- The charts of the two faces of the disc triangulated by the horizontal diameter preserve the
orientation of the plane. -/
theorem flipChart_det_pos (f : Fin 2) :
    0 < (flipChartA f).2.1 * (chartA f).2.2 - (flipChartA f).2.2 * (chartA f).2.1 := by
  fin_cases f <;> norm_num [flipChartA, chartA]

/-- The first affine function of the chart of a face is the first coordinate of the point of
the inscribed square. -/
theorem aff_flipChartA (f : Fin 2) {p : EuclideanSpace ℝ (Fin 2)}
    (hp : planeToTriangle p ∈ idealTriangle) :
    aff (flipChartA f) p = sqA (squareTurn
      (square.faceMap f ⟨planeToTriangle p, hp⟩ : unitInterval × unitInterval)) := by
  rw [sqA_squareTurn, ← aff_chartB f hp]
  fin_cases f <;> simp [aff, flipChartA, chartB] <;> ring

/-- The second affine function of the chart of a face is the second coordinate of the point of
the inscribed square. -/
theorem aff_chartA_squareTurn (f : Fin 2) {p : EuclideanSpace ℝ (Fin 2)}
    (hp : planeToTriangle p ∈ idealTriangle) :
    aff (chartA f) p = sqB (squareTurn
      (square.faceMap f ⟨planeToTriangle p, hp⟩ : unitInterval × unitInterval)) := by
  rw [sqB_squareTurn, aff_chartA f hp]

/-- The denominator is positive at the points of the plane triangle. -/
theorem den_flipChart_pos (f : Fin 2) {p : EuclideanSpace ℝ (Fin 2)}
    (hp : planeToTriangle p ∈ idealTriangle) :
    0 < den (aff (flipChartA f) p) (aff (chartA f) p) := by
  rw [aff_flipChartA f hp, aff_chartA_squareTurn f hp]
  exact den_pos (add_sq_le _) (sub_sq_le _)

open Classical in
/-- The face `f` of the disc triangulated by the horizontal diameter, read in the plane through
`Surface.planeToTriangle`. -/
def flipPlaneFace (f : Fin 2) (p : EuclideanSpace ℝ (Fin 2)) : opens :=
  if h : planeToTriangle p ∈ idealTriangle then
    flipTriangulation.faceMap f ⟨planeToTriangle p, h⟩
  else flipTriangulation.faceMap f basePoint

/-- The face map read in the plane, at a point of the plane triangle minus its vertices. -/
theorem flipPlaneFace_of_mem (f : Fin 2) {p : EuclideanSpace ℝ (Fin 2)}
    (hp : planeToTriangle p ∈ idealTriangle) :
    flipPlaneFace f p = flipTriangulation.faceMap f ⟨planeToTriangle p, hp⟩ :=
  dif_pos hp

/-- The point of the plane under a point of a face read in the plane. -/
theorem flipPlaneFace_val (f : Fin 2) {p : EuclideanSpace ℝ (Fin 2)}
    (hp : planeToTriangle p ∈ idealTriangle) :
    (flipPlaneFace f p : ClosedBall 2).val = planeMap (flipChartA f) (chartA f) p := by
  rw [flipPlaneFace, dif_pos hp, flipTriangulation_faceMap, planeMap, aff_flipChartA f hp,
    aff_chartA_squareTurn f hp]
  rfl

/-- Each face of the disc triangulated by the horizontal diameter, read in the plane, is smooth
on the plane triangle minus its vertices, sides included. -/
theorem contMDiffOn_flipPlaneFace (f : Fin 2) :
    ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡∂ 2) ∞ (flipPlaneFace f)
      (planeToTriangle ⁻¹' idealTriangle) :=
  contMDiffOn_of_val_eq_planeMap (fun _ hp => den_flipChart_pos f hp)
    fun _ hp => flipPlaneFace_val f hp

/-- The two faces of the disc triangulated by the horizontal diameter are immersed and
positively oriented: at every point of the plane triangle minus its vertices, the differential
of each face read in the plane sends the standard basis of the plane to a basis of the tangent
space which defines the standard orientation of the disc. -/
theorem exists_basis_mfderivWithin_flipPlaneFace (f : Fin 2) {p : EuclideanSpace ℝ (Fin 2)}
    (hp : planeToTriangle p ∈ idealTriangle) :
    ∃ b : Basis (Fin 2) ℝ (TangentSpace (𝓡∂ 2) (flipPlaneFace f p)),
      (∀ i : Fin 2, b i = mfderivWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡∂ 2) (flipPlaneFace f)
        (planeToTriangle ⁻¹' idealTriangle) p (EuclideanSpace.single i (1 : ℝ))) ∧
      (b.reindex (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2)).symm)).orientation
        = ((ClosedBall.orientation 2).restrictOpens opens).toFun (flipPlaneFace f p) := by
  refine exists_basis_mfderivWithin_of_val_eq_planeMap (flipChart_det_pos f)
    (fun _ hq => den_flipChart_pos f hq) (fun _ hq => flipPlaneFace_val f hq) hp ?_ ?_ ?_
  · rw [aff_flipChartA f hp, aff_chartA_squareTurn f hp]
    exact add_sq_le _
  · rw [aff_flipChartA f hp, aff_chartA_squareTurn f hp]
    exact sub_sq_le _
  · rw [aff_flipChartA f hp, aff_chartA_squareTurn f hp]
    rintro ⟨h1, h2⟩
    exact (squareTurn_mem_corners _).1 (square.faceMap f ⟨planeToTriangle p, hp⟩).2
      (mem_squareCorners_of_sq_eq h1 h2)

end MarkedSquare

end Surface
