import Canon.Published3.Knot.UnknotDisc
import Canon.Lemmas.Links3.Knot.StandardSeifertSurfaces

/-!
# Tests for the flat disc of the round unknot

* The points of the disc in coordinates, and its normal vectors.
* The disc with its normal field is an oriented Seifert surface of the round unknot, in the sense of
  `Knot.IsSeifertMatrix`, and a Seifert surface in the sense of `Knot.IsSeifertSurface`.
* With the opposite normal field the disc is not an oriented Seifert surface of the unknot.
* It has genus zero and one boundary circle.
-/

namespace Published3.UnknotDiscSanity

open Knot

/-- A point lies on the disc when it lies in the plane `z = 0`, at distance at most one from the
origin. -/
theorem mem_unknotDisc_iff (x : EuclideanSpace ℝ (Fin 3)) :
    x ∈ unknotDisc.1 ↔ x 2 = 0 ∧ x 0 ^ 2 + x 1 ^ 2 ≤ 1 :=
  Iff.rfl

/-- The normal vectors point up. -/
theorem unknotDisc_normal (x : EuclideanSpace ℝ (Fin 3)) : unknotDisc.2 x = !₂[0, 0, 1] := by
  ext i
  fin_cases i <;> simp [unknotDisc]

/-- The centre lies on the disc, the point above it at height `1/2` does not. -/
theorem zero_mem_unknotDisc :
    (0 : EuclideanSpace ℝ (Fin 3)) ∈ unknotDisc.1 ∧
      (!₂[0, 0, 1 / 2] : EuclideanSpace ℝ (Fin 3)) ∉ unknotDisc.1 := by
  simp [mem_unknotDisc_iff]

/-- The disc with its normal field is an oriented Seifert surface of the round unknot. -/
theorem isOrientedSurface_unknotDisc :
    IsSeifertMatrix.IsOrientedSurface unknot unknotDisc.1 unknotDisc.2 :=
  StandardSeifertSurfaces.isOrientedSurface_planeDisc

/-- The disc is a Seifert surface of the round unknot. -/
theorem isSeifertSurface_unknotDisc : IsSeifertSurface unknot unknotDisc.1 :=
  ⟨isOrientedSurface_unknotDisc.1, isOrientedSurface_unknotDisc.2.1,
    isOrientedSurface_unknotDisc.2.2.1⟩

/-- With the downward normal the disc is not an oriented Seifert surface of the round unknot: for
this normal its boundary runs the other way. -/
theorem not_isOrientedSurface_neg :
    ¬ IsSeifertMatrix.IsOrientedSurface unknot unknotDisc.1 (-unknotDisc.2) := by
  rintro ⟨-, -, -, -, -, h⟩
  have h1 := (h radialCurve _ radialCurve_mem_planeDisc hasDerivWithinAt_radialCurve).2 0 0
    (radialCurve_zero 0)
  have h2 : (-unknotDisc.2) (radialCurve 0) = EuclideanSpace.single 2 (-1) := by
    ext i
    fin_cases i <;> simp [unknotDisc]
  rw [h2, det_single_two_deriv_unknot] at h1
  simp at h1
  linarith

/-- The disc is a surface of genus zero with one boundary circle. -/
theorem isOfType_unknotDisc : Surface.IsOfType unknotDisc.1 0 1 0 :=
  planeDisc_isOfType

end Published3.UnknotDiscSanity
