import Canon.Lemmas.Links3.Hyperbolic.OctahedronExample
import Canon.Published3.Hyperbolic.TetrahedronNormal

/-!
# Tests of the unit normals of a truncated tetrahedron

* a unit normal has square `-1`, and it cuts out the same half-space and the same face as the given
  normal; it is the only positive multiple of the normal with this square;
* it points outward: from a point of the face it leads out of the half-space;
* two unit normals pair to the cosine of the dihedral angle of their faces;
* the values for the regular ideal octahedron, and the dihedral angles `0` they give.
-/

noncomputable section

open Real UpperHalfSpace

namespace Published3.TetrahedronNormalSanity

variable (T : TruncatedTetrahedron) (i j : Fin 4)

theorem minkowskiPairing_smul (a b : ℝ) (x y : Fin 4 → ℝ) :
    minkowskiPairing (a • x) (b • y) = a * b * minkowskiPairing x y := by
  simp [minkowskiPairing]
  ring

/-- The square of a unit normal is `-1`. -/
theorem faceUnitNormal_self :
    minkowskiPairing (faceUnitNormal T i) (faceUnitNormal T i) = -1 := by
  have h := T.normal_spacelike i
  rw [faceUnitNormal, minkowskiPairing_smul, ← mul_inv, Real.mul_self_sqrt (by linarith), inv_neg,
    neg_mul, inv_mul_cancel₀ h.ne]

/-- A unit normal has the half-space of the given normal. -/
theorem faceUnitNormal_nonneg_iff (p : Fin 4 → ℝ) :
    0 ≤ minkowskiPairing p (faceUnitNormal T i) ↔ 0 ≤ minkowskiPairing p (T.normal i) := by
  have e := minkowskiPairing_smul 1 (√(-minkowskiPairing (T.normal i) (T.normal i)))⁻¹ p
    (T.normal i)
  rw [one_smul, one_mul] at e
  rw [faceUnitNormal, e, mul_nonneg_iff_of_pos_left
    (inv_pos.2 (Real.sqrt_pos.2 (by linarith [T.normal_spacelike i])))]

/-- A unit normal points outward: from a point orthogonal to it, it leads out of the half-space of
the tetrahedron. -/
theorem faceUnitNormal_outward {x : Fin 4 → ℝ} {c : ℝ} (hc : 0 < c)
    (hx : minkowskiPairing x (faceUnitNormal T i) = 0) :
    ¬ 0 ≤ minkowskiPairing (x + c • faceUnitNormal T i) (T.normal i) := by
  have h := faceUnitNormal_self T i
  rw [← faceUnitNormal_nonneg_iff, not_le]
  have e : minkowskiPairing (x + c • faceUnitNormal T i) (faceUnitNormal T i) =
      minkowskiPairing x (faceUnitNormal T i) +
        c * minkowskiPairing (faceUnitNormal T i) (faceUnitNormal T i) := by
    simp [minkowskiPairing]
    ring
  rw [e, hx, h]
  linarith

/-- A point of the tetrahedron lies on the face `i` if it is orthogonal to its unit normal. -/
theorem mem_face_iff (p : UpperHalfSpace) :
    p ∈ T.face i ↔ p ∈ T.toSet ∧ minkowskiPairing (toMinkowski p) (faceUnitNormal T i) = 0 := by
  have h : (√(-minkowskiPairing (T.normal i) (T.normal i)))⁻¹ ≠ 0 :=
    (inv_pos.2 (Real.sqrt_pos.2 (by linarith [T.normal_spacelike i]))).ne'
  have e := minkowskiPairing_smul 1 (√(-minkowskiPairing (T.normal i) (T.normal i)))⁻¹
    (toMinkowski p) (T.normal i)
  rw [one_smul, one_mul] at e
  rw [faceUnitNormal, e, mul_eq_zero_iff_left h]
  rfl

/-- It is the only positive multiple of the given normal with square `-1`. -/
theorem eq_faceUnitNormal {c : ℝ} (hc : 0 < c)
    (h : minkowskiPairing (c • T.normal i) (c • T.normal i) = -1) :
    c • T.normal i = faceUnitNormal T i := by
  rw [minkowskiPairing_smul] at h
  have e : -minkowskiPairing (T.normal i) (T.normal i) = (c⁻¹) ^ 2 := by
    field_simp
    linarith
  rw [faceUnitNormal, e, Real.sqrt_sq (by positivity), inv_inv]

/-- The dihedral angle of two faces is the angle between their unit normals. -/
theorem dihedralAngle_eq :
    T.dihedralAngle i j =
      arccos (minkowskiPairing (faceUnitNormal T i) (faceUnitNormal T j)) := by
  have hi := T.normal_spacelike i
  have hj := T.normal_spacelike j
  rw [TruncatedTetrahedron.dihedralAngle, faceUnitNormal, faceUnitNormal, minkowskiPairing_smul,
    ← neg_mul_neg, Real.sqrt_mul (by linarith), ← mul_inv, div_eq_inv_mul]

/-- The first unit normal of the regular ideal octahedron. -/
theorem faceUnitNormal_octahedron_zero :
    faceUnitNormal octahedronExample 0 = ![1 / √2, 1 / √2, 1 / √2, 1 / √2] := by
  have : -minkowskiPairing (octahedronExample.normal 0) (octahedronExample.normal 0) = 2 := by
    simp [minkowskiPairing, octahedronExample, octahedronNormal]
    norm_num
  rw [faceUnitNormal, this]
  ext k
  fin_cases k <;> simp [octahedronExample, octahedronNormal]

/-- The second unit normal of the regular ideal octahedron. -/
theorem faceUnitNormal_octahedron_one :
    faceUnitNormal octahedronExample 1 = ![1 / √2, 1 / √2, -(1 / √2), -(1 / √2)] := by
  have : -minkowskiPairing (octahedronExample.normal 1) (octahedronExample.normal 1) = 2 := by
    simp [minkowskiPairing, octahedronExample, octahedronNormal]
    norm_num
  rw [faceUnitNormal, this]
  ext k
  fin_cases k <;> simp [octahedronExample, octahedronNormal]

/-- These two faces are tangent at infinity: their unit normals pair to `1`, so that the dihedral
angle is `0`. -/
theorem pairing_octahedron :
    minkowskiPairing (faceUnitNormal octahedronExample 0)
      (faceUnitNormal octahedronExample 1) = 1 := by
  rw [faceUnitNormal_octahedron_zero, faceUnitNormal_octahedron_one]
  simp [minkowskiPairing]
  rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]
  norm_num

/-- The given normal of this tetrahedron is not a unit normal. -/
theorem normal_ne : octahedronExample.normal 0 ≠ faceUnitNormal octahedronExample 0 := fun h => by
  have h1 := faceUnitNormal_self octahedronExample 0
  rw [← h] at h1
  simp [minkowskiPairing, octahedronExample, octahedronNormal] at h1

end Published3.TetrahedronNormalSanity

end
