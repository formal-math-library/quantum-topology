import Canon.Lemmas.Checks.CayleyMenger
import Canon.Published.SixJ.EdgeSums
import Canon.Published.SixJ.EuclideanTetrahedron

/-!
# Euclidean tetrahedra given by their edge lengths: values and first properties

The Cayley–Menger determinants of two, three and four points are the length, Heron's formula and
the volume; the regular and the rectangular tetrahedron are Euclidean, a square and a Minkowskian
tetrahedron with proper faces are not.
-/

namespace Published.SixJ.Sanity

open Tetrahedron

/-! ### The Cayley–Menger determinant -/

/-- Two points at the distance `2`. -/
theorem cayleyMengerMatrix_two_points :
    cayleyMengerMatrix !![(0 : ℤ), 2; 2, 0] = !![0, 1, 1; 1, 0, 4; 1, 4, 0] := by
  decide

/-- Two points at the distance `a` have the determinant `2 a²`. -/
theorem det_cayleyMengerMatrix_two {R : Type*} [CommRing R] (a : R) :
    (cayleyMengerMatrix !![0, a; a, 0]).det = 2 * a ^ 2 := by
  have h : cayleyMengerMatrix !![0, a; a, 0] = !![0, 1, 1; 1, 0, a ^ 2; 1, a ^ 2, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;> first | rfl | exact zero_pow two_ne_zero
  rw [h, Matrix.det_fin_three]
  simp
  ring

/-- **Heron's formula**: for a triangle with the sides `a`, `b`, `c` the determinant is
`-(a + b + c) (-a + b + c) (a - b + c) (a + b - c)`, that is `-16` times the square of the area. -/
theorem det_cayleyMengerMatrix_three {R : Type*} [CommRing R] (a b c : R) :
    (cayleyMengerMatrix !![0, a, b; a, 0, c; b, c, 0]).det =
      -((a + b + c) * (-a + b + c) * (a - b + c) * (a + b - c)) := by
  have h : cayleyMengerMatrix !![0, a, b; a, 0, c; b, c, 0] =
      !![0, 1, 1, 1; 1, 0, a ^ 2, b ^ 2; 1, a ^ 2, 0, c ^ 2; 1, b ^ 2, c ^ 2, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;> first | rfl | exact zero_pow two_ne_zero
  rw [h]
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]
  ring

/-- The entries of the matrix of a tetrahedron are the squared distances of its vertices. -/
theorem cayleyMengerDet_eq_det (l : Fin 6 → ℝ) :
    cayleyMengerDet l = (Checks.cayleyMenger l).det := by
  refine congrArg Matrix.det ?_
  ext i j
  fin_cases i <;> fin_cases j <;> first | rfl | exact zero_pow two_ne_zero

/-- **The Cayley–Menger formula**: the determinant is `288` times the square of the volume. -/
theorem cayleyMengerDet_eq_volume_sq (p : Fin 4 → EuclideanSpace ℝ (Fin 3)) :
    cayleyMengerDet (fun e => dist (p (edgeEnds e).1) (p (edgeEnds e).2)) =
      288 * euclideanVolume p ^ 2 := by
  rw [cayleyMengerDet_eq_det, Checks.det_cayleyMenger_eq_volume_sq]

/-- The determinant written out in the six squared lengths. -/
theorem cayleyMengerDet_eq {R : Type*} [CommRing R] (l : Fin 6 → R) :
    cayleyMengerDet l =
      2 * (l 0 ^ 2 * l 3 ^ 2 * (l 1 ^ 2 + l 4 ^ 2 + l 2 ^ 2 + l 5 ^ 2 - l 0 ^ 2 - l 3 ^ 2) +
        l 1 ^ 2 * l 4 ^ 2 * (l 0 ^ 2 + l 3 ^ 2 + l 2 ^ 2 + l 5 ^ 2 - l 1 ^ 2 - l 4 ^ 2) +
        l 2 ^ 2 * l 5 ^ 2 * (l 0 ^ 2 + l 3 ^ 2 + l 1 ^ 2 + l 4 ^ 2 - l 2 ^ 2 - l 5 ^ 2) -
        l 0 ^ 2 * l 1 ^ 2 * l 2 ^ 2 - l 0 ^ 2 * l 4 ^ 2 * l 5 ^ 2 - l 3 ^ 2 * l 1 ^ 2 * l 5 ^ 2 -
        l 3 ^ 2 * l 4 ^ 2 * l 2 ^ 2) := by
  have h : cayleyMengerMatrix !![0, l 2, l 1, l 3; l 2, 0, l 0, l 4; l 1, l 0, 0, l 5;
      l 3, l 4, l 5, 0] = !![0, 1, 1, 1, 1; 1, 0, l 2 ^ 2, l 1 ^ 2, l 3 ^ 2;
        1, l 2 ^ 2, 0, l 0 ^ 2, l 4 ^ 2; 1, l 1 ^ 2, l 0 ^ 2, 0, l 5 ^ 2;
        1, l 3 ^ 2, l 4 ^ 2, l 5 ^ 2, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;> first | rfl | exact zero_pow two_ne_zero
  rw [cayleyMengerDet, h]
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]
  ring

/-- The modified matrix of Taylor and Woodward, with the entries `-l² / 2`, has `-1 / 8` times the
determinant. -/
theorem det_modified_eq (l : Fin 6 → ℝ) :
    (!![0, 1, 1, 1, 1;
        1, 0, -l 2 ^ 2 / 2, -l 1 ^ 2 / 2, -l 3 ^ 2 / 2;
        1, -l 2 ^ 2 / 2, 0, -l 0 ^ 2 / 2, -l 4 ^ 2 / 2;
        1, -l 1 ^ 2 / 2, -l 0 ^ 2 / 2, 0, -l 5 ^ 2 / 2;
        1, -l 3 ^ 2 / 2, -l 4 ^ 2 / 2, -l 5 ^ 2 / 2, 0]).det = -cayleyMengerDet l / 8 := by
  rw [cayleyMengerDet_eq]
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]
  ring

/-- The regular tetrahedron with the edge length `a` has the determinant `4 a⁶`. -/
theorem cayleyMengerDet_regular {R : Type*} [CommRing R] (a : R) :
    cayleyMengerDet (fun _ => a) = 4 * a ^ 6 := by
  rw [cayleyMengerDet_eq]
  ring

/-- The corner of the box with the sides `44`, `117` and `240`, whose face diagonals `125`, `244`
and `267` are integers too: the determinant is `288` times the square of a sixth of the volume of
the box. -/
theorem cayleyMengerDet_box :
    cayleyMengerDet ![267, 244, 125, 44, 117, 240] = 288 * (44 * 117 * 240 / 6 : ℤ) ^ 2 := by
  rw [cayleyMengerDet_eq]
  simp

/-! ### Euclidean tetrahedra -/

/-- Lengths with a proper first face are those of a Euclidean tetrahedron exactly when the
Cayley–Menger determinant is positive. -/
theorem isEuclidean_iff {l : Fin 6 → ℝ} (hl : ∀ e, 0 ≤ l e) (h0 : l 0 < l 1 + l 2)
    (h1 : l 1 < l 2 + l 0) (h2 : l 2 < l 0 + l 1) :
    IsEuclidean l ↔ 0 < cayleyMengerDet l := by
  rw [cayleyMengerDet_eq_det]
  exact Checks.exists_volume_pos_iff hl h0 h1 h2

/-- Six equal positive lengths are those of a regular tetrahedron. -/
theorem isEuclidean_regular {a : ℝ} (ha : 0 < a) : IsEuclidean fun _ => a := by
  rw [isEuclidean_iff (fun _ => ha.le) (by linarith) (by linarith) (by linarith),
    cayleyMengerDet_regular]
  positivity

/-- The sides and diagonals of a rectangle with the sides `3` and `4` lie in a plane: they are not
the edge lengths of a Euclidean tetrahedron. -/
theorem not_isEuclidean_rectangle : ¬ IsEuclidean ![4, 5, 3, 4, 5, 3] := by
  have hl : ∀ e : Fin 6, 0 ≤ (![4, 5, 3, 4, 5, 3] : Fin 6 → ℝ) e := by
    simp [Fin.forall_fin_succ]
  rw [isEuclidean_iff hl (by simp; norm_num) (by simp; norm_num) (by simp; norm_num),
    cayleyMengerDet_eq]
  simp
  norm_num

/-- Proper faces do not suffice: the edges of length `11` are too short to reach a common point
over the triangle with the sides `20`. -/
theorem not_isEuclidean_of_proper_faces :
    (∀ a b, faceSum (![20, 20, 20, 11, 11, 11] : Fin 6 → ℝ) a <
      quadSum ![20, 20, 20, 11, 11, 11] b) ∧
      ¬ IsEuclidean ![20, 20, 20, 11, 11, 11] := by
  have hl : ∀ e : Fin 6, 0 ≤ (![20, 20, 20, 11, 11, 11] : Fin 6 → ℝ) e := by
    simp [Fin.forall_fin_succ]
  constructor
  · simp [Fin.forall_fin_succ, faceSum, quadSum]
    norm_num
  · rw [isEuclidean_iff hl (by simp) (by simp) (by simp), cayleyMengerDet_eq]
    simp
    norm_num

/-- The edges of a Euclidean tetrahedron have positive lengths. -/
theorem pos_of_isEuclidean {l : Fin 6 → ℝ} (h : IsEuclidean l) (e : Fin 6) : 0 < l e := by
  obtain ⟨p, hp, hv⟩ := h
  have hd := cayleyMengerDet_eq_volume_sq p
  refine lt_of_le_of_ne (hp e ▸ dist_nonneg) fun h0 => ?_
  rw [← hp e, eq_comm, dist_eq_zero] at h0
  suffices cayleyMengerDet (fun e => dist (p (edgeEnds e).1) (p (edgeEnds e).2)) = 0 by
    rw [this] at hd
    have := pow_pos hv 2
    linarith
  rw [cayleyMengerDet_eq]
  fin_cases e <;> simp [edgeEnds] at h0 ⊢ <;> simp [h0, dist_comm] <;> ring

end Published.SixJ.Sanity
