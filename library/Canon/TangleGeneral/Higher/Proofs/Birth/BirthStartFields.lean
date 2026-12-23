import Canon.TangleGeneral.Higher.Proofs.Birth.BirthSlopeAt
import Canon.TangleGeneral.Higher.Proofs.Birth.StartFields

/-!
# The start fields at the frame of a birth

The plane map of allowed data at a birth is a projection orthogonal for the product which keeps the
rows.  Where the sizes of a zoom times the factors of the weights are one number, the slopes of
matrices in the scaled coordinates are this number times the timed rows of the matrices, restricted
by the scaled plane map and divided by the factors.  So the fields at a zoomed end start moves of
framings for these rows.

## Main results

* `TangleGeneral.Higher.BirthPoint.IsAllowed.planeMap_orth`, `rowsRead_planeMap`: **the plane map
  is orthogonal and keeps the rows.**
* `TangleGeneral.Higher.birthFrame_planeMap_spec`: as the start fields of the frame ask.
* `TangleGeneral.Higher.birthSlopeAt_mul_scaledRead`: **the slopes in the scaled coordinates.**
-/

open Matrix Set HigherBord
open TangleGeneral.Generation.OpenCurve (simplexPoint)
open scoped ContDiff

noncomputable section

-- The model forms are valued in spaces of matrices, as in the file of the path.
set_option maxSynthPendingDepth 3

namespace TangleGeneral.Higher

variable {k n i l : ℕ}

/-- The matrix of the coordinates orthonormal for a product. -/
theorem toMatrix'_orthoRead {d : ℕ} (G : Matrix (Fin d) (Fin d) ℝ) :
    LinearMap.toMatrix' (orthoRead G).toLinearMap = (orthoBasis G)ᵀ * G :=
  Matrix.ext_iff_mulVec.2 fun y ↦ by
    rw [LinearMap.toMatrix'_mulVec]
    rfl

/-- Its square is the product. -/
theorem transpose_orthoRead_mul_self {d : ℕ} {G : Matrix (Fin d) (Fin d) ℝ} (hG : G.PosDef) :
    ((orthoBasis G)ᵀ * G)ᵀ * ((orthoBasis G)ᵀ * G) = G := by
  have hO : orthoBasis G * ((orthoBasis G)ᵀ * G) = 1 :=
    mul_eq_one_comm.1 (transpose_orthoBasis_mul_mul hG)
  have hs : Gᵀ = G := by simpa [conjTranspose_eq_transpose_of_trivial] using hG.1.eq
  rw [transpose_mul, transpose_transpose, hs, Matrix.mul_assoc, hO, Matrix.mul_one]

namespace BirthPoint.IsAllowed

variable {D : BirthPoint k n} {ax : Fin (k + n)} {hi : i + 1 ≤ n} (h : D.IsAllowed ax hi)
include h

/-- The plane map is a projection. -/
theorem planeMap_idem : D.planeMap hi * D.planeMap hi = D.planeMap hi := by
  refine Matrix.ext_iff_mulVec.2 fun y ↦ ?_
  rw [← mulVec_mulVec]
  refine planeMap_mulVec_of_plane ?_
  rw [mulVec_mulVec, BirthPoint.planeMap, obliquePlane]
  simp only [Matrix.mul_add, ← Matrix.mul_assoc, h.idem]

/-- **It is orthogonal for the product.** -/
theorem planeMap_orth :
    (D.planeMap hi)ᵀ * D.product ax hi = D.product ax hi * D.planeMap hi := by
  set P := D.planeMap hi with hP
  set S := slopeLift ax D.slope
  have hG : D.mark.2.1.1ᵀ = D.mark.2.1.1 := by
    simpa [conjTranspose_eq_transpose_of_trivial] using D.mark.2.1.2.1.eq
  have h1 : (1 - P) * P = 0 := by rw [Matrix.sub_mul, Matrix.one_mul, h.planeMap_idem, sub_self]
  have e : D.product ax hi * P = (S * P)ᵀ * D.mark.2.1.1 * (S * P) := by
    rw [BirthPoint.product, ← hP, Matrix.add_mul, Matrix.mul_assoc _ (1 - P), h1, Matrix.mul_zero,
      add_zero, Matrix.mul_assoc _ (S * P), Matrix.mul_assoc S, h.planeMap_idem]
  have hs : (D.product ax hi)ᵀ = D.product ax hi := by
    simpa [conjTranspose_eq_transpose_of_trivial] using h.posDef.1.eq
  have e' := congrArg transpose e
  rw [transpose_mul, hs] at e'
  rw [e', e]
  simp only [transpose_mul, transpose_transpose, hG, Matrix.mul_assoc]

/-- **It keeps the rows.** -/
theorem rowsRead_planeMap :
    D.rowsRead ax hi * ((orthoBasis (D.product ax hi))ᵀ * D.product ax hi) * D.planeMap hi =
      D.rowsRead ax hi * ((orthoBasis (D.product ax hi))ᵀ * D.product ax hi) := by
  set G := D.product ax hi
  set O := orthoBasis G
  have hfix : D.planeMap hi * (O * (D.rowsRead ax hi)ᵀ) = O * (D.rowsRead ax hi)ᵀ :=
    Matrix.ext_iff_mulVec.2 fun c ↦ by
      rw [← mulVec_mulVec, ← mulVec_mulVec]
      exact planeMap_mulVec_of_plane (h.plane_rows c)
  have hs : Gᵀ = G := by simpa [conjTranspose_eq_transpose_of_trivial] using h.posDef.1.eq
  refine transpose_injective ?_
  simp only [transpose_mul, transpose_transpose, hs, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (D.planeMap hi)ᵀ, h.planeMap_orth, Matrix.mul_assoc, hfix]

end BirthPoint.IsAllowed

section Family

variable {ι : Type*} [Fintype ι] {ax : Fin (k + n)} {hi : i + 1 ≤ n}
  {D : ExtSimplex l → BirthPoint k n} {g : ι → Matrix (Fin (k + n)) (Fin (k + n)) ℝ}
  {c : (Fin (l + 1) → ℝ) → Fin (k + n) → ℝ} {μ : ℝ × (Fin (l + 1) → ℝ) → ℝ}
  {a : (Fin (l + 1) → ℝ) → Fin (k + (n + 1)) → ℝ}

/-- **The slopes in the scaled coordinates** are multiples of the timed rows of the matrices,
restricted by the scaled plane map and divided by the factors, where the sizes times the factors
are one number. -/
theorem birthSlopeAt_mul_scaledRead {u : Fin (l + 1) → ℝ}
    (h : (D (simplexPoint u)).IsAllowed ax hi) (hpos : ∀ r, 0 < a u r) {m : ℝ}
    (hr : ∀ r : Fin (k + n),
      Real.exp ((D (simplexPoint u)).mark.2.2 r.castSucc / 2) * a u r.castSucc = m) (b : ι) :
    birthSlopeAt ax hi D g u b *
        (birthFrame ax hi D (birthSlopeAt ax hi D g) c μ).scaledRead a u =
      m • (diagonal ((D (simplexPoint u)).factor hi)⁻¹ *
        ((timedSelection hi : Matrix (Fin (i + 1)) (Fin (k + n)) ℝ) * g b) *
        StraightFrame.startProjection a (fun u ↦ (D (simplexPoint u)).planeMap hi) u) := by
  set P := D (simplexPoint u)
  set A : Matrix (Fin (k + n)) (Fin (k + n)) ℝ := diagonal fun r ↦ a u r.castSucc
  set A' : Matrix (Fin (k + n)) (Fin (k + n)) ℝ :=
    diagonal (fun r : Fin (k + n) ↦ a u r.castSucc)⁻¹
  have hA : A * A' = 1 := diagonal_mul_diagonal_inv fun r ↦ hpos _
  have hO : orthoBasis (P.product ax hi) *
      ((orthoBasis (P.product ax hi))ᵀ * P.product ax hi) = 1 :=
    mul_eq_one_comm.1 (transpose_orthoBasis_mul_mul h.posDef)
  have hw : (diagonal fun r : Fin (k + n) ↦ Real.exp (P.mark.2.2 r.castSucc / 2)) * A = m • 1 := by
    rw [diagonal_mul_diagonal, smul_one_eq_diagonal]
    exact congrArg diagonal (funext hr)
  have hread : (birthFrame ax hi D (birthSlopeAt ax hi D g) c μ).scaledRead a u =
      (orthoBasis (P.product ax hi))ᵀ * P.product ax hi * A := by
    rw [StraightFrame.scaledRead_eq, ← toMatrix'_orthoRead]
    rfl
  calc birthSlopeAt ax hi D g u b *
        (birthFrame ax hi D (birthSlopeAt ax hi D g) c μ).scaledRead a u
      = diagonal (P.factor hi)⁻¹ *
          ((timedSelection hi : Matrix (Fin (i + 1)) (Fin (k + n)) ℝ) * g b *
          (diagonal fun r : Fin (k + n) ↦ Real.exp (P.mark.2.2 r.castSucc / 2))) * P.planeMap hi *
          (orthoBasis (P.product ax hi) *
            ((orthoBasis (P.product ax hi))ᵀ * P.product ax hi)) * A := by
        rw [hread]
        simp only [birthSlopeAt, BirthPoint.slopeAt, BirthPoint.weightedSlope, P, Matrix.mul_assoc]
    _ = diagonal (P.factor hi)⁻¹ *
          ((timedSelection hi : Matrix (Fin (i + 1)) (Fin (k + n)) ℝ) * g b) *
          ((diagonal fun r : Fin (k + n) ↦ Real.exp (P.mark.2.2 r.castSucc / 2)) * A) *
          (A' * P.planeMap hi * A) := by
        rw [hO, Matrix.mul_one]
        simp only [Matrix.mul_assoc, ← Matrix.mul_assoc A A', hA, Matrix.one_mul]
    _ = _ := by
        rw [hw, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]
        rfl

/-- **The plane maps are projections as the start fields of the frame ask.** -/
theorem birthFrame_planeMap_spec {u : Fin (l + 1) → ℝ}
    (h : (D (simplexPoint u)).IsAllowed ax hi) :
    let F := birthFrame ax hi D (birthSlopeAt ax hi D g) c μ
    let A := LinearMap.toMatrix' (F.read u).toLinearMap
    let P := (D (simplexPoint u)).planeMap hi
    P * P = P ∧ Pᵀ * (Aᵀ * A) = Aᵀ * A * P ∧ F.rows u * A * P = F.rows u * A := by
  intro F A P
  have e : A = (orthoBasis ((D (simplexPoint u)).product ax hi))ᵀ *
      (D (simplexPoint u)).product ax hi := toMatrix'_orthoRead _
  rw [e, transpose_orthoRead_mul_self h.posDef]
  exact ⟨h.planeMap_idem, h.planeMap_orth, h.rowsRead_planeMap⟩

end Family

end TangleGeneral.Higher

end
