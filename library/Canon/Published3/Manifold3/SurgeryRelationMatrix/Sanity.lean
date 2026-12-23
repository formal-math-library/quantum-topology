/-
Tests for the relation matrix of a rational surgery.
-/
import Canon.Lemmas.Manifold3.RationalSurgeryHomology
import Canon.Lemmas.Manifold3.SlamDunk.Basic
import Canon.Published3.Manifold3.SurgeryRelationMatrix

/-!
# Tests for the relation matrix of a rational surgery

* The rows present the first homology of the surgered manifold, and the determinant gives its order.
* For integral coefficients it is the linking matrix of the framed link.
* Surgery on a knot with the coefficient `p / q` gives a manifold with `|p|` homology classes.
* The coefficient `1 / 0` kills the meridian of the component.
-/

namespace Published3.SurgeryRelationMatrixSanity

universe u

open scoped Manifold ContDiff
open Metric

variable {n : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}

/-- For a zero-framed tube the matrix is the one that the parallels of the tube give. -/
theorem eq_of_isZeroFramed (T : Knot.Tube L) (hT : T.IsZeroFramed) (p q : Fin n → ℤ) :
    surgeryRelationMatrix L p q = Manifold3.surgeryRelationMatrix T p q := by
  ext i j
  rw [Manifold3.surgeryRelationMatrix_apply]
  by_cases h : i = j
  · simp [surgeryRelationMatrix, Knot.Link.linkingMatrix, h,
      (T.isZeroFramed_iff_sphereLinkingNumber_corePair).1 hT]
  · simp [surgeryRelationMatrix, Knot.Link.linkingMatrix, h]

section Surgery

variable {T : Knot.Tube L} {p q : Fin n → ℤ} {M : Type u} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M}

/-- **First homology.**  The abelianised fundamental group of the surgered manifold is the quotient
of the free abelian group on the meridians by the rows of the relation matrix. -/
theorem homology (hT : T.IsZeroFramed)
    (hs : Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T p q o) (x : M) :
    Nonempty (Additive (Abelianization (FundamentalGroup M x)) ≃+
      (Fin n → ℤ) ⧸ Submodule.span ℤ (Set.range (surgeryRelationMatrix L p q))) := by
  rw [eq_of_isZeroFramed T hT]
  exact hs.nonempty_abelianization_addEquiv_quotient x

/-- **Order of the first homology.**  It is the absolute value of the determinant of the relation
matrix, where zero stands for an infinite group. -/
theorem homologyOrder (hT : T.IsZeroFramed)
    (hs : Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T p q o) :
    Manifold3.firstHomologyOrder M = (surgeryRelationMatrix L p q).det.natAbs := by
  rw [eq_of_isZeroFramed T hT]
  exact hs.firstHomologyOrder_eq_natAbs_det

end Surgery

/-- **Surgery on a knot** with the coefficient `p / q` gives a manifold whose first homology has
order `|p|`. -/
theorem homologyOrder_knot {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    {T : Knot.Tube K} {p q : Fin 1 → ℤ} {M : Type u} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {o : Manifold.Orientation (𝓡 3) M} (hT : T.IsZeroFramed)
    (hs : Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T p q o) :
    Manifold3.firstHomologyOrder M = (p 0).natAbs := by
  rw [homologyOrder hT hs, Matrix.det_fin_one]
  simp [surgeryRelationMatrix]

/-- **Integral surgery.**  For integral coefficients the relation matrix is the linking matrix. -/
theorem integral (L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) (f : Fin n → ℤ) :
    surgeryRelationMatrix L f 1 = L.linkingMatrix f := by
  ext i j
  simp [surgeryRelationMatrix, Knot.Link.linkingMatrix]

/-- **No surgery.**  A component with the coefficient `1 / 0` has the relation that its meridian is
null-homologous. -/
theorem row_of_infinite (L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
    (p q : Fin n → ℤ) (i : Fin n) (hp : p i = 1) (hq : q i = 0) :
    surgeryRelationMatrix L p q i = Pi.single i 1 := by
  ext j
  simp [surgeryRelationMatrix, Pi.single_apply, hp, hq, eq_comm]

/-- **Two components.**  If they have linking number `±1`, as in the Hopf link, then the determinant
is `p p' - q q'`. -/
theorem det_two (L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2) (p q : Fin 2 → ℤ)
    (h : L.sphereLinkingNumber 0 1 * L.sphereLinkingNumber 1 0 = 1) :
    (surgeryRelationMatrix L p q).det = p 0 * p 1 - q 0 * q 1 := by
  rw [Matrix.det_fin_two]
  simp only [surgeryRelationMatrix, Matrix.of_apply, if_true, zero_ne_one, one_ne_zero, if_false]
  linear_combination -q 0 * q 1 * h

end Published3.SurgeryRelationMatrixSanity
