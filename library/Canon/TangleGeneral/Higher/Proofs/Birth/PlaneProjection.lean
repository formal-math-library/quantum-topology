import Canon.TangleGeneral.Continuous.Proofs.Path
import Canon.TangleGeneral.Higher.Proofs.Birth.BlendMark
import Canon.TangleGeneral.Higher.Proofs.Birth.SheetShear
import Canon.TangleGeneral.Higher.Proofs.Cap.Turns
import Canon.TangleGeneral.Higher.Proofs.Cover.Twist.Marks

/-!
# Projections onto tangent planes orthogonal for inner products

The matrix of the orthogonal projection onto a tangent plane is that of the complement of the
projection onto its normal plane.  Any inner product then gives another projection onto the same
plane, with the orthogonal complement for this product, which moves continuously with both.  Where
the vertical is not tangent the horizontal coordinates are injective on the plane, so inner
products of these are inner products on it.

## Main definitions

* `TangleGeneral.Higher.tangentMatrix Q`: the matrix of the tangent vectors.
* `TangleGeneral.Higher.splitProjection E q`: **the projection orthogonal for a product.**

## Main results

* `TangleGeneral.Higher.splitProjection_mulVec_eq_iff`: it fixes the plane alone.
* `TangleGeneral.Higher.weightedDot_splitProjection`: **its kernel is orthogonal to the plane.**
* `TangleGeneral.Higher.horizontal_ne_zero`: the horizontal coordinates of tangent vectors.
-/

open Matrix HigherBord HigherTangle
open TangleGeneral.Continuous (Plane)
open scoped Matrix

attribute [local instance] RealGrassmannian.topology

noncomputable section

namespace TangleGeneral.Higher

variable {k n m : ℕ}

/-- **The matrix of the orthogonal projection onto the tangent vectors** of a plane. -/
def tangentMatrix (Q : Plane k n) : Matrix (Fin (k + n)) (Fin (k + n)) ℝ :=
  timesMatrix (1 - Q.1)

/-- It is idempotent. -/
theorem tangentMatrix_mul_self (Q : Plane k n) :
    tangentMatrix Q * tangentMatrix Q = tangentMatrix Q := by
  rw [tangentMatrix, ← timesMatrix_mul, Q.2.1.isIdempotentElem.one_sub.eq]

/-- It is symmetric. -/
theorem isSymm_tangentMatrix (Q : Plane k n) : (tangentMatrix Q).IsSymm := by
  refine Matrix.ext fun a b ↦ ?_
  have h := (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.1
    (Q.2.1.one_sub.isSelfAdjoint)) (EuclideanSpace.single (Sum.inr a) (1 : ℝ))
      (EuclideanSpace.single (Sum.inr b) (1 : ℝ))
  simp only [EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_right, map_one,
    ContinuousLinearMap.coe_coe, one_mul, RCLike.conj_to_real] at h
  exact h

/-- It moves continuously with the plane. -/
theorem continuous_tangentMatrix : Continuous (tangentMatrix (k := k) (n := n)) :=
  continuous_timesMatrix.comp (continuous_const.sub continuous_subtype_val)

/-- It fixes the tangent vectors. -/
theorem tangentMatrix_mulVec_of_apply_eq_zero {Q : Plane k n} {u : Fin (k + n) → ℝ}
    (h : Q.1 (euclidVectorL (k + n) u) = 0) : tangentMatrix Q *ᵥ u = u :=
  funext fun a ↦ by
    have e := apply_eq_timesMatrix_mulVec (1 - Q.1) (euclidVectorL (k + n) u) a
    simpa [tangentMatrix, h] using e.symm

/-- It fixes only them. -/
theorem apply_eq_zero_of_tangentMatrix_mulVec {Q : Plane k n} {u : Fin (k + n) → ℝ}
    (h : tangentMatrix Q *ᵥ u = u) : Q.1 (euclidVectorL (k + n) u) = 0 := by
  ext (b | a)
  · exact b.elim0
  · have e := apply_eq_timesMatrix_mulVec (1 - Q.1) (euclidVectorL (k + n) u) a
    change _ = (tangentMatrix Q *ᵥ u) a at e
    rw [h] at e
    simpa [euclidVectorL] using e

variable {E : Matrix (Fin m) (Fin m) ℝ} {q : InnerProduct m}

/-- The product on the plane and the standard one on its complement. -/
def planeGram (E : Matrix (Fin m) (Fin m) ℝ) (q : InnerProduct m) : Matrix (Fin m) (Fin m) ℝ :=
  E * q.1 * E + (1 - E)

/-- It is an inner product. -/
theorem posDef_planeGram (hE : E * E = E) (hs : E.IsSymm) (q : InnerProduct m) :
    (planeGram E q).PosDef := by
  have h := posDef_replaceForm (P := E) (G := q.1)
    (by simpa [Matrix.IsSymm, Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial] using
      q.2.isHermitian)
    (fun u hu ↦ by simpa using q.2.dotProduct_mulVec_pos hu) ⟨1, Matrix.PosDef.one⟩
  have e : (1 - E) * (1 - E) = 1 - E := by
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, Matrix.one_mul, hE, sub_self, sub_zero]
  simpa [planeGram, hs.eq, Matrix.mul_one, e] using h

/-- It commutes with the projection. -/
theorem mul_planeGram (hE : E * E = E) (q : InnerProduct m) :
    E * planeGram E q = E * q.1 * E ∧ planeGram E q * E = E * q.1 * E := by
  simp only [planeGram, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.mul_one, Matrix.one_mul, hE, sub_self, add_zero, ← Matrix.mul_assoc]
  exact ⟨trivial, by rw [Matrix.mul_assoc _ E E, hE]⟩

/-- **The projection onto the plane orthogonal for an inner product.** -/
def splitProjection (E : Matrix (Fin m) (Fin m) ℝ) (q : InnerProduct m) :
    Matrix (Fin m) (Fin m) ℝ :=
  (planeGram E q)⁻¹ * (E * q.1)

/-- It fixes the plane. -/
theorem splitProjection_mul (hE : E * E = E) (hs : E.IsSymm) (q : InnerProduct m) :
    splitProjection E q * E = E := by
  rw [splitProjection, Matrix.mul_assoc, ← (mul_planeGram hE q).2, ← Matrix.mul_assoc,
    nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).1 (posDef_planeGram hE hs q).isUnit),
    Matrix.one_mul]

/-- Its values are in the plane. -/
theorem mul_splitProjection (hE : E * E = E) (hs : E.IsSymm) (q : InnerProduct m) :
    E * splitProjection E q = splitProjection E q := by
  have hu := (isUnit_iff_isUnit_det _).1 (posDef_planeGram hE hs q).isUnit
  obtain ⟨h₁, h₂⟩ := mul_planeGram hE q
  have hc : E * (planeGram E q)⁻¹ = (planeGram E q)⁻¹ * E := by
    have h : planeGram E q * E = E * planeGram E q := h₂.trans h₁.symm
    calc E * (planeGram E q)⁻¹
        = (planeGram E q)⁻¹ * (planeGram E q * E) * (planeGram E q)⁻¹ := by
          rw [nonsing_inv_mul_cancel_left _ _ hu]
      _ = (planeGram E q)⁻¹ * E := by
          rw [h, ← Matrix.mul_assoc, mul_nonsing_inv_cancel_right _ _ hu]
  rw [splitProjection, ← Matrix.mul_assoc, hc, Matrix.mul_assoc, ← Matrix.mul_assoc E, hE]

/-- **It fixes the vectors of the plane alone.** -/
theorem splitProjection_mulVec_eq_iff (hE : E * E = E) (hs : E.IsSymm) (q : InnerProduct m)
    (u : Fin m → ℝ) : splitProjection E q *ᵥ u = u ↔ E *ᵥ u = u := by
  constructor <;> intro h
  · rw [← h, mulVec_mulVec, mul_splitProjection hE hs]
  · rw [← h, mulVec_mulVec, splitProjection_mul hE hs, h]

/-- Two such projections have one range. -/
theorem splitProjection_mul_splitProjection (hE : E * E = E) (hs : E.IsSymm)
    (q q' : InnerProduct m) :
    splitProjection E q * splitProjection E q' = splitProjection E q' := by
  rw [← mul_splitProjection hE hs q', ← Matrix.mul_assoc, splitProjection_mul hE hs]

/-- **Its kernel is orthogonal to the plane** for the product. -/
theorem weightedDot_splitProjection (hE : E * E = E) (hs : E.IsSymm) (q : InnerProduct m)
    {u v : Fin m → ℝ} (hu : splitProjection E q *ᵥ u = u) (hv : splitProjection E q *ᵥ v = 0) :
    weightedDot q u v = 0 := by
  have hM : E * q.1 = planeGram E q * splitProjection E q := by
    rw [splitProjection, mul_nonsing_inv_cancel_left _ _
      ((isUnit_iff_isUnit_det _).1 (posDef_planeGram hE hs q).isUnit)]
  rw [weightedDot, ← (splitProjection_mulVec_eq_iff hE hs q u).1 hu,
    dotProduct_comm, ← dotProduct_transpose_mulVec, hs.eq, mulVec_mulVec, hM, ← mulVec_mulVec, hv,
    mulVec_zero, dotProduct_zero]

/-- It moves continuously with the plane and the product. -/
theorem continuous_splitProjection {X : Type*} [TopologicalSpace X]
    {E : X → Matrix (Fin m) (Fin m) ℝ} {q : X → InnerProduct m} (hEc : Continuous E)
    (hqc : Continuous q) (hE : ∀ x, E x * E x = E x) (hs : ∀ x, (E x).IsSymm) :
    Continuous fun x ↦ splitProjection (E x) (q x) := by
  have hq : Continuous fun x ↦ (q x).1 := continuous_subtype_val.comp hqc
  have hM : Continuous fun x ↦ planeGram (E x) (q x) :=
    ((hEc.matrix_mul hq).matrix_mul hEc).add (continuous_const.sub hEc)
  simp only [splitProjection, Matrix.inv_def, Ring.inverse_eq_inv]
  exact ((hM.matrix_det.inv₀ fun x ↦ (posDef_planeGram (hE x) (hs x) (q x)).det_pos.ne').smul
    hM.matrix_adjugate).matrix_mul (hEc.matrix_mul hq)

/-- **Where the vertical is not tangent** no tangent vector but zero is vertical. -/
theorem horizontal_ne_zero {Q : Plane k (n + 1)} (hQ : Q.1 (verticalVector k n) ≠ 0)
    {u : Fin (k + (n + 1)) → ℝ} (hu : tangentMatrix Q *ᵥ u = u) (hu₀ : u ≠ 0) :
    horizontal k n u ≠ 0 := by
  intro h
  have hv : u = u (Fin.last (k + n)) • lastUnit k n := by
    refine funext fun r ↦ ?_
    induction r using Fin.lastCases with
    | last => simp [lastUnit]
    | cast r => simpa [lastUnit, horizontal, Fin.castSucc_ne_last] using congrFun h r
  set c := u (Fin.last (k + n))
  have hc : c ≠ 0 := fun h0 ↦ hu₀ (by rw [hv, h0, zero_smul])
  rw [hv, mulVec_smul] at hu
  have hl := smul_right_injective _ hc hu
  refine hQ ?_
  ext (a | a)
  · exact a.elim0
  · have e := apply_eq_timesMatrix_mulVec (1 - Q.1) (verticalVector k n) a
    have hw : (fun j ↦ verticalVector k n (Sum.inr j)) = lastUnit k n :=
      funext fun j ↦ by simp [verticalVector]
    rw [hw, ← tangentMatrix, hl] at e
    simpa [verticalVector] using e

end TangleGeneral.Higher

end
