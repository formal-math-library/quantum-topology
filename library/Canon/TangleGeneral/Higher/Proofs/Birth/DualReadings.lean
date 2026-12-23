import Canon.TangleGeneral.Higher.Proofs.Birth.DualValues
import Canon.TangleGeneral.Higher.Proofs.Birth.GraphAxisData

/-!
# What the marks on the way of a dual move read on lifts

Where the tangent plane of a source is the lift of the plane of a move along one slope, the marks
on the way read the lifts by the coordinates of the clock: the product is the standard one there,
the covectors up to the axis project to the rows, and unweighted marks stay unweighted.

## Main definitions

* `TangleGeneral.Higher.DualEnds.liftCovectors`: the covectors of the marks in the coordinates.

## Main results

* `TangleGeneral.Higher.IsDualEnds.weightedDot_valueAt_slopeLift`: the product.
* `TangleGeneral.Higher.IsDualEnds.dotProduct_valueAt_slopeLift`: the covectors.
* `TangleGeneral.Higher.IsDualEnds.rowProjection_liftCovectors`: **they project to the rows.**
* `TangleGeneral.Higher.IsDualEnds.continuous_liftCovectors`: they move continuously.
-/

open Matrix Set HigherBord HigherTangle
open TangleGeneral.Continuous (Plane)
open scoped ContDiff

attribute [local instance] RealGrassmannian.topology

noncomputable section

-- The model forms are valued in spaces of matrices, as in the file of the path.
set_option maxSynthPendingDepth 3

namespace TangleGeneral.Higher

variable {k n i l : ℕ}

/-- The horizontal coordinates of a lift along a slope. -/
theorem horizontal_slopeLift_mulVec (ax : Fin (k + n)) (a : ℝ) (x : Fin (k + n) → ℝ) :
    horizontal k n (slopeLift ax a *ᵥ x) = x := by
  rw [slopeLift_mulVec, map_add, map_smul, horizontal_horizontalIncl]
  funext r
  simp [horizontal, lastUnit, Fin.castSucc_ne_last]

/-- Lifts in the plane are tangent. -/
theorem tangentMatrix_mulVec_slopeLift {Q : Plane k (n + 1)} {ax : Fin (k + n)} {a : ℝ}
    {P : (Fin (k + n) → ℝ) → Fin (k + n) → ℝ}
    (hsrc : ∀ v, Q.1 v = 0 ↔
      ∃ x, P x = x ∧ euclidVectorL (k + (n + 1)) (slopeLift ax a *ᵥ x) = v)
    {x : Fin (k + n) → ℝ} (hx : P x = x) :
    tangentMatrix Q *ᵥ (slopeLift ax a *ᵥ x) = slopeLift ax a *ᵥ x :=
  tangentMatrix_mulVec_of_apply_eq_zero ((hsrc _).2 ⟨x, hx, rfl⟩)

variable {ι : Type*} [Fintype ι]

/-- **The covectors of the marks on the way** on lifts along a slope, in the coordinates of the
clock. -/
def DualEnds.liftCovectors (D : DualEnds k n i l)
    (R₀ : ι → Matrix (Fin (i + 1)) (Fin (k + n)) ℝ) (a₀ : ι) (τ : (Fin (l + 1) → ℝ) → ℝ)
    (ax : Fin (k + n)) (a : ℝ) (Q : Plane k (n + 1)) (u : Fin (l + 1) → ℝ) (w₀ w₁ : Mark k n)
    (b : Fin (n + 1)) : Fin (k + n) → ℝ :=
  ((D.valueAt R₀ a₀ τ Q u w₀ w₁).1 b ᵥ* slopeLift ax a) ᵥ*
    orthoBasis ((D.fieldsAt τ R₀ a₀).splitForm u)

variable {R₀ : ι → Matrix (Fin (i + 1)) (Fin (k + n)) ℝ} {a₀ : ι} {D : DualEnds k n i l}
  (h : IsDualEnds R₀ a₀ D) {τ : (Fin (l + 1) → ℝ) → ℝ} (hτ : ContDiff ℝ ∞ τ)
  {Q : Plane k (n + 1)} {w₀ w₁ : Mark k n} {ax : Fin (k + n)} {a : ℝ}
include h hτ

/-- **The marks read the product by the coordinates.** -/
theorem IsDualEnds.weightedDot_valueAt_slopeLift {s : ExtSimplex l}
    (hQ : Q.1 (verticalVector k n) ≠ 0)
    (hsrc : ∀ v, Q.1 v = 0 ↔
      ∃ x, D.plane s.1 x = x ∧ euclidVectorL (k + (n + 1)) (slopeLift ax a *ᵥ x) = v)
    {x x' : Fin (k + n) → ℝ} (hx : D.plane s.1 x = x) (hx' : D.plane s.1 x' = x') :
    weightedDot (D.valueAt R₀ a₀ τ Q s.1 w₀ w₁).2.1 (slopeLift ax a *ᵥ x)
        (slopeLift ax a *ᵥ x') =
      (D.fieldsAt τ R₀ a₀).frame.read s.1 x ⬝ᵥ (D.fieldsAt τ R₀ a₀).frame.read s.1 x' := by
  refine (h.weightedDot_valueAt hτ hQ (tangentMatrix_mulVec_slopeLift hsrc hx)
    (tangentMatrix_mulVec_slopeLift hsrc hx')).trans ?_
  rw [horizontal_slopeLift_mulVec, horizontal_slopeLift_mulVec]
  exact (orthoRead_dotProduct ((h.isDualFields_fieldsAt τ hτ).posDef_splitForm s.1) x x').symm

/-- **They read covectors by their coordinates.** -/
theorem IsDualEnds.dotProduct_valueAt_slopeLift (u : Fin (l + 1) → ℝ) (b : Fin (n + 1))
    (x : Fin (k + n) → ℝ) :
    (D.valueAt R₀ a₀ τ Q u w₀ w₁).1 b ⬝ᵥ (slopeLift ax a *ᵥ x) =
      D.liftCovectors R₀ a₀ τ ax a Q u w₀ w₁ b ⬝ᵥ (D.fieldsAt τ R₀ a₀).frame.read u x := by
  rw [dotProduct_mulVec, DualEnds.liftCovectors, ← dotProduct_mulVec _ (orthoBasis _)]
  exact congrArg _
    (orthoLift_orthoRead ((h.isDualFields_fieldsAt τ hτ).posDef_splitForm u) x).symm

/-- **The covectors up to the axis project to the rows.** -/
theorem IsDualEnds.rowProjection_liftCovectors (hi : i ≤ n) {s : ExtSimplex l}
    (hsrc : ∀ v, Q.1 v = 0 ↔
      ∃ x, D.plane s.1 x = x ∧ euclidVectorL (k + (n + 1)) (slopeLift ax a *ᵥ x) = v)
    (b : Fin (i + 1)) :
    rowProjection ((D.fieldsAt τ R₀ a₀).frame.rows s.1) *ᵥ
        D.liftCovectors R₀ a₀ τ ax a Q s.1 w₀ w₁ (b.castLE (Nat.succ_le_succ hi)) =
      (D.fieldsAt τ R₀ a₀).frame.rows s.1 b := by
  have hF := h.isDualFields_fieldsAt τ hτ
  set F := D.fieldsAt τ R₀ a₀
  refine funext fun r ↦ ?_
  set y := rowProjection (F.readRows s.1) *ᵥ Pi.single r 1 with hy
  have hP : D.plane s.1 (F.frame.lift s.1 y) = F.frame.lift s.1 y := by
    rw [hy, rowProjection, Matrix.mul_assoc, ← mulVec_mulVec]
    exact hF.isStraightFrame_frame.span_mem s _
  have hval := (D.dotProduct_valueAt R₀ a₀ τ Q s.1 w₀ w₁
    (tangentMatrix_mulVec_slopeLift (a := a) hsrc hP)
    (a := b.castLE (Nat.succ_le_succ hi)) (Nat.le_of_lt_succ b.2))
  rw [h.dotProduct_valueAt_slopeLift hτ, horizontal_slopeLift_mulVec,
    hF.isStraightFrame_frame.read_lift] at hval
  show (rowProjection (F.readRows s.1) *ᵥ _) r = F.readRows s.1 b r
  rw [← dotProduct_single_one (_ *ᵥ _) r, rowProjection_dotProduct, ← hy, hval]
  show ((F.rows s.1) *ᵥ (orthoBasis (F.splitForm s.1) *ᵥ y)) _ = _
  rw [mulVec_mulVec, hy, mulVec_mulVec]
  show ((F.readRows s.1 * rowProjection (F.readRows s.1)) *ᵥ Pi.single r 1) _ = _
  rw [rowProjection, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    mul_nonsing_inv _ (hF.isUnit_det s.1), Matrix.one_mul]
  simp [Matrix.mulVec_single]

/-- **The covectors move continuously.** -/
theorem IsDualEnds.continuous_liftCovectors {Y : Type*} [TopologicalSpace Y]
    {Qs : Y → Plane k (n + 1)} {us : Y → Fin (l + 1) → ℝ} {v₀ v₁ : Y → Mark k n} {as : Y → ℝ}
    (hQc : Continuous Qs) (huc : Continuous us) (hv₀ : Continuous v₀) (hv₁ : Continuous v₁)
    (has : Continuous as) (hQ : ∀ y, (Qs y).1 (verticalVector k n) ≠ 0) :
    Continuous fun y ↦ D.liftCovectors R₀ a₀ τ ax (as y) (Qs y) (us y) (v₀ y) (v₁ y) := by
  have hF := h.isDualFields_fieldsAt τ hτ
  have hL : Continuous fun y ↦ slopeLift ax (as y) :=
    continuous_pi fun r ↦ continuous_pi fun c ↦ by
      induction r using Fin.lastCases with
      | last =>
        refine Continuous.congr (f := fun y ↦ if c = ax then as y else 0) ?_
          fun y ↦ (Fin.snoc_last (α := fun _ : Fin (k + n + 1) ↦ ℝ) _ _).symm
        split_ifs
        · exact has
        · exact continuous_const
      | cast r =>
        refine Continuous.congr (f := fun _ ↦ if r = c then (1 : ℝ) else 0) continuous_const
          fun y ↦ (Fin.snoc_castSucc (α := fun _ : Fin (k + n + 1) ↦ ℝ)
            (if c = ax then as y else 0) (fun r' ↦ if r' = c then 1 else 0) r).symm
  have hO : Continuous fun y ↦ orthoBasis ((D.fieldsAt τ R₀ a₀).splitForm (us y)) :=
    continuous_pi fun c ↦ continuous_pi fun e ↦
      (contDiff_orthoBasis hF.contDiff_splitForm hF.posDef_splitForm c e).continuous.comp huc
  exact continuous_pi fun b ↦ (((continuous_apply b).comp
    (h.continuous_valueAt hτ hQc huc hv₀ hv₁ hQ).fst).matrix_vecMul hL).matrix_vecMul hO

omit h hτ in
/-- Equal data at two parameters and equal times there give equal covectors. -/
theorem DualEnds.liftCovectors_congr {m : ℕ} (D : DualEnds k n i l) {D' : DualEnds k n i m}
    {τ' : (Fin (m + 1) → ℝ) → ℝ} {u : Fin (l + 1) → ℝ} {u' : Fin (m + 1) → ℝ}
    (hD : D.fixed u = D'.fixed u') (hu : τ u = τ' u') :
    D.liftCovectors R₀ a₀ τ ax a Q u w₀ w₁ = D'.liftCovectors R₀ a₀ τ' ax a Q u' w₀ w₁ := by
  funext b
  rw [DualEnds.liftCovectors, DualEnds.liftCovectors, D.valueAt_congr R₀ a₀ τ hD hu,
    show (D.fieldsAt τ R₀ a₀).splitForm u = ((D.fixed u).fieldsAt (fun _ ↦ τ u) R₀ a₀).splitForm 0
      from rfl, hD, hu]
  rfl

omit h hτ in
/-- Unweighted marks stay unweighted. -/
theorem DualEnds.weights_valueAt_eq_zero (D : DualEnds k n i l) (u : Fin (l + 1) → ℝ)
    (h₀ : w₀.2.2 = 0) (h₁ : w₁.2.2 = 0) : (D.valueAt R₀ a₀ τ Q u w₀ w₁).2.2 = 0 := by
  rw [D.weights_valueAt, h₀, h₁, smul_zero, smul_zero, add_zero]

end TangleGeneral.Higher
