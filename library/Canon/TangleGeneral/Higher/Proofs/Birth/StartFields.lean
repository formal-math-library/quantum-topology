import Canon.TangleGeneral.Higher.Proofs.Birth.DualStart

/-!
# The fields starting a move of framings at a zoomed straight end

Coordinates multiplied by positive sizes and read by a straight frame give an inner product, in
which the rows of the frame, divided by positive factors, have framings orthogonal to their kernels.
These are the fields at the start of a move of framings, and where the slopes of the frame are
positive multiples of given slopes, restricted by a projection and divided by the factors, these
pair positively on the framings and their scale is that of the frame.

## Main definitions

* `TangleGeneral.Higher.StraightFrame.scaledRead`: the coordinates of the scaled vectors.
* `TangleGeneral.Higher.StraightFrame.startProduct`, `startRows`, `startFraming`,
  `startProjection`: **the fields.**

## Main results

* `TangleGeneral.Higher.IsStraightFrame.startRows_mul_startFraming`, `startFraming_orth`,
  `plane_startFraming`, `pairing_startFraming`: **they start a move of framings.**
* `TangleGeneral.Higher.IsStraightFrame.orthoRead_startProduct_dotProduct`,
  `factors_startRows_orthoRead`: the lengths and the values of the rows are those of the frame.
* `TangleGeneral.Higher.slopeScale_smul_mul`: orthonormal changes and positive multiples of the
  slopes keep the scale.
* `TangleGeneral.Higher.IsStraightFrame.scale_le_startScale`: **so the scale of the frame is small
  for the restricted slopes.**
-/

open Matrix Set HigherBord
open scoped ContDiff

noncomputable section

-- The model forms are valued in spaces of matrices, as in the file of the path.
set_option maxSynthPendingDepth 3

namespace TangleGeneral.Higher

section Scale

variable {d j : ℕ} {ι : Type*} [Fintype ι] {R : ι → Matrix (Fin j) (Fin d) ℝ}
  {B : Matrix (Fin j) (Fin d) ℝ} {T : Matrix (Fin d) (Fin d) ℝ}

/-- **Orthonormal changes and positive multiples of the slopes keep the scale.** -/
theorem slopeScale_smul_mul (h : ∀ c, PairsPositively (R c) B) (hT : Tᵀ * T = 1) {m : ℝ}
    (hm : 0 < m) : slopeScale (fun c ↦ m • (R c * T)) (B * T) = slopeScale R B := by
  have hT' : T * Tᵀ = 1 := mul_eq_one_comm.1 hT
  have hsymm : ∀ c, symmPairing (m • (R c * T)) (B * T) = m • symmPairing (R c) B := fun c ↦ by
    simp only [symmPairing, transpose_mul, Matrix.smul_mul, transpose_smul, smul_add,
      Matrix.mul_assoc, ← Matrix.mul_assoc T Tᵀ, hT', Matrix.one_mul]
  have hsum : ∀ c, ∑ a, ∑ b, (m • (R c * T)) a b ^ 2 = m ^ 2 * ∑ a, ∑ b, R c a b ^ 2 := fun c ↦ by
    have e : ∀ A : Matrix (Fin j) (Fin d) ℝ, ∑ a, ∑ b, A a b ^ 2 = (A * Aᵀ).trace := fun A ↦ by
      simp [Matrix.trace, Matrix.mul_apply, sq]
    rw [e, e, sq]
    simp only [transpose_smul, transpose_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      trace_smul, smul_eq_mul, Matrix.mul_assoc, ← Matrix.mul_assoc T Tᵀ, hT', Matrix.one_mul]
  simp only [slopeScale, slopeBound]
  congr 2
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  have := invertibleOfNonzero hm.ne'
  rw [hsum, hsymm, Matrix.inv_smul _ m (h c).isUnit_det_symmPairing, trace_smul, invOf_eq_inv,
    smul_eq_mul]
  field_simp

end Scale

section Diagonal

variable {d : ℕ} {v : Fin d → ℝ} (hv : ∀ r, 0 < v r)
include hv

/-- Positive diagonals cancel with their inverses. -/
theorem diagonal_mul_diagonal_inv : diagonal v * diagonal v⁻¹ = 1 := by
  rw [diagonal_mul_diagonal, ← diagonal_one]
  exact congrArg diagonal (funext fun r ↦ mul_inv_cancel₀ (hv r).ne')

end Diagonal

variable {k n i l : ℕ} (F : StraightFrame k n i l)
  (a : (Fin (l + 1) → ℝ) → Fin (k + (n + 1)) → ℝ)

namespace StraightFrame

/-- The matrices of the coordinates of the scaled vectors. -/
def scaledRead (u : Fin (l + 1) → ℝ) : Matrix (Fin (k + n)) (Fin (k + n)) ℝ :=
  LinearMap.toMatrix' ((F.read u).comp (scaleCoords fun r ↦ a u r.castSucc)).toLinearMap

/-- **The products at the start.** -/
def startProduct (u : Fin (l + 1) → ℝ) : Matrix (Fin (k + n)) (Fin (k + n)) ℝ :=
  (F.scaledRead a u)ᵀ * F.scaledRead a u

variable (e : (Fin (l + 1) → ℝ) → Fin (i + 1) → ℝ)

/-- The rows of the frame without their factors. -/
def dividedRows (u : Fin (l + 1) → ℝ) : Matrix (Fin (i + 1)) (Fin (k + n)) ℝ :=
  diagonal (e u)⁻¹ * F.rows u

/-- **The rows at the start.** -/
def startRows (u : Fin (l + 1) → ℝ) : Matrix (Fin (i + 1)) (Fin (k + n)) ℝ :=
  F.dividedRows e u * F.scaledRead a u

/-- **The framings at the start**: the vectors of the span with given values of the rows. -/
def startFraming (u : Fin (l + 1) → ℝ) : Matrix (Fin (k + n)) (Fin (i + 1)) ℝ :=
  (F.scaledRead a u)⁻¹ * ((F.dividedRows e u)ᵀ * (F.dividedRows e u * (F.dividedRows e u)ᵀ)⁻¹)

/-- **The projections at the start**: old ones between the scaled coordinates. -/
def startProjection (P₀ : (Fin (l + 1) → ℝ) → Matrix (Fin (k + n)) (Fin (k + n)) ℝ)
    (u : Fin (l + 1) → ℝ) : Matrix (Fin (k + n)) (Fin (k + n)) ℝ :=
  diagonal (fun r ↦ a u r.castSucc)⁻¹ * P₀ u * diagonal fun r ↦ a u r.castSucc

/-- The coordinates of the scaled vectors. -/
theorem scaledRead_mulVec (u : Fin (l + 1) → ℝ) (z : Fin (k + n) → ℝ) :
    F.scaledRead a u *ᵥ z = F.read u (fun r ↦ a u r.castSucc * z r) := by
  rw [scaledRead, LinearMap.toMatrix'_mulVec]
  exact congrArg (F.read u) (scaleCoords_apply _ _)

/-- They are those after the scaling. -/
theorem scaledRead_eq (u : Fin (l + 1) → ℝ) : F.scaledRead a u =
    LinearMap.toMatrix' (F.read u).toLinearMap * diagonal fun r ↦ a u r.castSucc :=
  Matrix.ext_iff_mulVec.2 fun z ↦ by
    rw [scaledRead_mulVec, ← mulVec_mulVec, LinearMap.toMatrix'_mulVec]
    refine congrArg (F.read u) (funext fun r ↦ ?_)
    rw [mulVec_diagonal]

end StraightFrame

variable {F a} {ι : Type*} [Fintype ι]
  {R : (Fin (l + 1) → ℝ) → ι → Matrix (Fin (i + 1)) (Fin (k + n)) ℝ}

namespace IsStraightFrame

variable (h : IsStraightFrame R F) (ha : ContDiff ℝ ∞ a) (hpos : ∀ w r, 0 < a w r)
include h

/-- The slopes pair positively with the rows. -/
theorem pairsPositively_rows (u : Fin (l + 1) → ℝ) (c : ι) :
    PairsPositively (R u c) (F.rows u) :=
  (h.isAligned u).pairsPositively (h.axis_span u) (fun e ↦ by simpa [e] using h.axis_dual u)
    (h.isUnit_det u) (h.isSlopeForm u c)

section Product

include hpos

/-- The coordinates of the scaled vectors are coordinates. -/
theorem isUnit_det_scaledRead (u : Fin (l + 1) → ℝ) : IsUnit (F.scaledRead a u).det :=
  (isUnit_iff_isUnit_det _).1 (mulVec_injective_iff_isUnit.1 fun x y he ↦ funext fun r ↦ by
    simp only [StraightFrame.scaledRead_mulVec] at he
    have h' := congrArg (F.lift u) he
    rw [h.lift_read, h.lift_read] at h'
    exact mul_left_cancel₀ (hpos u r.castSucc).ne' (congrFun h' r))

/-- The scaled vectors with given coordinates are the lifted ones. -/
theorem scaled_inv_scaledRead_mulVec (u : Fin (l + 1) → ℝ) (x : Fin (k + n) → ℝ) :
    (fun r ↦ a u r.castSucc * ((F.scaledRead a u)⁻¹ *ᵥ x) r) = F.lift u x := by
  refine (h.lift_read u _).symm.trans (congrArg (F.lift u) ?_)
  rw [← F.scaledRead_mulVec a u, mulVec_mulVec,
    mul_nonsing_inv _ (h.isUnit_det_scaledRead hpos u), one_mulVec]

/-- **The products at the start are inner products.** -/
theorem posDef_startProduct (u : Fin (l + 1) → ℝ) : (F.startProduct a u).PosDef := by
  have hinj := mulVec_injective_iff_isUnit.2
    ((isUnit_iff_isUnit_det _).2 (h.isUnit_det_scaledRead hpos u))
  simpa [StraightFrame.startProduct, conjTranspose_eq_transpose_of_trivial] using
    PosDef.conjTranspose_mul_self (F.scaledRead a u) hinj

/-- **Their lengths are those of the coordinates.** -/
theorem orthoRead_startProduct_dotProduct (u : Fin (l + 1) → ℝ) (z : Fin (k + n) → ℝ) :
    orthoRead (F.startProduct a u) z ⬝ᵥ orthoRead (F.startProduct a u) z =
      F.read u (fun r ↦ a u r.castSucc * z r) ⬝ᵥ F.read u (fun r ↦ a u r.castSucc * z r) := by
  rw [orthoRead_dotProduct (h.posDef_startProduct hpos u), StraightFrame.startProduct,
    ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, F.scaledRead_mulVec]

end Product

section Smooth

include ha

/-- The coordinates of the scaled vectors are smooth. -/
theorem contDiff_scaledRead (c d : Fin (k + n)) : ContDiff ℝ ∞ fun u ↦ F.scaledRead a u c d := by
  simp only [StraightFrame.scaledRead_eq, mul_diagonal, LinearMap.toMatrix'_apply]
  exact ((contDiff_apply ℝ ℝ c).comp (h.contDiff_read.clm_apply contDiff_const)).mul
    ((contDiff_apply ℝ ℝ d.castSucc).comp ha)

/-- **So are the products.** -/
theorem contDiff_startProduct (c d : Fin (k + n)) :
    ContDiff ℝ ∞ fun u ↦ F.startProduct a u c d := by
  simp only [StraightFrame.startProduct, Matrix.mul_apply, transpose_apply]
  exact ContDiff.sum fun r _ ↦ (h.contDiff_scaledRead ha r c).mul (h.contDiff_scaledRead ha r d)

end Smooth

variable {e : (Fin (l + 1) → ℝ) → Fin (i + 1) → ℝ}

section Rows

variable (he₀ : ∀ u b, 0 < e u b)
include he₀

/-- The divided rows are independent. -/
theorem isUnit_det_dividedRows (u : Fin (l + 1) → ℝ) :
    IsUnit (F.dividedRows e u * (F.dividedRows e u)ᵀ).det :=
  isUnit_det_factors (fun b ↦ inv_pos.2 (he₀ u b)) (h.isUnit_det u)

variable (he : ∀ b, ContDiff ℝ ∞ fun u ↦ e u b)
include he

/-- They are smooth. -/
theorem contDiff_dividedRows (b : Fin (i + 1)) (c : Fin (k + n)) :
    ContDiff ℝ ∞ fun u ↦ F.dividedRows e u b c := by
  simp only [StraightFrame.dividedRows, diagonal_mul, Pi.inv_apply]
  exact ((he b).inv fun u ↦ (he₀ u b).ne').mul (h.contDiff_rows b c)

include ha

/-- **The rows at the start are smooth.** -/
theorem contDiff_startRows (b : Fin (i + 1)) (c : Fin (k + n)) :
    ContDiff ℝ ∞ fun u ↦ F.startRows a e u b c := by
  simp only [StraightFrame.startRows, Matrix.mul_apply]
  exact ContDiff.sum fun r _ ↦
    (h.contDiff_dividedRows he₀ he b r).mul (h.contDiff_scaledRead ha r c)

include hpos

/-- **So are the framings.** -/
theorem contDiff_startFraming (c : Fin (k + n)) (b : Fin (i + 1)) :
    ContDiff ℝ ∞ fun u ↦ F.startFraming a e u c b :=
  contDiff_iff_contDiffAt.2 fun u ↦ by
    have hB : ∀ b c, ContDiffAt ℝ ∞ (fun u ↦ F.dividedRows e u b c) u :=
      fun b c ↦ (h.contDiff_dividedRows he₀ he b c).contDiffAt
    exact contDiffAt_mul_apply
      (contDiffAt_inv_apply (fun c d ↦ (h.contDiff_scaledRead ha c d).contDiffAt)
        (h.isUnit_det_scaledRead hpos u))
      (contDiffAt_mul_apply (M := fun u ↦ (F.dividedRows e u)ᵀ) (fun c b ↦ hB b c)
        (contDiffAt_inv_apply (contDiffAt_mul_apply hB fun c b ↦ hB b c)
          (h.isUnit_det_dividedRows he₀ u))) c b

end Rows

variable (he₀ : ∀ u b, 0 < e u b)
include hpos he₀

omit he₀ in
/-- The coordinates of the framings. -/
theorem scaledRead_mul_startFraming (u : Fin (l + 1) → ℝ) :
    F.scaledRead a u * F.startFraming a e u =
      (F.dividedRows e u)ᵀ * (F.dividedRows e u * (F.dividedRows e u)ᵀ)⁻¹ := by
  rw [StraightFrame.startFraming, ← Matrix.mul_assoc,
    mul_nonsing_inv _ (h.isUnit_det_scaledRead hpos u), Matrix.one_mul]

/-- **The rows at the start invert the framings.** -/
theorem startRows_mul_startFraming (u : Fin (l + 1) → ℝ) :
    F.startRows a e u * F.startFraming a e u = 1 := by
  rw [StraightFrame.startRows, Matrix.mul_assoc, h.scaledRead_mul_startFraming hpos,
    ← Matrix.mul_assoc, mul_nonsing_inv _ (h.isUnit_det_dividedRows he₀ u)]

omit he₀ in
/-- **The framings are orthogonal to their kernel.** -/
theorem startFraming_orth (u : Fin (l + 1) → ℝ) (c : Fin (i + 1) → ℝ) {y : Fin (k + n) → ℝ}
    (hy : F.startRows a e u *ᵥ y = 0) :
    (F.startFraming a e u *ᵥ c) ⬝ᵥ F.startProduct a u *ᵥ y = 0 := by
  rw [StraightFrame.startProduct, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose,
    mulVec_mulVec, h.scaledRead_mul_startFraming hpos, ← mulVec_mulVec, mulVec_transpose,
    ← dotProduct_mulVec, mulVec_mulVec, ← StraightFrame.startRows, hy, dotProduct_zero]

/-- **With the factors they take the values of the old rows.** -/
theorem factors_startRows_orthoRead (u : Fin (l + 1) → ℝ) (z : Fin (k + n) → ℝ) :
    (diagonal (e u) * (F.startRows a e u * orthoBasis (F.startProduct a u))) *ᵥ
        orthoRead (F.startProduct a u) z =
      F.rows u *ᵥ F.read u (fun r ↦ a u r.castSucc * z r) := by
  have hlift : orthoBasis (F.startProduct a u) *ᵥ orthoRead (F.startProduct a u) z = z :=
    orthoLift_orthoRead (h.posDef_startProduct hpos u) z
  have hd := diagonal_mul_diagonal_inv (he₀ u)
  rw [← Matrix.mul_assoc, ← mulVec_mulVec, hlift, StraightFrame.startRows,
    StraightFrame.dividedRows, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hd, Matrix.one_mul,
    ← mulVec_mulVec, F.scaledRead_mulVec]

omit he₀ in
/-- The scaled framings are the lifted vectors of the span. -/
theorem scaled_startFraming_mulVec (u : Fin (l + 1) → ℝ) (z : Fin (i + 1) → ℝ) :
    (fun r ↦ a u r.castSucc * (F.startFraming a e u *ᵥ z) r) =
      F.lift u ((F.rows u)ᵀ *ᵥ (diagonal (e u)⁻¹ *ᵥ
        ((F.dividedRows e u * (F.dividedRows e u)ᵀ)⁻¹ *ᵥ z))) := by
  rw [StraightFrame.startFraming, ← mulVec_mulVec, h.scaled_inv_scaledRead_mulVec hpos,
    ← mulVec_mulVec]
  congr 1
  rw [StraightFrame.dividedRows, transpose_mul, diagonal_transpose, ← mulVec_mulVec]

omit he₀ in
/-- **The framings are in the zoomed planes.** -/
theorem plane_startFraming (s : ExtSimplex l) (z : Fin (i + 1) → ℝ) :
    zoomedPlane a F.plane s.1 (F.startFraming a e s.1 *ᵥ z) = F.startFraming a e s.1 *ᵥ z := by
  rw [zoomedPlane_eq_self_iff hpos, h.scaled_startFraming_mulVec hpos]
  exact h.span_mem s _

section Projection

variable {P₀ : (Fin (l + 1) → ℝ) → Matrix (Fin (k + n)) (Fin (k + n)) ℝ}
  (horth : ∀ u, (P₀ u)ᵀ * ((LinearMap.toMatrix' (F.read u).toLinearMap)ᵀ *
      LinearMap.toMatrix' (F.read u).toLinearMap) =
    (LinearMap.toMatrix' (F.read u).toLinearMap)ᵀ *
      LinearMap.toMatrix' (F.read u).toLinearMap * P₀ u)
  (hrows : ∀ u, F.rows u * LinearMap.toMatrix' (F.read u).toLinearMap * P₀ u =
    F.rows u * LinearMap.toMatrix' (F.read u).toLinearMap)

omit he₀ in
include horth hrows in
/-- They fix the framings. -/
theorem startProjection_mul_startFraming (u : Fin (l + 1) → ℝ) :
    StraightFrame.startProjection a P₀ u * F.startFraming a e u = F.startFraming a e u := by
  refine Matrix.ext_iff_mulVec.2 fun z ↦ ?_
  obtain ⟨w, hw⟩ : ∃ w, (fun r ↦ a u r.castSucc * (F.startFraming a e u *ᵥ z) r) =
      F.lift u ((F.rows u)ᵀ *ᵥ w) := ⟨_, h.scaled_startFraming_mulVec hpos u z⟩
  set A := LinearMap.toMatrix' (F.read u).toLinearMap with hA
  set x := (F.rows u)ᵀ *ᵥ w
  have hAx : A *ᵥ F.lift u x = x := by
    rw [hA, LinearMap.toMatrix'_mulVec]
    exact h.read_lift u x
  have hinj : Function.Injective A.mulVec := fun y y' he ↦ by
    simp only [hA, LinearMap.toMatrix'_mulVec, ContinuousLinearMap.coe_coe] at he
    simpa only [h.lift_read] using congrArg (F.lift u) he
  have hfix : P₀ u *ᵥ F.lift u x = F.lift u x := by
    refine hinj (dotProduct_eq _ _ fun y ↦ ?_)
    obtain ⟨v, rfl⟩ : ∃ v, A *ᵥ v = y := ⟨F.lift u y, by
      rw [hA, LinearMap.toMatrix'_mulVec]
      exact h.read_lift u y⟩
    calc A *ᵥ (P₀ u *ᵥ F.lift u x) ⬝ᵥ A *ᵥ v
        = A *ᵥ v ⬝ᵥ (A * P₀ u) *ᵥ F.lift u x := by rw [dotProduct_comm, mulVec_mulVec]
      _ = v ⬝ᵥ (Aᵀ * A * P₀ u) *ᵥ F.lift u x := by
          rw [dotProduct_comm, ← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec,
            dotProduct_mulVec v, vecMul_transpose, dotProduct_comm]
      _ = v ⬝ᵥ (P₀ u)ᵀ *ᵥ (Aᵀ *ᵥ (A *ᵥ F.lift u x)) := by
          rw [hA, ← horth u, ← mulVec_mulVec, ← mulVec_mulVec]
      _ = v ⬝ᵥ (F.rows u * A * P₀ u)ᵀ *ᵥ w := by
          rw [hAx, transpose_mul, transpose_mul, ← mulVec_mulVec, ← mulVec_mulVec]
      _ = v ⬝ᵥ (Aᵀ *ᵥ x) := by
          rw [hA, hrows u, transpose_mul, ← mulVec_mulVec]
      _ = A *ᵥ F.lift u x ⬝ᵥ A *ᵥ v := by
          rw [hAx, dotProduct_mulVec, vecMul_transpose, dotProduct_comm]
  have e₀ : diagonal (fun r : Fin (k + n) ↦ a u r.castSucc) *ᵥ (F.startFraming a e u *ᵥ z) =
      F.lift u x := by
    rw [← hw]
    exact funext fun r ↦ mulVec_diagonal _ _ r
  rw [← mulVec_mulVec, StraightFrame.startProjection, ← mulVec_mulVec, ← mulVec_mulVec, e₀, hfix,
    ← e₀]
  funext r
  rw [mulVec_diagonal, mulVec_diagonal, Pi.inv_apply, inv_mul_cancel_left₀ (hpos u _).ne']

variable {R₀ : ι → Matrix (Fin (i + 1)) (Fin (k + n)) ℝ} {m : (Fin (l + 1) → ℝ) → ℝ}
  (hm : ∀ u, 0 < m u)
  (hR : ∀ u c, R u c * F.scaledRead a u =
    m u • (diagonal (e u)⁻¹ * R₀ c * StraightFrame.startProjection a P₀ u))
include hm hR

include horth hrows in
/-- **The given slopes pair positively on the framings at the start.** -/
theorem pairing_startFraming (u : Fin (l + 1) → ℝ) (c : ι) {z : Fin (i + 1) → ℝ} (hz : z ≠ 0) :
    0 < R₀ c *ᵥ (F.startFraming a e u *ᵥ z) ⬝ᵥ z := by
  set L := F.startFraming a e u
  set x := F.scaledRead a u *ᵥ (L *ᵥ z) with hx
  have hBx : F.dividedRows e u *ᵥ x = z := by
    rw [hx, mulVec_mulVec, ← StraightFrame.startRows, mulVec_mulVec,
      h.startRows_mul_startFraming hpos he₀ u, one_mulVec]
  have hxL : x = ((F.dividedRows e u)ᵀ * (F.dividedRows e u * (F.dividedRows e u)ᵀ)⁻¹) *ᵥ z := by
    rw [hx, mulVec_mulVec, h.scaledRead_mul_startFraming hpos]
  have hrx : F.rows u *ᵥ x = diagonal (e u) *ᵥ z := by
    refine Eq.trans ?_ (congrArg (diagonal (e u) *ᵥ ·) hBx)
    rw [StraightFrame.dividedRows, mulVec_mulVec x (diagonal (e u)), ← Matrix.mul_assoc,
      diagonal_mul_diagonal_inv (he₀ u), Matrix.one_mul]
  have hspan : rowProjection (F.rows u) *ᵥ x = x := by
    rw [hxL, StraightFrame.dividedRows, transpose_mul, diagonal_transpose]
    simp only [← mulVec_mulVec]
    rw [rowProjection_mulVec_transpose (h.isUnit_det u)]
  have hp := (h.pairsPositively_rows u c).pos hspan fun e0 ↦ hz (by rw [← hBx, e0, mulVec_zero])
  have hRx : R u c *ᵥ x = m u • (diagonal (e u)⁻¹ *ᵥ (R₀ c *ᵥ (L *ᵥ z))) := by
    rw [hx, mulVec_mulVec, hR, smul_mulVec, ← mulVec_mulVec, ← mulVec_mulVec]
    congr 3
    rw [mulVec_mulVec, h.startProjection_mul_startFraming hpos horth hrows]
  rw [hRx, hrx, smul_dotProduct, smul_eq_mul] at hp
  refine (pos_of_mul_pos_right hp (hm u).le).trans_eq (Finset.sum_congr rfl fun b _ ↦ ?_)
  rw [mulVec_diagonal, mulVec_diagonal, Pi.inv_apply]
  field_simp [(he₀ u b).ne']

/-- **The scale of the frame is small for the restricted slopes divided by the factors.** -/
theorem scale_le_startScale (u : Fin (l + 1) → ℝ) :
    F.scale u ≤ slopeScale
      (fun c ↦ diagonal (e u)⁻¹ * (R₀ c * StraightFrame.startProjection a P₀ u *
        orthoBasis (F.startProduct a u)))
      (diagonal (e u) * (F.startRows a e u * orthoBasis (F.startProduct a u))) := by
  set T := F.scaledRead a u * orthoBasis (F.startProduct a u) with hT
  have hTT : Tᵀ * T = 1 := by
    rw [← transpose_orthoBasis_mul_mul (h.posDef_startProduct hpos u), hT,
      StraightFrame.startProduct, transpose_mul]
    simp only [Matrix.mul_assoc]
  have hd : diagonal (e u) * (F.startRows a e u * orthoBasis (F.startProduct a u)) =
      F.rows u * T := by
    rw [hT, StraightFrame.startRows, StraightFrame.dividedRows]
    simp only [← Matrix.mul_assoc]
    rw [diagonal_mul_diagonal_inv (he₀ u), Matrix.one_mul]
  have hs : (fun c ↦ diagonal (e u)⁻¹ * (R₀ c * StraightFrame.startProjection a P₀ u *
      orthoBasis (F.startProduct a u))) = fun c ↦ (m u)⁻¹ • (R u c * T) := funext fun c ↦ by
    rw [hT, ← Matrix.mul_assoc (R u c), hR, Matrix.smul_mul, smul_smul,
      inv_mul_cancel₀ (hm u).ne', one_smul]
    simp only [Matrix.mul_assoc]
  rw [hd, hs, slopeScale_smul_mul (h.pairsPositively_rows u) hTT (inv_pos.2 (hm u))]
  exact h.scale_le u

end Projection

end IsStraightFrame

namespace StraightFrame

variable {e : (Fin (l + 1) → ℝ) → Fin (i + 1) → ℝ} (hpos : ∀ w r, 0 < a w r)
variable {P₀ : (Fin (l + 1) → ℝ) → Matrix (Fin (k + n)) (Fin (k + n)) ℝ}
  (hP₀ : ∀ u, P₀ u * P₀ u = P₀ u)
  (horth : ∀ u, (P₀ u)ᵀ * ((LinearMap.toMatrix' (F.read u).toLinearMap)ᵀ *
      LinearMap.toMatrix' (F.read u).toLinearMap) =
    (LinearMap.toMatrix' (F.read u).toLinearMap)ᵀ *
      LinearMap.toMatrix' (F.read u).toLinearMap * P₀ u)
  (hrows : ∀ u, F.rows u * LinearMap.toMatrix' (F.read u).toLinearMap * P₀ u =
    F.rows u * LinearMap.toMatrix' (F.read u).toLinearMap)

include hpos hP₀ in
/-- The projections at the start are projections. -/
theorem startProjection_mul_self (u : Fin (l + 1) → ℝ) :
    StraightFrame.startProjection a P₀ u * StraightFrame.startProjection a P₀ u =
      StraightFrame.startProjection a P₀ u := by
  have hd := diagonal_mul_diagonal_inv (v := fun r : Fin (k + n) ↦ a u r.castSucc)
    fun r ↦ hpos u _
  simp only [StraightFrame.startProjection, Matrix.mul_assoc,
    ← Matrix.mul_assoc (diagonal fun r : Fin (k + n) ↦ a u r.castSucc), hd, Matrix.one_mul]
  rw [← Matrix.mul_assoc (P₀ u) (P₀ u), hP₀]

include hpos horth in
/-- They are orthogonal for the products. -/
theorem startProjection_orth (u : Fin (l + 1) → ℝ) :
    (StraightFrame.startProjection a P₀ u)ᵀ * F.startProduct a u =
      F.startProduct a u * StraightFrame.startProjection a P₀ u := by
  set N : Matrix (Fin (k + n)) (Fin (k + n)) ℝ := diagonal fun r ↦ a u r.castSucc
  set N' : Matrix (Fin (k + n)) (Fin (k + n)) ℝ :=
    diagonal (fun r : Fin (k + n) ↦ a u r.castSucc)⁻¹
  set A := LinearMap.toMatrix' (F.read u).toLinearMap
  have hN : N * N' = 1 := diagonal_mul_diagonal_inv fun r ↦ hpos u _
  have hN' : N' * N = 1 := mul_eq_one_comm.1 hN
  have e : F.startProduct a u = N * (Aᵀ * A) * N := by
    simp only [StraightFrame.startProduct, StraightFrame.scaledRead_eq, transpose_mul,
      diagonal_transpose, A, N, Matrix.mul_assoc]
  calc (N' * P₀ u * N)ᵀ * F.startProduct a u
      = N * (P₀ u)ᵀ * (N' * N) * (Aᵀ * A) * N := by
        simp only [e, transpose_mul, diagonal_transpose, N, N', Matrix.mul_assoc]
    _ = N * ((Aᵀ * A) * P₀ u) * N := by
        rw [hN', Matrix.mul_one, Matrix.mul_assoc N, horth u]
    _ = N * (Aᵀ * A) * (N * N') * P₀ u * N := by
        rw [hN, Matrix.mul_one, Matrix.mul_assoc N (Aᵀ * A)]
    _ = F.startProduct a u * (N' * P₀ u * N) := by
        simp only [e, Matrix.mul_assoc]

include hpos hrows in
/-- **The rows at the start keep them.** -/
theorem startRows_mul_startProjection (u : Fin (l + 1) → ℝ) :
    F.startRows a e u * StraightFrame.startProjection a P₀ u = F.startRows a e u := by
  have hd := diagonal_mul_diagonal_inv (v := fun r : Fin (k + n) ↦ a u r.castSucc)
    fun r ↦ hpos u _
  simp only [StraightFrame.startRows, StraightFrame.dividedRows, StraightFrame.startProjection,
    StraightFrame.scaledRead_eq, Matrix.mul_assoc,
    ← Matrix.mul_assoc (diagonal fun r : Fin (k + n) ↦ a u r.castSucc), hd, Matrix.one_mul]
  rw [← Matrix.mul_assoc (LinearMap.toMatrix' _) (P₀ u), ← Matrix.mul_assoc (F.rows u),
    ← Matrix.mul_assoc (F.rows u) (LinearMap.toMatrix' _) (P₀ u), hrows u, Matrix.mul_assoc]

end StraightFrame

end TangleGeneral.Higher

end
