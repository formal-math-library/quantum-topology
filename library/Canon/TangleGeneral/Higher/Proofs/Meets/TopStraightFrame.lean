import Canon.TangleGeneral.Higher.Proofs.Birth.DualPath
import Canon.TangleGeneral.Higher.Proofs.Birth.StraightFrame
import Canon.TangleGeneral.Higher.Proofs.Birth.StraightScale
import Canon.TangleGeneral.Higher.Proofs.Birth.TopSlope

/-!
# Straight frames from framings of the plane at the top axis

At the top axis the plane of a birth is framed by the dual framing of all its rows, and the slopes
are asked only where the row without time vanishes.  From such a framing, a product, an axis and a
form on the plane negative off the axis comes a straight frame: the rows invert the framing and
kill what is orthogonal to the plane, the row without time reads itself at a factor so large that
the slopes pair positively on the whole plane, and across the plane the form is so large that they
allow it.  The weight undoes the scale, so on the plane the model is the profile less the squares
of all coordinates but the last.

## Main definitions

* `TangleGeneral.Higher.TopFields`: the fields.
* `TangleGeneral.Higher.IsTopFields R₀ F`: their hypotheses.
* `TangleGeneral.Higher.TopFields.frame R₀ F`: **the straight frame.**

## Main results

* `TangleGeneral.Higher.IsTopFields.isStraightFrame_frame`: **it is a frame of straight moves.**
* `TangleGeneral.Higher.IsTopFields.timedHeight_frame_zero`, `timedHeight_frame_one`: **its heights
  on the plane.**
-/

open Matrix Set HigherBord
open scoped ContDiff

noncomputable section

-- The model forms are valued in spaces of matrices, as in the file of the path.
set_option maxSynthPendingDepth 3

namespace TangleGeneral.Higher

variable {k n i l : ℕ}

/-- **Framings of planes, products, axes and forms on the planes at parameters**, the first row of
the framings without time, with centres and profiles. -/
structure TopFields (k n i l : ℕ) where
  /-- The points of the axes. -/
  centre : (Fin (l + 1) → ℝ) → Fin (k + n) → ℝ
  /-- The planes. -/
  plane : (Fin (l + 1) → ℝ) → (Fin (k + n) → ℝ) →L[ℝ] (Fin (k + n) → ℝ)
  /-- The framings. -/
  framing : (Fin (l + 1) → ℝ) → Matrix (Fin (k + n)) (Fin (i + 2)) ℝ
  /-- The products. -/
  product : (Fin (l + 1) → ℝ) → Matrix (Fin (k + n)) (Fin (k + n)) ℝ
  /-- The axes. -/
  axis : (Fin (l + 1) → ℝ) → Fin (k + n) → ℝ
  /-- The forms, read on the planes. -/
  hessian : (Fin (l + 1) → ℝ) → Matrix (Fin (k + n)) (Fin (k + n)) ℝ
  /-- The profiles. -/
  profile : ℝ × (Fin (l + 1) → ℝ) → ℝ
  /-- The profiles at the end. -/
  model : ℝ × (Fin (l + 1) → ℝ) → ℝ

namespace TopFields

variable {ι : Type*} [Fintype ι] (R₀ : ι → Matrix (Fin (i + 2)) (Fin (k + n)) ℝ)
  (F : TopFields k n i l)

/-- The rows: those inverting the framing and killing what is orthogonal to the plane. -/
def rows (u : Fin (l + 1) → ℝ) : Matrix (Fin (i + 2)) (Fin (k + n)) ℝ :=
  dualRows ((F.framing u)ᵀ * F.product u) (F.framing u)

/-- The rows in the coordinates. -/
def readRows (u : Fin (l + 1) → ℝ) : Matrix (Fin (i + 2)) (Fin (k + n)) ℝ :=
  F.rows u * orthoBasis (F.product u)

/-- The slopes in the coordinates, the row without time reading itself at its factor. -/
def readSlopes (u : Fin (l + 1) → ℝ) (a : ι) : Matrix (Fin (i + 2)) (Fin (k + n)) ℝ :=
  (R₀ a).updateRow 0 (timelessFactor (fun b ↦ R₀ b * F.framing u) • F.rows u 0) *
    orthoBasis (F.product u)

/-- The form on the framing. -/
def planeForm (u : Fin (l + 1) → ℝ) : Matrix (Fin (i + 2)) (Fin (i + 2)) ℝ :=
  (F.framing u)ᵀ * F.hessian u * F.framing u

/-- The factor across the plane. -/
def acrossFactor (u : Fin (l + 1) → ℝ) : ℝ :=
  (1 + ∑ a, ∑ b, F.planeForm u a b ^ 2) / slopeScale (F.readSlopes R₀ u) (F.readRows u)

/-- **The straight frame**: the form is the given one on the plane and a large square across it,
the scale that of the slopes and the weight twice its inverse. -/
def frame : StraightFrame k n (i + 1) l where
  centre := F.centre
  plane := F.plane
  read u := orthoRead (F.product u)
  lift u := orthoLift (F.product u)
  rows := F.readRows
  axis u := orthoRead (F.product u) (F.axis u)
  form u := F.acrossFactor R₀ u • (1 - rowProjection (F.readRows u)) +
    (F.readRows u)ᵀ * F.planeForm u * F.readRows u
  profile := F.profile
  model := F.model
  scale u := slopeScale (F.readSlopes R₀ u) (F.readRows u)
  weight u := 2 / slopeScale (F.readSlopes R₀ u) (F.readRows u)

end TopFields

/-- **The hypotheses of the fields**, for slopes `R₀`: smooth fields, injective framings in the
planes, on which the slopes pair positively where the first coordinate vanishes, inner products,
axes in the planes which rise and pair positively with the last vectors, and forms negative on the
planes off the axes, which they kill there. -/
structure IsTopFields {ι : Type*} [Fintype ι] (R₀ : ι → Matrix (Fin (i + 2)) (Fin (k + n)) ℝ)
    (F : TopFields k n i l) : Prop where
  /-- The centres are smooth. -/
  contDiff_centre : ContDiff ℝ ∞ F.centre
  /-- The planes form a field. -/
  isPlaneField : IsPlaneField F.plane
  /-- The framings are smooth. -/
  contDiff_framing : ∀ a b, ContDiff ℝ ∞ fun u ↦ F.framing u a b
  /-- And the products. -/
  contDiff_product : ∀ a b, ContDiff ℝ ∞ fun u ↦ F.product u a b
  /-- And the axes. -/
  contDiff_axis : ∀ a, ContDiff ℝ ∞ fun u ↦ F.axis u a
  /-- And the forms. -/
  contDiff_hessian : ∀ a b, ContDiff ℝ ∞ fun u ↦ F.hessian u a b
  /-- And the profiles. -/
  contDiff_profile : ContDiff ℝ ∞ F.profile
  /-- And those at the end. -/
  contDiff_model : ContDiff ℝ ∞ F.model
  /-- The products are inner products. -/
  posDef : ∀ u, (F.product u).PosDef
  /-- The framings are injective. -/
  injective : ∀ u z, F.framing u *ᵥ z = 0 → z = 0
  /-- The framings are in the planes. -/
  plane_framing : ∀ (s : ExtSimplex l) z, F.plane s.1 (F.framing s.1 *ᵥ z) = F.framing s.1 *ᵥ z
  /-- The slopes pair positively on them where the first coordinate vanishes. -/
  pairing_pos : ∀ u a z, z ≠ 0 → z 0 = 0 → 0 < R₀ a *ᵥ (F.framing u *ᵥ z) ⬝ᵥ z
  /-- The axes are in the planes. -/
  axis_mem : ∀ u, ∃ z, F.framing u *ᵥ z = F.axis u
  /-- They pair positively with the last vectors. -/
  axis_last : ∀ u,
    0 < (F.framing u *ᵥ Pi.single (Fin.last (i + 1)) 1) ⬝ᵥ F.product u *ᵥ F.axis u
  /-- They rise along all slopes. -/
  axis_rise : ∀ u a, 0 < (R₀ a *ᵥ F.axis u) (Fin.last (i + 1))
  /-- The forms are symmetric. -/
  symm : ∀ u, (F.hessian u)ᵀ = F.hessian u
  /-- On the planes they kill the axes. -/
  kernel : ∀ u z, (F.framing u *ᵥ z) ⬝ᵥ F.hessian u *ᵥ F.axis u = 0
  /-- There they are negative off the axes. -/
  neg : ∀ u z, (∀ t : ℝ, F.framing u *ᵥ z ≠ t • F.axis u) →
    (F.framing u *ᵥ z) ⬝ᵥ F.hessian u *ᵥ (F.framing u *ᵥ z) < 0
  /-- The profiles have one inflection, with slopes there of one sign. -/
  inflected : ∀ u, ∃ x₀, IsInflectedProfile (fun X ↦ F.profile (X, u)) x₀ ∧
    IsInflectedProfile (fun X ↦ F.model (X, u)) x₀ ∧
      (deriv (fun X ↦ F.profile (X, u)) x₀ ≤ 0 ↔ deriv (fun X ↦ F.model (X, u)) x₀ ≤ 0)

namespace IsTopFields

variable {ι : Type*} [Fintype ι] {R₀ : ι → Matrix (Fin (i + 2)) (Fin (k + n)) ℝ}
  {F : TopFields k n i l} (h : IsTopFields R₀ F)
include h

/-- The products on the framings are invertible. -/
theorem isUnit_det_gram (u : Fin (l + 1) → ℝ) :
    IsUnit ((F.framing u)ᵀ * F.product u * F.framing u).det :=
  isUnit_iff_isUnit_det _ |>.1 (mulVec_injective_iff_isUnit.1 fun x y e ↦ by
    refine sub_eq_zero.1 (h.injective u _ ?_)
    by_contra hne
    refine ((h.posDef u).dotProduct_mulVec_pos hne).ne' ?_
    have e' : ((F.framing u)ᵀ * F.product u * F.framing u) *ᵥ (x - y) = 0 := by
      rw [mulVec_sub, e, sub_self]
    have := congrArg ((x - y) ⬝ᵥ ·) e'
    rwa [dotProduct_zero, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec _ (F.framing u)ᵀ,
      vecMul_transpose, ← star_trivial (F.framing u *ᵥ (x - y))] at this)

/-- **The rows invert the framings.** -/
theorem rows_framing (u : Fin (l + 1) → ℝ) : F.rows u * F.framing u = 1 :=
  dualRows_mul (h.isUnit_det_gram u)

/-- The products are split along the framings and the rows. -/
theorem splitProduct_rows (u : Fin (l + 1) → ℝ) :
    splitProduct (F.framing u) (F.rows u) (F.product u) = F.product u :=
  splitProduct_eq_self (h.rows_framing u)
    (by simpa [conjTranspose_eq_transpose_of_trivial] using (h.posDef u).1.eq) fun c w hw ↦ by
    set M := (F.framing u)ᵀ * F.product u * F.framing u with hM
    have e : ((F.framing u)ᵀ * F.product u) *ᵥ w = 0 := by
      have := congrArg (M *ᵥ ·) hw
      simp only [TopFields.rows, dualRows, mulVec_zero, mulVec_mulVec] at this
      rwa [← Matrix.mul_assoc, ← hM, mul_nonsing_inv _ (h.isUnit_det_gram u), Matrix.one_mul]
        at this
    rw [← vecMul_transpose, ← dotProduct_mulVec, mulVec_mulVec, e, dotProduct_zero]

/-- **The rows in the coordinates read the rows.** -/
theorem readRows_mulVec_orthoRead (u : Fin (l + 1) → ℝ) (y : Fin (k + n) → ℝ) :
    F.readRows u *ᵥ orthoRead (F.product u) y = F.rows u *ᵥ y := by
  rw [TopFields.readRows, ← mulVec_mulVec]
  exact congrArg (F.rows u *ᵥ ·) (orthoLift_orthoRead (h.posDef u) y)

/-- **The slopes in the coordinates read the rows with time.** -/
theorem readSlopes_apply (u : Fin (l + 1) → ℝ) (a : ι) (y : Fin (k + n) → ℝ) {b : Fin (i + 2)}
    (hb : b ≠ 0) :
    (F.readSlopes R₀ u a *ᵥ orthoRead (F.product u) y) b = (R₀ a *ᵥ y) b := by
  rw [TopFields.readSlopes, ← mulVec_mulVec,
    show orthoBasis (F.product u) *ᵥ orthoRead (F.product u) y = y from
      orthoLift_orthoRead (h.posDef u) y]
  simp only [mulVec, updateRow_ne hb]

/-- The rows in the coordinates are independent. -/
theorem isUnit_det (u : Fin (l + 1) → ℝ) : IsUnit (F.readRows u * (F.readRows u)ᵀ).det := by
  have := (orthoBasis_span (h.posDef u) (h.rows_framing u)).1
  rwa [h.splitProduct_rows] at this

/-- The framing in the coordinates is fixed by the projection to the span. -/
theorem rowProjection_orthoRead (u : Fin (l + 1) → ℝ) (z : Fin (i + 2) → ℝ) :
    rowProjection (F.readRows u) *ᵥ orthoRead (F.product u) (F.framing u *ᵥ z) =
      orthoRead (F.product u) (F.framing u *ᵥ z) := by
  obtain ⟨hBN, horth, -⟩ := orthoBasis_framing (h.posDef u) (h.rows_framing u)
  have hN := (span_of_section hBN horth).2.1
  rw [h.splitProduct_rows] at hN
  rw [rowProjection, ← mulVec_mulVec, h.readRows_mulVec_orthoRead, mulVec_mulVec z (F.rows u),
    h.rows_framing, one_mulVec]
  refine (congrArg (· *ᵥ z) hN).trans ?_
  exact (mulVec_mulVec z _ _).symm

/-- The dual vector of the last row is the last vector of the framing. -/
theorem dualRow_readRows (u : Fin (l + 1) → ℝ) (b : Fin (i + 2)) :
    dualRow (F.readRows u) b = orthoRead (F.product u) (F.framing u *ᵥ Pi.single b 1) := by
  have e := (orthoBasis_span (h.posDef u) (h.rows_framing u)).2.2 b
  rw [h.splitProduct_rows] at e
  rw [← e]
  exact (orthoRead_orthoLift (h.posDef u) _).symm

/-- **The slopes pair positively with the rows.** -/
theorem pairsPositively (u : Fin (l + 1) → ℝ) (a : ι) :
    PairsPositively (F.readSlopes R₀ u a) (F.readRows u) := by
  have hp := pairsPositively_orthoBasis (h.posDef u) (h.rows_framing u)
    (R := (R₀ a).updateRow 0 (timelessFactor (fun b ↦ R₀ b * F.framing u) • F.rows u 0))
    fun z hz ↦ by
      have hB : F.rows u *ᵥ (F.framing u *ᵥ z) = z := by
        rw [mulVec_mulVec, h.rows_framing, one_mulVec]
      have := pairing_timelessFactor (T := fun b ↦ R₀ b * F.framing u) (fun b w hw hw0 ↦ by
        rw [← mulVec_mulVec]; exact h.pairing_pos u b w hw hw0) a z hz
      have e₁ := updateRow_smul_mulVec_dotProduct (R₀ a) (F.rows u) 0
        (timelessFactor fun b ↦ R₀ b * F.framing u) (F.framing u *ᵥ z)
      have e₂ := updateRow_smul_mulVec_dotProduct (R₀ a * F.framing u) 1 0
        (timelessFactor fun b ↦ R₀ b * F.framing u) z
      rw [hB] at e₁
      rw [one_mulVec, ← mulVec_mulVec] at e₂
      rw [e₁, ← e₂]
      exact this
  rwa [h.splitProduct_rows] at hp

/-- The rows are smooth. -/
theorem contDiff_rows (a : Fin (i + 2)) (b : Fin (k + n)) :
    ContDiff ℝ ∞ fun u ↦ F.rows u a b :=
  contDiff_iff_contDiffAt.2 fun u ↦ by
    have hE : ∀ a b, ContDiffAt ℝ ∞ (fun u ↦ ((F.framing u)ᵀ * F.product u) a b) u :=
      contDiffAt_mul_apply (fun a b ↦ (h.contDiff_framing b a).contDiffAt)
        fun a b ↦ (h.contDiff_product a b).contDiffAt
    exact contDiffAt_mul_apply (contDiffAt_inv_apply (contDiffAt_mul_apply hE
      fun a b ↦ (h.contDiff_framing a b).contDiffAt) (h.isUnit_det_gram u)) hE a b

/-- So are those in the coordinates. -/
theorem contDiff_readRows (a : Fin (i + 2)) (b : Fin (k + n)) :
    ContDiff ℝ ∞ fun u ↦ F.readRows u a b := by
  simp only [TopFields.readRows, Matrix.mul_apply]
  exact ContDiff.sum fun c _ ↦ (h.contDiff_rows a c).mul
    (contDiff_orthoBasis h.contDiff_product h.posDef c b)

/-- And the slopes. -/
theorem contDiff_readSlopes (a : ι) (b : Fin (i + 2)) (c : Fin (k + n)) :
    ContDiff ℝ ∞ fun u ↦ F.readSlopes R₀ u a b c := by
  simp only [TopFields.readSlopes, Matrix.mul_apply]
  refine ContDiff.sum fun e _ ↦ (ContDiff.mul ?_
    (contDiff_orthoBasis h.contDiff_product h.posDef e c))
  rcases eq_or_ne b 0 with rfl | hb
  · simp only [updateRow_self, Pi.smul_apply, smul_eq_mul]
    refine (contDiff_iff_contDiffAt.2 fun u ↦ ?_).mul (h.contDiff_rows 0 e)
    exact contDiffAt_timelessFactor (fun a b c ↦ contDiffAt_mul_apply (M := fun _ ↦ R₀ a)
      (fun _ _ ↦ contDiffAt_const) (fun b c ↦ (h.contDiff_framing b c).contDiffAt) b c)
      fun b w hw hw0 ↦ by rw [← mulVec_mulVec]; exact h.pairing_pos u b w hw hw0
  · simp only [updateRow_ne hb]
    exact contDiff_const

/-- And the scales. -/
theorem contDiff_scale :
    ContDiff ℝ ∞ fun u ↦ slopeScale (F.readSlopes R₀ u) (F.readRows u) :=
  contDiff_iff_contDiffAt.2 fun u ↦ contDiffAt_slopeScale
    (fun a b c ↦ (h.contDiff_readSlopes a b c).contDiffAt)
    (fun b c ↦ (h.contDiff_readRows b c).contDiffAt) (h.pairsPositively u)

omit h in
/-- The values of the forms: the square across the span and the form on the framing. -/
theorem dotProduct_frame_form (u : Fin (l + 1) → ℝ) (x w : Fin (k + n) → ℝ) :
    x ⬝ᵥ (F.frame R₀).form u *ᵥ w =
      F.acrossFactor R₀ u * (x ⬝ᵥ (w - rowProjection (F.readRows u) *ᵥ w)) +
        F.readRows u *ᵥ x ⬝ᵥ F.planeForm u *ᵥ (F.readRows u *ᵥ w) := by
  simp only [TopFields.frame, add_mulVec, smul_mulVec, sub_mulVec, one_mulVec, dotProduct_add,
    dotProduct_smul, smul_eq_mul]
  rw [← mulVec_mulVec w ((F.readRows u)ᵀ * F.planeForm u), ← mulVec_mulVec _ (F.readRows u)ᵀ,
    dotProduct_mulVec x (F.readRows u)ᵀ, vecMul_transpose]

omit h in
/-- The forms on the framings. -/
theorem dotProduct_planeForm (u : Fin (l + 1) → ℝ) (z w : Fin (i + 2) → ℝ) :
    z ⬝ᵥ F.planeForm u *ᵥ w = (F.framing u *ᵥ z) ⬝ᵥ F.hessian u *ᵥ (F.framing u *ᵥ w) := by
  rw [TopFields.planeForm, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec z,
    vecMul_transpose]

/-- The forms are aligned. -/
theorem isAligned (u : Fin (l + 1) → ℝ) :
    IsAlignedBirthForm (F.readRows u) (orthoRead (F.product u) (F.axis u))
      ((F.frame R₀).form u) := by
  obtain ⟨z₀, hz₀⟩ := h.axis_mem u
  have hu := h.isUnit_det u
  have hv : rowProjection (F.readRows u) *ᵥ orthoRead (F.product u) (F.axis u) =
      orthoRead (F.product u) (F.axis u) := by
    rw [← hz₀]; exact h.rowProjection_orthoRead u z₀
  have hBv : F.readRows u *ᵥ orthoRead (F.product u) (F.axis u) = z₀ := by
    rw [h.readRows_mulVec_orthoRead, ← hz₀, mulVec_mulVec, h.rows_framing, one_mulVec]
  refine ⟨?_, ?_, fun c w hw ↦ ?_, fun c hc hcv ↦ ?_, fun w hw hw' ↦ ?_⟩
  · simp [TopFields.frame, TopFields.planeForm, transpose_add, transpose_mul,
      transpose_rowProjection, h.symm u, Matrix.mul_assoc]
  · refine dotProduct_eq _ _ fun x ↦ ?_
    rw [zero_dotProduct, dotProduct_comm, dotProduct_frame_form, hv, sub_self, dotProduct_zero,
      mul_zero, zero_add, hBv, dotProduct_planeForm, hz₀]
    exact h.kernel u _
  · rw [dotProduct_frame_form, rowProjection, ← mulVec_mulVec w, hw, mulVec_zero, mulVec_zero,
      dotProduct_zero, add_zero, sub_zero, mulVec_transpose, ← dotProduct_mulVec, hw,
      dotProduct_zero, mul_zero]
  · rw [dotProduct_frame_form, rowProjection_mulVec_transpose hu, sub_self, dotProduct_zero,
      mul_zero, zero_add, dotProduct_planeForm]
    refine h.neg u _ fun t ht ↦ hc ?_
    have hz : F.readRows u *ᵥ ((F.readRows u)ᵀ *ᵥ c) = t • z₀ := by
      have := congrArg (F.rows u *ᵥ ·) ht
      simp only [mulVec_mulVec _ (F.rows u), mulVec_smul, h.rows_framing, one_mulVec] at this
      rw [this, ← hz₀, mulVec_mulVec, h.rows_framing, one_mulVec]
    have hx : (F.readRows u)ᵀ *ᵥ c - t • orthoRead (F.product u) (F.axis u) = 0 :=
      eq_zero_of_mulVec_eq_zero
        (by rw [mulVec_sub, mulVec_smul, rowProjection_mulVec_transpose hu, hv])
        (by rw [mulVec_sub, mulVec_smul, hBv, hz, sub_self])
    rw [sub_eq_zero] at hx
    rw [hx, smul_dotProduct, smul_eq_mul, mul_eq_zero] at hcv
    rcases hcv with ht0 | hv0
    · rw [hx, ht0, zero_smul]
    · rw [hx, dotProduct_self_eq_zero.1 hv0, smul_zero]
  · rw [dotProduct_frame_form, rowProjection, ← mulVec_mulVec, hw, mulVec_zero, sub_zero,
      zero_dotProduct, add_zero]
    exact mul_pos (div_pos (add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun _ _ ↦
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)) (slopeScale_pos _ _)) (dotProduct_self_pos hw')

/-- **The slopes allow the forms.** -/
theorem isSlopeForm (u : Fin (l + 1) → ℝ) (a : ι) :
    IsSlopeForm (F.readSlopes R₀ u a) (F.readRows u) ((F.frame R₀).form u) := by
  intro x hx hle
  by_contra hp
  have hu := h.isUnit_det u
  set B := F.readRows u
  set A := F.planeForm u
  set p := x - rowProjection B *ᵥ x with hpdef
  set z := B *ᵥ x
  set K := 1 + ∑ a, ∑ b, A a b ^ 2
  have hb := mulVec_sq_le (h.pairsPositively u a) (not_lt.1 hp)
  have hxp : x ⬝ᵥ p = p ⬝ᵥ p := by
    have e := dotProduct_slopeModel hu 0 x
    simp only [slopeModel, zero_smul, sub_zero, zero_mul, sub_mulVec, one_mulVec] at e
    exact e
  rw [dotProduct_frame_form, hxp] at hle
  have hA := dotProduct_mulVec_self_le A z
  have hsq : 0 ≤ (A *ᵥ z + z) ⬝ᵥ (A *ᵥ z + z) := Finset.sum_nonneg fun b _ ↦ mul_self_nonneg _
  simp only [add_dotProduct, dotProduct_add, dotProduct_comm (A *ᵥ z) z] at hsq
  have hK : 0 < K := add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hlow : -(K * (z ⬝ᵥ z)) ≤ 2 * (z ⬝ᵥ A *ᵥ z) := by
    rw [show K * (z ⬝ᵥ z) = z ⬝ᵥ z + (∑ a, ∑ b, A a b ^ 2) * (z ⬝ᵥ z) by ring]
    linarith
  have hS : slopeBound (F.readSlopes R₀ u a) B + 1 ≤ (slopeScale (F.readSlopes R₀ u) B)⁻¹ := by
    rw [slopeScale, inv_inv, add_comm]
    exact add_le_add le_rfl (Finset.single_le_sum (fun b _ ↦ slopeBound_nonneg) (Finset.mem_univ a))
  have hμ : F.acrossFactor R₀ u = K * (slopeScale (F.readSlopes R₀ u) B)⁻¹ := div_eq_mul_inv _ _
  have hp0 : p ≠ 0 := fun e ↦ hp <| by
    set c := (B * Bᵀ)⁻¹ *ᵥ (B *ᵥ x) with hc
    have hx' : x = Bᵀ *ᵥ c := by
      rw [hc, mulVec_mulVec, mulVec_mulVec, ← rowProjection]
      exact sub_eq_zero.1 e
    have hpos : 0 < F.readSlopes R₀ u a *ᵥ (Bᵀ *ᵥ c) ⬝ᵥ B *ᵥ (Bᵀ *ᵥ c) := by
      simpa only [mulVec_mulVec] using h.pairsPositively u a c fun h0 ↦ hx (by
        rw [hx', h0, mulVec_zero])
    rwa [← hx'] at hpos
  have hpp := dotProduct_self_pos hp0
  rw [hμ] at hle
  nlinarith [mul_le_mul_of_nonneg_left hS (mul_nonneg hK.le hpp.le),
    mul_le_mul_of_nonneg_left hb hK.le, mul_pos hK hpp,
    mul_nonneg (mul_nonneg hK.le hpp.le) (slopeBound_nonneg (R := F.readSlopes R₀ u a) (B := B))]

/-- **The frame is one of straight moves** for the slopes in its coordinates. -/
theorem isStraightFrame_frame : IsStraightFrame (F.readSlopes R₀) (F.frame R₀) where
  contDiff_centre := h.contDiff_centre
  isPlaneField := h.isPlaneField
  contDiff_read := contDiff_orthoRead h.contDiff_product h.posDef
  read_lift u := orthoRead_orthoLift (h.posDef u)
  lift_read u := orthoLift_orthoRead (h.posDef u)
  contDiff_rows := h.contDiff_readRows
  contDiff_axis a := (contDiff_apply ℝ ℝ a).comp
    ((contDiff_orthoRead h.contDiff_product h.posDef).clm_apply (contDiff_pi.2 h.contDiff_axis))
  contDiff_form a b := contDiff_iff_contDiffAt.2 fun u ↦ by
    have hB : ∀ a b, ContDiffAt ℝ ∞ (fun u ↦ F.readRows u a b) u :=
      fun a b ↦ (h.contDiff_readRows a b).contDiffAt
    have hA : ∀ a b, ContDiffAt ℝ ∞ (fun u ↦ F.planeForm u a b) u :=
      contDiffAt_mul_apply (contDiffAt_mul_apply
        (fun a b ↦ (h.contDiff_framing b a).contDiffAt)
        (fun a b ↦ (h.contDiff_hessian a b).contDiffAt))
        fun a b ↦ (h.contDiff_framing a b).contDiffAt
    simp only [TopFields.frame, TopFields.acrossFactor, rowProjection, Matrix.add_apply,
      Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    refine (((contDiffAt_const.add (ContDiffAt.sum fun c _ ↦ ContDiffAt.sum fun e _ ↦
      (hA c e).pow 2)).div h.contDiff_scale.contDiffAt (slopeScale_pos _ _).ne').mul
        (contDiffAt_const.sub ?_)).add
      (contDiffAt_mul_apply (contDiffAt_mul_apply (fun a b ↦ hB b a) hA) hB a b)
    exact contDiffAt_mul_apply (contDiffAt_mul_apply (fun a b ↦ hB b a)
      (contDiffAt_inv_apply (contDiffAt_mul_apply hB fun a b ↦ hB b a) (h.isUnit_det u))) hB a b
  contDiff_profile := h.contDiff_profile
  contDiff_model := h.contDiff_model
  contDiff_scale := h.contDiff_scale
  contDiff_weight := contDiff_const.div h.contDiff_scale fun u ↦ (slopeScale_pos _ _).ne'
  span_mem s c := by
    obtain ⟨z, hz⟩ := (orthoBasis_span (h.posDef s.1) (h.rows_framing s.1)).2.1 c
    rw [h.splitProduct_rows] at hz
    show F.plane s.1 (orthoBasis (F.product s.1) *ᵥ ((F.readRows s.1)ᵀ *ᵥ c)) =
      orthoBasis (F.product s.1) *ᵥ ((F.readRows s.1)ᵀ *ᵥ c)
    rw [show orthoBasis (F.product s.1) *ᵥ ((F.readRows s.1)ᵀ *ᵥ c) = F.framing s.1 *ᵥ z from hz]
    exact h.plane_framing s z
  isUnit_det := h.isUnit_det
  axis_span u := by
    obtain ⟨z, hz⟩ := h.axis_mem u
    show rowProjection (F.readRows u) *ᵥ orthoRead _ (F.axis u) = orthoRead _ (F.axis u)
    rw [← hz]
    exact h.rowProjection_orthoRead u z
  axis_dual u := by
    show 0 < dualRow (F.readRows u) (Fin.last (i + 1)) ⬝ᵥ orthoRead (F.product u) (F.axis u)
    rw [h.dualRow_readRows, orthoRead_dotProduct (h.posDef u)]
    exact h.axis_last u
  axis_rise u a := by
    show 0 < (F.readSlopes R₀ u a *ᵥ orthoRead (F.product u) (F.axis u)) (Fin.last (i + 1))
    rw [h.readSlopes_apply u a _ (Fin.last_pos.ne')]
    exact h.axis_rise u a
  isAligned := h.isAligned
  isSlopeForm := h.isSlopeForm
  scale_pos u := slopeScale_pos _ _
  scale_le u := le_rfl
  weight_pos u := div_pos two_pos (slopeScale_pos _ _)
  inflected := h.inflected

/-- **At the time zero its height on the plane** is the profile and the given form. -/
theorem timedHeight_frame_zero (ax : Fin (k + n)) (s : ExtSimplex l) {y : Fin (k + n) → ℝ}
    {z : Fin (i + 2) → ℝ} (hy : y - F.centre s.1 = F.framing s.1 *ᵥ z) :
    (F.frame R₀).timedHeight ax (fun _ ↦ 0) (y, s.1) = F.profile (y ax, s.1) +
      1 / 2 * ((F.framing s.1 *ᵥ z) ⬝ᵥ F.hessian s.1 *ᵥ (F.framing s.1 *ᵥ z)) := by
  rw [StraightFrame.timedHeight_zero, dotProduct_frame_form]
  simp only [TopFields.frame]
  rw [hy, h.rowProjection_orthoRead, sub_self, dotProduct_zero, mul_zero, zero_add,
    h.readRows_mulVec_orthoRead, mulVec_mulVec z (F.rows s.1), h.rows_framing, one_mulVec,
    dotProduct_planeForm]

/-- **At the time one it is the model on the plane**: the profile at the end less the squares of
the coordinates but the last. -/
theorem timedHeight_frame_one (ax : Fin (k + n)) (s : ExtSimplex l) {y : Fin (k + n) → ℝ}
    {z : Fin (i + 2) → ℝ} (hy : y - F.centre s.1 = F.framing s.1 *ᵥ z) :
    (F.frame R₀).timedHeight ax (fun _ ↦ 1) (y, s.1) = F.model (y ax, s.1) -
      (z ⬝ᵥ z - z (Fin.last (i + 1)) * z (Fin.last (i + 1))) := by
  rw [StraightFrame.timedHeight_one]
  have hH := orthoRead_birthModelForm (h.posDef s.1) (h.rows_framing s.1)
    (slopeScale (F.readSlopes R₀ s.1) (F.readRows s.1)) (Fin.last (i + 1)) (F.framing s.1 *ᵥ z)
  simp only [h.splitProduct_rows, ← mulVec_mulVec] at hH
  simp only [TopFields.frame, hy, smul_mulVec, dotProduct_smul, smul_eq_mul]
  rw [show F.readRows s.1 = F.rows s.1 * orthoBasis (F.product s.1) from rfl] at hH ⊢
  rw [hH, mulVec_mulVec z (F.rows s.1), h.rows_framing, one_mulVec, sub_self, zero_dotProduct]
  have := (slopeScale_pos (F.readSlopes R₀ s.1) (F.rows s.1 * orthoBasis (F.product s.1))).ne'
  field_simp
  ring

end IsTopFields

end TangleGeneral.Higher

end
