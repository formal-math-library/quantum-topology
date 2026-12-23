import Canon.TangleGeneral.Higher.Proofs.Birth.DualPath
import Canon.TangleGeneral.Higher.Proofs.Birth.StraightFrame

/-!
# Frames from dual framings and products

Centres, planes holding dual framings, rows inverting them and products give straight frames in
orthonormal coordinates of the split products: the axis is the last vector of the framing and the
form a convex combination of a model at a small scale and a multiple of one at another scale which
the slopes allow.  So along a path of framings, rows and products every time gives a frame of a
straight move, whose height at the time zero has a formula without coordinates.

## Main definitions

* `TangleGeneral.Higher.DualFields`: the fields.
* `TangleGeneral.Higher.IsDualFields R₀ F`: their hypotheses.
* `TangleGeneral.Higher.DualFields.frame`: **the straight frame.**

## Main results

* `TangleGeneral.Higher.IsDualFields.isStraightFrame_frame`: **it is one.**
* `TangleGeneral.Higher.IsDualFields.timedHeight_frame`: **its height.**
-/

open Matrix Set HigherBord
open scoped ContDiff

noncomputable section

-- The model forms are valued in spaces of matrices, as in the file of the path.
set_option maxSynthPendingDepth 3

namespace TangleGeneral.Higher

variable {k n i l : ℕ}

/-- **Framings, rows and products of births at parameters**, with planes, centres, profiles and
the numbers of the forms. -/
structure DualFields (k n i l : ℕ) where
  /-- The points of the axes. -/
  centre : (Fin (l + 1) → ℝ) → Fin (k + n) → ℝ
  /-- The planes. -/
  plane : (Fin (l + 1) → ℝ) → (Fin (k + n) → ℝ) →L[ℝ] (Fin (k + n) → ℝ)
  /-- The dual framings. -/
  framing : (Fin (l + 1) → ℝ) → Matrix (Fin (k + n)) (Fin (i + 1)) ℝ
  /-- The rows. -/
  rows : (Fin (l + 1) → ℝ) → Matrix (Fin (i + 1)) (Fin (k + n)) ℝ
  /-- The products before they are split. -/
  product : (Fin (l + 1) → ℝ) → Matrix (Fin (k + n)) (Fin (k + n)) ℝ
  /-- The profiles. -/
  profile : ℝ × (Fin (l + 1) → ℝ) → ℝ
  /-- The small scales. -/
  scale : (Fin (l + 1) → ℝ) → ℝ
  /-- The factors of the forms at the small scales. -/
  factor : (Fin (l + 1) → ℝ) → ℝ
  /-- The other scales. -/
  endScale : (Fin (l + 1) → ℝ) → ℝ
  /-- The factors there. -/
  endFactor : (Fin (l + 1) → ℝ) → ℝ
  /-- The shares of the other forms. -/
  share : (Fin (l + 1) → ℝ) → ℝ

namespace DualFields

variable (F : DualFields k n i l)

/-- The split products. -/
def splitForm (u : Fin (l + 1) → ℝ) : Matrix (Fin (k + n)) (Fin (k + n)) ℝ :=
  splitProduct (F.framing u) (F.rows u) (F.product u)

/-- The rows in their coordinates. -/
def readRows (u : Fin (l + 1) → ℝ) : Matrix (Fin (i + 1)) (Fin (k + n)) ℝ :=
  F.rows u * orthoBasis (F.splitForm u)

/-- **The straight frame**: the axis is the dual vector of the last row, the form the convex
combination of the models. -/
def frame : StraightFrame k n i l where
  centre := F.centre
  plane := F.plane
  read u := orthoRead (F.splitForm u)
  lift u := orthoLift (F.splitForm u)
  rows := F.readRows
  axis u := dualRow (F.readRows u) (Fin.last i)
  form u := (1 - F.share u) • (F.factor u •
      birthModelForm (F.scale u) (F.readRows u) (dualRow (F.readRows u) (Fin.last i))) +
    F.share u • (F.endFactor u •
      birthModelForm (F.endScale u) (F.readRows u) (dualRow (F.readRows u) (Fin.last i)))
  profile := F.profile
  model := F.profile
  scale := F.scale
  weight _ := 1

/-- The slopes in the coordinates. -/
def readSlopes {ι : Type*} (R₀ : ι → Matrix (Fin (i + 1)) (Fin (k + n)) ℝ)
    (u : Fin (l + 1) → ℝ) (a : ι) : Matrix (Fin (i + 1)) (Fin (k + n)) ℝ :=
  R₀ a * orthoBasis (F.splitForm u)

end DualFields

/-- **The hypotheses of the fields**, for slopes `R₀`: smooth fields, framings in the planes
inverted by the rows, on which the slopes pair positively, inner products, small scales and
allowed forms at the other ones. -/
structure IsDualFields {ι : Type*} [Fintype ι]
    (R₀ : ι → Matrix (Fin (i + 1)) (Fin (k + n)) ℝ) (F : DualFields k n i l) : Prop where
  /-- The centres are smooth. -/
  contDiff_centre : ContDiff ℝ ∞ F.centre
  /-- The planes form a field. -/
  isPlaneField : IsPlaneField F.plane
  /-- The framings are smooth. -/
  contDiff_framing : ∀ a b, ContDiff ℝ ∞ fun u ↦ F.framing u a b
  /-- So are the rows. -/
  contDiff_rows : ∀ a b, ContDiff ℝ ∞ fun u ↦ F.rows u a b
  /-- And the products. -/
  contDiff_product : ∀ a b, ContDiff ℝ ∞ fun u ↦ F.product u a b
  /-- And the profiles. -/
  contDiff_profile : ContDiff ℝ ∞ F.profile
  /-- And the small scales. -/
  contDiff_scale : ContDiff ℝ ∞ F.scale
  /-- And their factors. -/
  contDiff_factor : ContDiff ℝ ∞ F.factor
  /-- And the other scales. -/
  contDiff_endScale : ContDiff ℝ ∞ F.endScale
  /-- And the factors. -/
  contDiff_endFactor : ContDiff ℝ ∞ F.endFactor
  /-- And the shares. -/
  contDiff_share : ContDiff ℝ ∞ F.share
  /-- The products are inner products. -/
  posDef : ∀ u, (F.product u).PosDef
  /-- The rows invert the framings. -/
  rows_framing : ∀ u, F.rows u * F.framing u = 1
  /-- The framings are in the planes. -/
  plane_framing : ∀ (s : ExtSimplex l) z, F.plane s.1 (F.framing s.1 *ᵥ z) = F.framing s.1 *ᵥ z
  /-- The slopes pair positively on them. -/
  pairing_pos : ∀ u a z, z ≠ 0 → 0 < R₀ a *ᵥ (F.framing u *ᵥ z) ⬝ᵥ z
  /-- The scales are positive. -/
  scale_pos : ∀ u, 0 < F.scale u
  /-- They are small for the slopes. -/
  scale_le : ∀ u, F.scale u ≤ slopeScale (F.readSlopes R₀ u) (F.readRows u)
  /-- So are their factors. -/
  factor_pos : ∀ u, 0 < F.factor u
  /-- The other scales are positive. -/
  endScale_pos : ∀ u, 0 < F.endScale u
  /-- The factors are positive. -/
  endFactor_pos : ∀ u, 0 < F.endFactor u
  /-- The shares are shares. -/
  share_mem : ∀ u, F.share u ∈ Icc (0 : ℝ) 1
  /-- Where the other forms have a share the slopes allow them. -/
  end_allowed : ∀ u a, F.share u ≠ 0 → IsSlopeForm (F.readSlopes R₀ u a) (F.readRows u)
    (birthModelForm (F.endScale u) (F.readRows u) (dualRow (F.readRows u) (Fin.last i)))
  /-- The profiles have inflections. -/
  inflected : ∀ u, ∃ x₀, IsInflectedProfile (fun X ↦ F.profile (X, u)) x₀

namespace IsDualFields

variable {ι : Type*} [Fintype ι] {R₀ : ι → Matrix (Fin (i + 1)) (Fin (k + n)) ℝ}
  {F : DualFields k n i l} (h : IsDualFields R₀ F)
include h

/-- The split products are inner products. -/
theorem posDef_splitForm (u : Fin (l + 1) → ℝ) : (F.splitForm u).PosDef :=
  posDef_splitProduct (h.posDef u)

/-- They are smooth. -/
theorem contDiff_splitForm (a b : Fin (k + n)) : ContDiff ℝ ∞ fun u ↦ F.splitForm u a b := by
  simp only [DualFields.splitForm, splitProduct, Matrix.add_apply, Matrix.mul_apply,
    Matrix.transpose_apply, Matrix.sub_apply]
  have hP : ∀ a b, ContDiff ℝ ∞ fun u ↦ ∑ c, F.framing u a c * F.rows u c b := fun a b ↦
    ContDiff.sum fun c _ ↦ (h.contDiff_framing a c).mul (h.contDiff_rows c b)
  exact (ContDiff.sum fun c _ ↦ (ContDiff.sum fun e _ ↦ (hP e a).mul
      (h.contDiff_product e c)).mul (hP c b)).add
    (ContDiff.sum fun c _ ↦ (ContDiff.sum fun e _ ↦ (contDiff_const.sub (hP e a)).mul
      (h.contDiff_product e c)).mul (contDiff_const.sub (hP c b)))

/-- The rows in the coordinates are smooth. -/
theorem contDiff_readRows (a : Fin (i + 1)) (b : Fin (k + n)) :
    ContDiff ℝ ∞ fun u ↦ F.readRows u a b := by
  simp only [DualFields.readRows, Matrix.mul_apply]
  exact ContDiff.sum fun c _ ↦ (h.contDiff_rows a c).mul
    (contDiff_orthoBasis h.contDiff_splitForm h.posDef_splitForm c b)

/-- The slopes pair positively with them. -/
theorem pairsPositively (u : Fin (l + 1) → ℝ) (a : ι) :
    PairsPositively (F.readSlopes R₀ u a) (F.readRows u) :=
  pairsPositively_orthoBasis (h.posDef u) (h.rows_framing u) (h.pairing_pos u a)

/-- They are independent. -/
theorem isUnit_det (u : Fin (l + 1) → ℝ) : IsUnit (F.readRows u * (F.readRows u)ᵀ).det :=
  (orthoBasis_span (h.posDef u) (h.rows_framing u)).1

/-- The axes are smooth. -/
theorem contDiff_axis (a : Fin (k + n)) :
    ContDiff ℝ ∞ fun u ↦ dualRow (F.readRows u) (Fin.last i) a :=
  contDiff_iff_contDiffAt.2 fun u ↦ by
    have hB : ∀ a b, ContDiffAt ℝ ∞ (fun u ↦ F.readRows u a b) u :=
      fun a b ↦ (h.contDiff_readRows a b).contDiffAt
    simp only [dualRow, mulVec, dotProduct, Matrix.transpose_apply]
    exact ContDiffAt.sum fun c _ ↦ (hB c a).mul (ContDiffAt.sum fun e _ ↦
      (contDiffAt_inv_apply (contDiffAt_mul_apply hB fun a b ↦ hB b a) (h.isUnit_det u) c e).mul
        contDiffAt_const)

/-- Models at smooth scales are smooth. -/
theorem contDiff_model {ε : (Fin (l + 1) → ℝ) → ℝ} (hε : ContDiff ℝ ∞ ε) (a b : Fin (k + n)) :
    ContDiff ℝ ∞ fun u ↦
      birthModelForm (ε u) (F.readRows u) (dualRow (F.readRows u) (Fin.last i)) a b :=
  contDiff_iff_contDiffAt.2 fun u ↦ by
    have hB : ∀ a b, ContDiffAt ℝ ∞ (fun u ↦ F.readRows u a b) u :=
      fun a b ↦ (h.contDiff_readRows a b).contDiffAt
    have hv : ∀ a, ContDiffAt ℝ ∞ (fun u ↦ dualRow (F.readRows u) (Fin.last i) a) u :=
      fun a ↦ (h.contDiff_axis a).contDiffAt
    have hi : ∀ a b, ContDiffAt ℝ ∞ (fun u ↦ (F.readRows u * (F.readRows u)ᵀ)⁻¹ a b) u :=
      contDiffAt_inv_apply (contDiffAt_mul_apply hB fun a b ↦ hB b a) (h.isUnit_det u)
    have hBv : ∀ c, ContDiffAt ℝ ∞
        (fun u ↦ (F.readRows u *ᵥ dualRow (F.readRows u) (Fin.last i)) c) u := fun c ↦ by
      simp only [mulVec, dotProduct]
      exact ContDiffAt.sum fun e _ ↦ (hB c e).mul (hv e)
    simp only [birthModelForm, slopeModel, rowProjection, Matrix.add_apply, Matrix.sub_apply,
      Matrix.smul_apply, smul_eq_mul, vecMulVec_apply]
    refine ((contDiffAt_const.sub (contDiffAt_mul_apply
      (contDiffAt_mul_apply (fun a b ↦ hB b a) hi) hB a b)).sub
        (hε.contDiffAt.mul (contDiffAt_mul_apply (fun a b ↦ hB b a) hB a b))).add ?_
    have hBv' : ∀ c, ContDiffAt ℝ ∞
        (fun u ↦ ∑ e, dualRow (F.readRows u) (Fin.last i) e * F.readRows u c e) u := fun c ↦
      ContDiffAt.sum fun e _ ↦ (hv e).mul (hB c e)
    have hne : F.readRows u *ᵥ dualRow (F.readRows u) (Fin.last i) ⬝ᵥ
        F.readRows u *ᵥ dualRow (F.readRows u) (Fin.last i) ≠ 0 := by
      rw [mulVec_dualRow (h.isUnit_det u)]
      simp
    have hcol : ∀ a, ContDiffAt ℝ ∞ (fun u ↦ ((F.readRows u)ᵀ *ᵥ
        (F.readRows u *ᵥ dualRow (F.readRows u) (Fin.last i))) a) u := fun a ↦ by
      simp only [mulVec_eq_sum, Finset.sum_apply, transpose_transpose, Pi.smul_apply,
        op_smul_eq_smul, smul_eq_mul]
      exact ContDiffAt.sum fun c _ ↦ (hBv' c).mul (hB c a)
    exact (hε.contDiffAt.div (ContDiffAt.sum fun c _ ↦ (hBv c).mul (hBv c)) hne).mul
      ((hcol a).mul (hcol b))

/-- **The frame is one of straight moves** for the slopes in its coordinates. -/
theorem isStraightFrame_frame : IsStraightFrame (F.readSlopes R₀) F.frame where
  contDiff_centre := h.contDiff_centre
  isPlaneField := h.isPlaneField
  contDiff_read := contDiff_orthoRead h.contDiff_splitForm h.posDef_splitForm
  read_lift u := orthoRead_orthoLift (h.posDef_splitForm u)
  lift_read u := orthoLift_orthoRead (h.posDef_splitForm u)
  contDiff_rows := h.contDiff_readRows
  contDiff_axis := h.contDiff_axis
  contDiff_form a b := by
    simp only [DualFields.frame, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    exact ((contDiff_const.sub h.contDiff_share).mul
      (h.contDiff_factor.mul (h.contDiff_model h.contDiff_scale a b))).add
      (h.contDiff_share.mul
        (h.contDiff_endFactor.mul (h.contDiff_model h.contDiff_endScale a b)))
  contDiff_profile := h.contDiff_profile
  contDiff_model := h.contDiff_profile
  contDiff_scale := h.contDiff_scale
  contDiff_weight := contDiff_const
  span_mem s c := by
    obtain ⟨z, hz⟩ := (orthoBasis_span (h.posDef s.1) (h.rows_framing s.1)).2.1 c
    show F.plane s.1 (orthoBasis (F.splitForm s.1) *ᵥ ((F.readRows s.1)ᵀ *ᵥ c)) =
      orthoBasis (F.splitForm s.1) *ᵥ ((F.readRows s.1)ᵀ *ᵥ c)
    rw [show orthoBasis (F.splitForm s.1) *ᵥ ((F.readRows s.1)ᵀ *ᵥ c) = F.framing s.1 *ᵥ z from hz]
    exact h.plane_framing s z
  isUnit_det := h.isUnit_det
  axis_span u := rowProjection_mulVec_dualRow (h.isUnit_det u) _
  axis_dual u := dotProduct_self_pos fun e ↦ by
    simpa [DualFields.frame, show dualRow (F.readRows u) (Fin.last i) = 0 from e] using
      congrFun (mulVec_dualRow (h.isUnit_det u) (Fin.last i)) (Fin.last i)
  axis_rise u a := ((h.pairsPositively u a).dualRow_mem_slopeCone).2.1
  isAligned u := by
    have hv : rowProjection (F.readRows u) *ᵥ dualRow (F.readRows u) (Fin.last i) =
      dualRow (F.readRows u) (Fin.last i) := rowProjection_mulVec_dualRow (h.isUnit_det u) _
    have hv0 : dualRow (F.readRows u) (Fin.last i) ≠ 0 := fun e ↦ by
      simpa [e] using congrFun (mulVec_dualRow (h.isUnit_det u) (Fin.last i)) (Fin.last i)
    exact convex_setOf_isAlignedBirthForm _ _
      ((isAlignedBirthForm_birthModelForm (h.scale_pos u) (h.isUnit_det u) hv hv0).smul
        (h.factor_pos u))
      ((isAlignedBirthForm_birthModelForm (h.endScale_pos u) (h.isUnit_det u) hv hv0).smul
        (h.endFactor_pos u)) (sub_nonneg.2 (h.share_mem u).2) (h.share_mem u).1
      (sub_add_cancel 1 _)
  isSlopeForm u a := by
    have hs := isSlopeForm_birthModelForm (h.pairsPositively u) a (h.scale_pos u) (h.scale_le u)
      (dualRow (F.readRows u) (Fin.last i))
    show IsSlopeForm _ (F.readRows u) _
    by_cases hc : F.share u = 0
    · simpa [DualFields.frame, hc] using hs.smul (h.factor_pos u)
    · exact convex_setOf_isSlopeForm _ _ (hs.smul (h.factor_pos u))
        ((h.end_allowed u a hc).smul (h.endFactor_pos u))
        (sub_nonneg.2 (h.share_mem u).2) (h.share_mem u).1 (sub_add_cancel 1 _)
  scale_pos := h.scale_pos
  scale_le := h.scale_le
  weight_pos _ := one_pos
  inflected u := (h.inflected u).imp fun _ hx ↦ ⟨hx, hx, Iff.rfl⟩

/-- **Its height at the time zero**: the profile of the axis coordinate, and the squares across
the framing along the kernel of the rows and those of the rows but the last. -/
theorem timedHeight_frame (ax : Fin (k + n)) (y : Fin (k + n) → ℝ) (s : ExtSimplex l) :
    F.frame.timedHeight ax (fun _ ↦ 0) (y, s.1) = F.profile (y ax, s.1) +
      1 / 2 *
        (((1 - F.share s.1) * F.factor s.1 + F.share s.1 * F.endFactor s.1) *
            ((y - F.centre s.1 - (F.framing s.1 * F.rows s.1) *ᵥ (y - F.centre s.1)) ⬝ᵥ
              F.product s.1 *ᵥ
                (y - F.centre s.1 - (F.framing s.1 * F.rows s.1) *ᵥ (y - F.centre s.1))) -
          ((1 - F.share s.1) * (F.factor s.1 * F.scale s.1) +
              F.share s.1 * F.endFactor s.1 * F.endScale s.1) *
            (F.rows s.1 *ᵥ (y - F.centre s.1) ⬝ᵥ F.rows s.1 *ᵥ (y - F.centre s.1) -
              (F.rows s.1 *ᵥ (y - F.centre s.1)) (Fin.last i) *
                (F.rows s.1 *ᵥ (y - F.centre s.1)) (Fin.last i))) := by
  rw [StraightFrame.timedHeight_zero]
  have hH := fun ε ↦ orthoRead_birthModelForm (h.posDef s.1) (h.rows_framing s.1) ε (Fin.last i)
    (y - F.centre s.1)
  simp only [DualFields.frame, DualFields.readRows, DualFields.splitForm, add_mulVec, smul_mulVec,
    dotProduct_add, dotProduct_smul, smul_eq_mul] at hH ⊢
  simp only [hH]
  ring

end IsDualFields

end TangleGeneral.Higher

end
