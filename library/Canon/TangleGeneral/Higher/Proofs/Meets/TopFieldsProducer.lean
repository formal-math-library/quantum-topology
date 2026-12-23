import Canon.TangleGeneral.Higher.Proofs.Meets.TopFraming
import Canon.TangleGeneral.Higher.Proofs.Meets.TopLiftProduct
import Canon.TangleGeneral.Higher.Proofs.Meets.TopStraightFrame

/-!
# Fields at the end at the top axis

Planes with frames in a meet, axes in them of unit coordinate along the axis, products and forms
give fields of straight frames at the top axis: the framing is that at the end and the product is
grown along the axis until it pairs the axis positively with the last vector of the framing, which
rises along the axis as the coordinates are unchanged in one of the slopes.

## Main definitions

* `TangleGeneral.Higher.TopFields.withEndFraming F b D L δ`: **the fields at the end.**
* `TangleGeneral.Higher.IsTopEndFields g F D L δ`: what is asked of them.

## Main results

* `TangleGeneral.Higher.IsTopEndFields.isTopFields`: **they are fields of straight frames.**
* `TangleGeneral.Higher.topEndFraming_last_axis_pos`: the last vector rises along the axis.
* `TangleGeneral.Higher.TopFields.frame_fixed_congr`: **the frames see one parameter alone.**
-/

open Matrix Set HigherBord CobordismGeneral
open scoped ContDiff

noncomputable section

namespace TangleGeneral.Higher

variable {k n l : ℕ}

/-- At the top axis the rows with times read the coordinates of the slopes in their order. -/
theorem topSlopeMatrix_mulVec_succ (g : Matrix (Fin (k + (n + 1))) (Fin (k + (n + 1))) ℝ)
    (y : Fin (k + (n + 1)) → ℝ) (a : Fin (n + 1)) :
    (topSlopeMatrix g *ᵥ y) a.succ = (g *ᵥ y) (Fin.natAdd k a) := by
  have hq : rowCount (Fin.last (n + 1)) = n + 1 := by simp [rowCount]
  rw [show a.succ = rowIndex (Fin.last (n + 1)) (Fin.cast hq.symm a) from
      Fin.ext (by simp [rowIndex, rowCount]),
    topSlopeMatrix_mulVec]
  show (g *ᵥ y) _ = _
  exact congrArg _ (Fin.ext (by simp [slopeRow, rowCount]))

/-- The pairing of the slopes with coordinates vanishing at the row without time. -/
theorem topSlopeMatrix_mulVec_dotProduct (g : Matrix (Fin (k + (n + 1))) (Fin (k + (n + 1))) ℝ)
    (y : Fin (k + (n + 1)) → ℝ) {z : Fin (n + 2) → ℝ} (hz : z 0 = 0) :
    topSlopeMatrix g *ᵥ y ⬝ᵥ z =
      ∑ a : Fin (n + 1), (g *ᵥ y) (Fin.natAdd k a) * z a.succ := by
  rw [dotProduct, Fin.sum_univ_succ, hz, mul_zero, zero_add]
  simp only [topSlopeMatrix_mulVec_succ]

section Framing

variable (b : Bool) {D : (Fin (n + 2) → ℝ) →L[ℝ] (Fin (k + (n + 1)) → ℝ)}
  {L : (Fin (rowCount (Fin.last (n + 1))) → ℝ) →L[ℝ] (Fin (n + 2) → ℝ)}

/-- **The last vector of the framing rises along the axis** for unchanged coordinates. -/
theorem topEndFraming_last_axis_pos
    (h1 : ∀ z, z ≠ 0 → 0 < meetPairing (k := k) (Fin.last (n + 1)) 1 D L z) (δ : ℝ) :
    0 < (topEndFraming b D L δ *ᵥ Pi.single (Fin.last (n + 1)) 1) (Fin.last (k + n)) := by
  set e : Fin (n + 2) → ℝ := Pi.single (Fin.last (n + 1)) 1
  have he : e 0 = 0 := Pi.single_eq_of_ne (by simp [Fin.ext_iff]) _
  have h := timedPairing_topEndFraming b D L h1 δ (z := e)
    (fun h ↦ by simpa [e] using congrFun h (Fin.last (n + 1))) he
  have h' : 0 < topSlopeMatrix 1 *ᵥ (topEndFraming b D L δ *ᵥ e) ⬝ᵥ e := by
    refine h.trans_eq ?_
    rw [dotProduct, dotProduct, sum_rowIndex_top fun j ↦
      (topSlopeMatrix 1 *ᵥ (topEndFraming b D L δ *ᵥ e)) j * e j, he, mul_zero, zero_add]
    exact Finset.sum_congr rfl fun a _ ↦ by rw [topSlopeMatrix_mulVec]; rfl
  rw [dotProduct_single, mul_one, show Fin.last (n + 1) = (Fin.last n).succ from
    (Fin.succ_last n).symm, topSlopeMatrix_mulVec_succ, one_mulVec] at h'
  exact h'

end Framing

namespace TopFields

/-- **The fields at the end**: the framing at the end of frames and dual framings, and the product
grown along the axis for the axis and the last vector of the framing. -/
def withEndFraming (F : TopFields k (n + 1) n l) (b : Bool)
    (D : (Fin (l + 1) → ℝ) → (Fin (n + 2) → ℝ) →L[ℝ] (Fin (k + (n + 1)) → ℝ))
    (L : (Fin (l + 1) → ℝ) →
      (Fin (rowCount (Fin.last (n + 1))) → ℝ) →L[ℝ] (Fin (n + 2) → ℝ))
    (δ : (Fin (l + 1) → ℝ) → ℝ) : TopFields k (n + 1) n l :=
  { F with
    framing := fun u ↦ topEndFraming b (D u) (L u) (δ u)
    product := fun u ↦ F.product u + diagonal (Pi.single (Fin.last (k + n))
      (liftFactor (F.product u) (F.axis u)
        (topEndFraming b (D u) (L u) (δ u) *ᵥ Pi.single (Fin.last (n + 1)) 1)
        (Fin.last (k + n)))) }

/-- **The frames at two parameters are one** when the fields there are. -/
theorem frame_fixed_congr {i l' : ℕ} {ι : Type*} [Fintype ι]
    (R₀ : ι → Matrix (Fin (i + 2)) (Fin (k + n)) ℝ) {F : TopFields k n i l}
    {F' : TopFields k n i l'} {u : Fin (l + 1) → ℝ} {u' : Fin (l' + 1) → ℝ}
    (hc : F'.centre u' = F.centre u) (hP : F'.plane u' = F.plane u)
    (hL : F'.framing u' = F.framing u) (hq : F'.product u' = F.product u)
    (hv : F'.axis u' = F.axis u) (hH : F'.hessian u' = F.hessian u)
    (hg : ∀ X, F'.profile (X, u') = F.profile (X, u))
    (hm : ∀ X, F'.model (X, u') = F.model (X, u)) :
    (F'.frame R₀).fixed u' = (F.frame R₀).fixed u := by
  have hR : F'.readSlopes R₀ u' = F.readSlopes R₀ u := funext fun a ↦ by
    simp only [readSlopes, rows, hL, hq]
  simp only [frame, StraightFrame.fixed, readRows, rows, planeForm, acrossFactor,
    hR, hc, hP, hL, hq, hv, hH, hg, hm]

end TopFields

/-- **The hypotheses of fields at the end**: smooth fields, injective frames of the planes with
dual framings of the meet at positive factors, inner products, axes in the planes of unit
coordinate along the axis which rise, and symmetric forms which on the planes kill the axes and
are negative off them. -/
structure IsTopEndFields {ι : Type*}
    (g : ι → Matrix (Fin (k + (n + 1))) (Fin (k + (n + 1))) ℝ) (F : TopFields k (n + 1) n l)
    (D : (Fin (l + 1) → ℝ) → (Fin (n + 2) → ℝ) →L[ℝ] (Fin (k + (n + 1)) → ℝ))
    (L : (Fin (l + 1) → ℝ) →
      (Fin (rowCount (Fin.last (n + 1))) → ℝ) →L[ℝ] (Fin (n + 2) → ℝ))
    (δ : (Fin (l + 1) → ℝ) → ℝ) : Prop where
  /-- The centres are smooth. -/
  contDiff_centre : ContDiff ℝ ∞ F.centre
  /-- The planes form a field. -/
  isPlaneField : IsPlaneField F.plane
  /-- The frames are smooth. -/
  contDiff_dir : ContDiff ℝ ∞ D
  /-- So are the dual framings. -/
  contDiff_dual : ContDiff ℝ ∞ L
  /-- And the factors. -/
  contDiff_factor : ContDiff ℝ ∞ δ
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
  /-- The frames are injective. -/
  injective : ∀ u, Function.Injective (D u)
  /-- Their vectors are in the planes. -/
  plane_dir : ∀ (s : ExtSimplex l) z, F.plane s.1 (D s.1 z) = D s.1 z
  /-- The dual framings are those of the meet. -/
  isMeetDual : ∀ u, IsMeetDual (Fin.last (n + 1)) g (D u) (L u)
  /-- The factors are positive. -/
  factor_pos : ∀ u, 0 < δ u
  /-- The products are inner products. -/
  posDef : ∀ u, (F.product u).PosDef
  /-- The axes are in the planes. -/
  axis_mem : ∀ u, ∃ z, D u z = F.axis u
  /-- Their coordinate along the axis is one. -/
  axis_unit : ∀ u, F.axis u (Fin.last (k + n)) = 1
  /-- They rise along all slopes. -/
  axis_rise : ∀ u a, 0 < (g a *ᵥ F.axis u) (Fin.last (k + n))
  /-- The forms are symmetric. -/
  symm : ∀ u, (F.hessian u)ᵀ = F.hessian u
  /-- On the planes they kill the axes. -/
  kernel : ∀ u z, D u z ⬝ᵥ F.hessian u *ᵥ F.axis u = 0
  /-- There they are negative off the axes. -/
  neg : ∀ u z, (∀ t : ℝ, D u z ≠ t • F.axis u) → D u z ⬝ᵥ F.hessian u *ᵥ D u z < 0
  /-- The profiles have one inflection, with slopes there of one sign. -/
  inflected : ∀ u, ∃ x₀, IsInflectedProfile (fun X ↦ F.profile (X, u)) x₀ ∧
    IsInflectedProfile (fun X ↦ F.model (X, u)) x₀ ∧
      (deriv (fun X ↦ F.profile (X, u)) x₀ ≤ 0 ↔ deriv (fun X ↦ F.model (X, u)) x₀ ≤ 0)

variable {ι : Type*} [Fintype ι] {g : ι → Matrix (Fin (k + (n + 1))) (Fin (k + (n + 1))) ℝ}
  {F : TopFields k (n + 1) n l}
  {D : (Fin (l + 1) → ℝ) → (Fin (n + 2) → ℝ) →L[ℝ] (Fin (k + (n + 1)) → ℝ)}
  {L : (Fin (l + 1) → ℝ) →
    (Fin (rowCount (Fin.last (n + 1))) → ℝ) →L[ℝ] (Fin (n + 2) → ℝ)}
  {δ : (Fin (l + 1) → ℝ) → ℝ}

/-- **The fields at the end are fields of straight frames.** -/
theorem IsTopEndFields.isTopFields (h : IsTopEndFields g F D L δ) (hone : ∃ a, g a = 1)
    (b : Bool) :
    IsTopFields (fun a ↦ topSlopeMatrix (g a)) (F.withEndFraming b D L δ) := by
  obtain ⟨a₀, ha₀⟩ := hone
  have h1 : ∀ u z, z ≠ 0 → 0 < meetPairing (k := k) (Fin.last (n + 1)) 1 (D u) (L u) z :=
    fun u z hz ↦ ha₀ ▸ h.isMeetDual u a₀ z hz
  have hrange : ∀ u, LinearMap.range (topEndFraming b (D u) (L u) (δ u)).mulVecLin =
      LinearMap.range (D u).toLinearMap := fun u ↦
    range_topEndFraming b (h.injective u) (h1 u) (h.factor_pos u)
  have hplane : ∀ u z, ∃ w, D u w = topEndFraming b (D u) (L u) (δ u) *ᵥ z := fun u z ↦ by
    obtain ⟨w, hw⟩ : topEndFraming b (D u) (L u) (δ u) *ᵥ z ∈
        LinearMap.range (D u).toLinearMap := hrange u ▸ ⟨z, rfl⟩
    exact ⟨w, hw⟩
  have hcol : ∀ u, 0 < (topEndFraming b (D u) (L u) (δ u) *ᵥ
      Pi.single (Fin.last (n + 1)) 1) (Fin.last (k + n)) :=
    fun u ↦ topEndFraming_last_axis_pos b (h1 u) (δ u)
  have hframing : ∀ a c, ContDiff ℝ ∞ fun u ↦ topEndFraming b (D u) (L u) (δ u) a c :=
    fun a c ↦ contDiff_iff_contDiffAt.2 fun u ↦ contDiffAt_topEndFraming b (h.injective u) (h1 u)
      h.contDiff_dir.contDiffAt h.contDiff_dual.contDiffAt h.contDiff_factor.contDiffAt rfl a c
  exact
  { contDiff_centre := h.contDiff_centre
    isPlaneField := h.isPlaneField
    contDiff_framing := hframing
    contDiff_product := fun a c ↦ by
      simp only [TopFields.withEndFraming, Matrix.add_apply]
      refine (h.contDiff_product a c).add ?_
      simp only [diagonal_apply, Pi.single_apply]
      split_ifs
      · refine contDiff_iff_contDiffAt.2 fun u ↦ contDiffAt_liftFactor
          (fun i j ↦ (h.contDiff_product i j).contDiffAt)
          (contDiffAt_pi.2 fun i ↦ (h.contDiff_axis i).contDiffAt) (contDiffAt_pi.2 fun i ↦ ?_)
          (hcol u).ne'
        simp only [mulVec_single_one, Matrix.col_apply]
        exact (hframing i _).contDiffAt
      · exact contDiff_const
      · exact contDiff_const
    contDiff_axis := h.contDiff_axis
    contDiff_hessian := h.contDiff_hessian
    contDiff_profile := h.contDiff_profile
    contDiff_model := h.contDiff_model
    posDef := fun u ↦ (h.posDef u).add_posSemidef
      (PosSemidef.diagonal (Pi.single_nonneg.2 (liftFactor_nonneg _ _ _ _)))
    injective := fun u z hz ↦ injective_topEndFraming b (h.injective u) (h1 u) (h.factor_pos u)
      (hz.trans (mulVec_zero _).symm)
    plane_framing := fun s z ↦ by
      obtain ⟨w, hw⟩ := hplane s.1 z
      exact hw ▸ h.plane_dir s w
    pairing_pos := fun u a z hz hz₀ ↦ by
      refine (timedPairing_topEndFraming b (D u) (L u) (h.isMeetDual u a) (δ u) hz hz₀).trans_eq ?_
      rw [dotProduct, dotProduct, sum_rowIndex_top fun j ↦ (topSlopeMatrix (g a) *ᵥ
        ((F.withEndFraming b D L δ).framing u *ᵥ z)) j * z j, hz₀, mul_zero, zero_add]
      exact Finset.sum_congr rfl fun c _ ↦ by rw [topSlopeMatrix_mulVec]; rfl
    axis_mem := fun u ↦ by
      obtain ⟨z, hz⟩ := h.axis_mem u
      obtain ⟨w, hw⟩ : D u z ∈ LinearMap.range (topEndFraming b (D u) (L u) (δ u)).mulVecLin :=
        (hrange u).symm ▸ ⟨z, rfl⟩
      exact ⟨w, hw.trans hz⟩
    axis_last := fun u ↦ by
      refine (weightedDot_liftProduct_pos (⟨F.product u, h.posDef u⟩ : InnerProduct (k + (n + 1)))
        (h.axis_unit u) (hcol u)).1.trans_eq ?_
      rw [weightedDot_comm]
      rfl
    axis_rise := fun u a ↦ by
      show 0 < (topSlopeMatrix (g a) *ᵥ F.axis u) (Fin.last (n + 1))
      rw [show Fin.last (n + 1) = (Fin.last n).succ from (Fin.succ_last n).symm,
        topSlopeMatrix_mulVec_succ]
      exact h.axis_rise u a
    symm := h.symm
    kernel := fun u z ↦ by
      obtain ⟨w, hw⟩ := hplane u z
      exact hw ▸ h.kernel u w
    neg := fun u z hz ↦ by
      obtain ⟨w, hw⟩ := hplane u z
      show (topEndFraming b (D u) (L u) (δ u) *ᵥ z) ⬝ᵥ
        F.hessian u *ᵥ (topEndFraming b (D u) (L u) (δ u) *ᵥ z) < 0
      rw [← hw]
      exact h.neg u w fun t e ↦ hz t (hw.symm.trans e)
    inflected := h.inflected }

end TangleGeneral.Higher

end
