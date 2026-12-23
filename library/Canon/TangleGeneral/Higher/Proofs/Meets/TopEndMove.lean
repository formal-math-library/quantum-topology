import Canon.TangleGeneral.Higher.Proofs.Meets.TopEndChart
import Canon.TangleGeneral.Higher.Proofs.Meets.TopEndMark

/-!
# The move of marks to the end at the top axis

Over fields at the end a mark in the class of the births at the velocities of the chart, without
weights, moves to the mark at the end through marks in the class, when the determinants of their
covectors agree in sign.  The move is a formula in the parameter, the slope, the mark and the time.

## Main definitions

* `TangleGeneral.Higher.topEndMove F b D L δ u a w t`: **the mark on the way.**

## Main results

* `TangleGeneral.Higher.IsTopEndFields.topEndMove_of_nonpos`, `topEndMove_of_one_le`: its ends.
* `TangleGeneral.Higher.IsTopEndFields.isTopBirthMark_topEndMove`: **it stays in the class.**
* `TangleGeneral.Higher.IsTopEndFields.continuous_topEndMove`: **continuity.**
-/

open Matrix Set CobordismGeneral
open CobordismGeneral.Generation (Coord)

noncomputable section

namespace TangleGeneral.Higher

variable {k n l : ℕ}

/-- **The mark on the way to the end**: the path of marks through the vector killed by the rows
with times, at the velocities of the chart. -/
def topEndMove (F : TopFields k (n + 1) n l) (b : Bool)
    (D : (Fin (l + 1) → ℝ) → (Fin (n + 2) → ℝ) →L[ℝ] (Fin (k + (n + 1)) → ℝ))
    (L : (Fin (l + 1) → ℝ) →
      (Fin (rowCount (Fin.last (n + 1))) → ℝ) →L[ℝ] (Fin (n + 2) → ℝ))
    (δ : (Fin (l + 1) → ℝ) → ℝ) (u : Fin (l + 1) → ℝ) (a : ℝ) (w : Mark k (n + 1)) (t : ℝ) :
    Mark k (n + 1) :=
  let V := topEndVelocity b (D u) (L u) (δ u) (F.axis u) a
  topMarkPath V (topKilledVector V b (D u)) w
    (topEndMark V ((F.withEndFraming b D L δ).rows u) w) t

namespace IsTopEndFields

variable {ι : Type*} [Fintype ι] {g : ι → Matrix (Fin (k + (n + 1))) (Fin (k + (n + 1))) ℝ}
  {F : TopFields k (n + 1) n l}
  {D : (Fin (l + 1) → ℝ) → (Fin (n + 2) → ℝ) →L[ℝ] (Fin (k + (n + 1)) → ℝ)}
  {L : (Fin (l + 1) → ℝ) →
    (Fin (rowCount (Fin.last (n + 1))) → ℝ) →L[ℝ] (Fin (n + 2) → ℝ)}
  {δ : (Fin (l + 1) → ℝ) → ℝ} (h : IsTopEndFields g F D L δ) (hone : ∃ i, g i = 1) (b : Bool)
include h hone

section Point

variable (u : Fin (l + 1) → ℝ) (a : ℝ) {w : Mark k (n + 1)}

omit [Fintype ι] in
/-- Over the velocities: injectivity, the planes, the axis and the killed vector. -/
theorem topEndVelocity_spec (hw : w.2.2 = 0) :
    let V := topEndVelocity b (D u) (L u) (δ u) (F.axis u) a
    Function.Injective (fun τ ↦ horizontal k (n + 1) (V τ)) ∧
      (∀ τ, ∃ z, (F.withEndFraming b D L δ).framing u *ᵥ z = horizontal k (n + 1) (V τ)) ∧
      horizontal k (n + 1) (V (Pi.single (Fin.last (n + 1)) 1)) = F.axis u ∧
      topKilledVector V b (D u) ≠ 0 ∧ ∀ i, g i = 1 → ∀ c : Fin (n + 1),
        (g i *ᵥ markFrame w V (topKilledVector V b (D u))) (Fin.natAdd k c) = 0 := by
  intro V
  obtain ⟨i, hi⟩ := id hone
  have h1 : ∀ z, z ≠ 0 → 0 < meetPairing (k := k) (Fin.last (n + 1)) 1 (D u) (L u) z :=
    fun z hz ↦ hi ▸ h.isMeetDual u i z hz
  obtain ⟨hinj, hmem, honto, haxis⟩ := topEndChart_spec (b := b) (h.injective u) h1 (h.factor_pos u)
    (h.axis_mem u) (h.axis_unit u)
  have e : (fun τ ↦ horizontal k (n + 1) (V τ)) =
      fun τ ↦ topEndChart b (D u) (L u) (δ u) (F.axis u) *ᵥ τ :=
    funext (horizontal_topEndVelocity _ _ _ _ _ a)
  have hinj' : Function.Injective fun τ ↦ horizontal k (n + 1) (V τ) := e ▸ hinj
  have hline : ∃ τ, horizontal k (n + 1) (V τ) = topAxisVector b (D u) := by
    obtain ⟨τ, hτ⟩ := honto (Pi.single 0 (δ u)⁻¹)
    refine ⟨τ, (congrFun e τ).trans (hτ.trans ?_)⟩
    rw [topEndFraming_mulVec, show ((Pi.single 0 (δ u)⁻¹ : Fin (n + 2) → ℝ) ∘
        rowIndex (Fin.last (n + 1))) = 0 from funext fun c ↦ by simp [rowIndex_top_ne_zero],
      map_zero, map_zero, add_zero, Pi.single_eq_same, inv_mul_cancel₀ (h.factor_pos u).ne',
      one_smul]
  obtain ⟨hξ, hker⟩ := topKilledVector_spec b (h.injective u) h1 hinj' hline hw
  refine ⟨hinj', fun τ ↦ (congrFun e τ) ▸ hmem τ, (congrFun e _).trans haxis, hξ,
    fun j hj c ↦ ?_⟩
  rw [hj]
  exact hker c

/-- **The mark at the end is in the class.** -/
theorem isTopBirthMark_end (hw : w.2.2 = 0) :
    IsTopBirthMark g (topEndVelocity b (D u) (L u) (δ u) (F.axis u) a)
      (topEndMark (topEndVelocity b (D u) (L u) (δ u) (F.axis u) a)
        ((F.withEndFraming b D L δ).rows u) w) := by
  obtain ⟨hinj, hplane, haxis, -⟩ := h.topEndVelocity_spec hone b u a hw
  exact (h.isTopFields hone b).isTopBirthMark_topEndMark hinj hplane hone hw haxis (h.axis_unit u)

variable (hw : w.2.2 = 0)
  (hmark : IsTopBirthMark g (topEndVelocity b (D u) (L u) (δ u) (F.axis u) a) w)
include hw hmark

/-- **The move starts at the mark.** -/
theorem topEndMove_of_nonpos {t : ℝ} (ht : t ≤ 0) : topEndMove F b D L δ u a w t = w := by
  obtain ⟨-, -, -, hξ, hker⟩ := h.topEndVelocity_spec hone b u a hw
  obtain ⟨i, hi⟩ := id hone
  exact topMarkPath_of_nonpos hmark (h.isTopBirthMark_end hone b u a hw) rfl hξ (hker i hi) ht

/-- **It ends at the mark at the end.** -/
theorem topEndMove_of_one_le {t : ℝ} (ht : 1 ≤ t) :
    topEndMove F b D L δ u a w t =
      topEndMark (topEndVelocity b (D u) (L u) (δ u) (F.axis u) a)
        ((F.withEndFraming b D L δ).rows u) w := by
  obtain ⟨-, -, -, hξ, hker⟩ := h.topEndVelocity_spec hone b u a hw
  obtain ⟨i, hi⟩ := id hone
  exact topMarkPath_of_one_le hmark (h.isTopBirthMark_end hone b u a hw) rfl hξ (hker i hi) ht

/-- **It stays in the class**, for covectors with determinants of one sign. -/
theorem isTopBirthMark_topEndMove
    (hsign : 0 < (covectorValues w (topEndVelocity b (D u) (L u) (δ u) (F.axis u) a)).det *
      (covectorValues (topEndMark (topEndVelocity b (D u) (L u) (δ u) (F.axis u) a)
        ((F.withEndFraming b D L δ).rows u) w)
          (topEndVelocity b (D u) (L u) (δ u) (F.axis u) a)).det) (t : ℝ) :
    IsTopBirthMark g (topEndVelocity b (D u) (L u) (δ u) (F.axis u) a)
      (topEndMove F b D L δ u a w t) := by
  obtain ⟨-, -, haxis, hξ, hker⟩ := h.topEndVelocity_spec hone b u a hw
  obtain ⟨i, hi⟩ := id hone
  refine hmark.topMarkPath (h.isTopBirthMark_end hone b u a hw) rfl hξ (hker i hi) hone ?_ hsign t
  refine (apply_axisDir_eq_horizontal_last _).trans ?_
  rw [haxis, h.axis_unit]

end Point

/-- **The moves are continuous** in parameter, slope, mark and time. -/
theorem continuous_topEndMove {Y : Type*} [TopologicalSpace Y] {uy : Y → Fin (l + 1) → ℝ}
    {ay ty : Y → ℝ} {wy : Y → Mark k (n + 1)} (hu : Continuous uy) (ha : Continuous ay)
    (hwy : Continuous wy) (hty : Continuous ty) (hw : ∀ y, (wy y).2.2 = 0)
    (hmark : ∀ y, IsTopBirthMark g
      (topEndVelocity b (D (uy y)) (L (uy y)) (δ (uy y)) (F.axis (uy y)) (ay y)) (wy y))
    (hsign : ∀ y, 0 < (covectorValues (wy y)
        (topEndVelocity b (D (uy y)) (L (uy y)) (δ (uy y)) (F.axis (uy y)) (ay y))).det *
      (covectorValues (topEndMark
          (topEndVelocity b (D (uy y)) (L (uy y)) (δ (uy y)) (F.axis (uy y)) (ay y))
          ((F.withEndFraming b D L δ).rows (uy y)) (wy y))
        (topEndVelocity b (D (uy y)) (L (uy y)) (δ (uy y)) (F.axis (uy y)) (ay y))).det) :
    Continuous fun y ↦ topEndMove F b D L δ (uy y) (ay y) (wy y) (ty y) := by
  obtain ⟨i, hi⟩ := id hone
  have hT := h.isTopFields hone b
  have hP : ∀ r c, Continuous fun y ↦ topEndFraming b (D (uy y)) (L (uy y)) (δ (uy y)) r c :=
    fun r c ↦ (hT.contDiff_framing r c).continuous.comp hu
  have hline : Continuous fun y ↦ topAxisVector b (D (uy y)) := continuous_pi fun r ↦ by
    refine ((hP r 0).div (h.contDiff_factor.continuous.comp hu)
      fun y ↦ (h.factor_pos _).ne').congr fun y ↦ ?_
    have := (h.factor_pos (uy y)).ne'
    simp only [Pi.div_apply, Function.comp_apply, topEndFraming, Matrix.of_apply, if_pos]
    field_simp
  have hE : Continuous fun y ↦ topEndRead b (D (uy y)) :=
    continuous_const.matrix_updateRow 0 ((continuous_const (y := 3 * ((n : ℝ) + 2))).smul hline)
  have hPm : Continuous fun y ↦ topEndFraming b (D (uy y)) (L (uy y)) (δ (uy y)) :=
    continuous_matrix hP
  have haxis : Continuous fun y ↦ F.axis (uy y) :=
    (contDiff_pi.2 h.contDiff_axis).continuous.comp hu
  have hchart : Continuous fun y ↦
      topEndChart b (D (uy y)) (L (uy y)) (δ (uy y)) (F.axis (uy y)) :=
    (hPm.matrix_mul (continuous_inv_of_forall_isUnit_det (hE.matrix_mul hPm) fun y ↦
      isUnit_det_topEndRead_mul b (h.injective _) (fun z hz ↦ hi ▸ h.isMeetDual _ i z hz)
        (h.factor_pos _))).matrix_mul
      (continuous_const.matrix_updateCol _ (hE.matrix_mulVec haxis))
  have hV : Continuous fun y ↦
      topEndVelocity b (D (uy y)) (L (uy y)) (δ (uy y)) (F.axis (uy y)) (ay y) := by
    refine continuous_clm_apply.2 fun τ ↦ ?_
    have hx : Continuous fun y ↦
        topEndChart b (D (uy y)) (L (uy y)) (δ (uy y)) (F.axis (uy y)) *ᵥ τ :=
      hchart.matrix_mulVec continuous_const
    refine (((horizontalIncl k (n + 1)).continuous.comp hx).add
      ((ha.mul ((continuous_apply (Fin.last (k + n))).comp hx)).smul
        (continuous_const (y := lastUnit k (n + 1))))).congr fun y ↦ ?_
    refine (slopeLift_mulVec (n := n + 1) (Fin.last (k + n)) (ay y) _).symm.trans ?_
    exact mulVec_mulVec _ _ _
  have hspec := fun y ↦ h.topEndVelocity_spec hone b (uy y) (ay y) (hw y)
  have hξ : Continuous fun y ↦ topKilledVector
      (topEndVelocity b (D (uy y)) (L (uy y)) (δ (uy y)) (F.axis (uy y)) (ay y)) b
      (D (uy y)) := by
    refine Continuous.clm_apply (continuous_iff_continuousAt.2 fun y ↦ ?_) hline
    exact ContinuousAt.comp (g := leftInverse) (continuousAt_leftInverse (hspec y).1)
      (continuous_const.clm_comp hV).continuousAt
  have hend := fun y ↦ h.isTopBirthMark_end hone b (uy y) (ay y) (hw y)
  have hB : Continuous fun y ↦ (F.withEndFraming b D L δ).rows (uy y) :=
    continuous_matrix fun r c ↦ (hT.contDiff_rows r c).continuous.comp hu
  have hcov : Continuous (fun y ↦ (fun c ↦ horizontalIncl k (n + 1)
      ((F.withEndFraming b D L δ).rows (uy y) c), (wy y).2) : Y → Mark k (n + 1)) :=
    (continuous_pi fun c ↦
      (horizontalIncl k (n + 1)).continuous.comp ((continuous_apply c).comp hB)).prodMk hwy.snd
  have hw' : Continuous fun y ↦ topEndMark
      (topEndVelocity b (D (uy y)) (L (uy y)) (δ (uy y)) (F.axis (uy y)) (ay y))
      ((F.withEndFraming b D L δ).rows (uy y)) (wy y) :=
    hcov.fst.prodMk (continuous_topLiftMark hV hwy hcov (fun y ↦ (hend y).isUnit_det)
      fun y ↦ (axisCoord_dual_pos hone (hend y).isTopMark).ne').snd
  exact continuous_topMarkPath (i := i) hV hξ hwy hw' hty hmark hend (fun _ ↦ rfl)
    (fun y ↦ (hspec y).2.2.2.1)
    (fun y ↦ (hspec y).2.2.2.2 i hi)
    hone hsign

end IsTopEndFields

end TangleGeneral.Higher

end
