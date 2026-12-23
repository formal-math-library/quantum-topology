import Canon.TangleGeneral.Higher.Proofs.Birth.GraphValueData
import Canon.TangleGeneral.Higher.Proofs.Birth.ReleaseKeep
import Canon.TangleGeneral.Higher.Proofs.Meets.TopEndValues
import Canon.TangleGeneral.Higher.Proofs.Meets.TopMarkMove
import Canon.TangleGeneral.Higher.Proofs.Meets.TopMarkValues

/-!
# Releasing at the top axis keeps the new part at the births

A mark of a birth at the top axis whose covectors kill the vertical and whose last dual vector is
along the axis is one on the velocities along every slope, with every second derivative.  So the
graphs of fields at the top axis with such marks at their source points keep the part at the births
and its new middle while their values are released from the shears.

## Main results

* `TangleGeneral.Higher.IsTopBirthMark.hasAxisValueAt_slope`: **every slope and second
  derivative.**
* `TangleGeneral.Higher.GraphChoice.releasedShare_mem_top`: **released values keep the part.**
* `TangleGeneral.Higher.GraphChoice.releasedShare_mem_top_of_rows`: in particular for the fields
  at the time one and marks without weights reading their rows.
-/

open CategoryTheory Opposite Matrix Set Function HigherBord HigherTangle Canon.Bordism
open CobordismGeneral
open CobordismGeneral.Generation (Coord)
open TangleGeneral.Continuous
open TangleGeneral.Labels (LabelledSimplex pathStart)
open TangleGeneral.Local (Sub)
open TangleGeneral.Generation (newPart)
open scoped ContDiff

attribute [local instance] RealGrassmannian.topology

noncomputable section

-- The forms are valued in spaces of linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace TangleGeneral.Higher

variable {k n : ℕ}

section Slopes

variable {ι : Type*} {g : ι → Matrix (Fin (k + (n + 1))) (Fin (k + (n + 1))) ℝ}
  {V V' : Coord (n + 2) →L[ℝ] (Fin (k + (n + 2)) → ℝ)} {w : Mark k (n + 1)}

/-- Covectors which kill the vertical see the horizontal coordinates alone. -/
theorem covectorValues_congr_horizontal (hcov : ∀ a, w.1 a ⬝ᵥ lastUnit k (n + 1) = 0)
    (hhor : ∀ τ, horizontal k (n + 1) (V' τ) = horizontal k (n + 1) (V τ)) :
    covectorValues w V' = covectorValues w V := by
  ext a i
  have hlast : w.1 a (Fin.last (k + (n + 1))) = 0 := by
    rw [← hcov a, lastUnit, dotProduct_single, mul_one]
  show w.1 a ⬝ᵥ V' _ = w.1 a ⬝ᵥ V _
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  induction r using Fin.lastCases with
  | last => rw [show w.1 a (Fin.last (k.add (n + 1))) = 0 from hlast, zero_mul, zero_mul]
  | cast r => exact congrArg (_ * ·) (congrFun (hhor (Pi.single i 1)) r)

/-- The scaled frames see the horizontal coordinates alone. -/
theorem markFrame_congr_horizontal
    (hhor : ∀ τ, horizontal k (n + 1) (V' τ) = horizontal k (n + 1) (V τ)) (τ : Coord (n + 2)) :
    markFrame w V' τ = markFrame w V τ := by
  funext r
  simpa [markFrame, horizontal, weightScale] using
    congrArg (Real.exp (w.2.2 r.castSucc / 2) * ·) (congrFun (hhor τ) r)

/-- **A mark whose last dual vector is along the axis is one along every slope, with every second
derivative**, when its covectors kill the vertical. -/
theorem IsTopBirthMark.hasAxisValueAt_slope (h : IsTopBirthMark g V w) (hone : ∃ i, g i = 1)
    (hcov : ∀ a, w.1 a ⬝ᵥ lastUnit k (n + 1) = 0)
    (hhor : ∀ τ, horizontal k (n + 1) (V' τ) = horizontal k (n + 1) (V τ))
    (hinj : Injective fun τ ↦ horizontal k (n + 1) (V τ))
    (hcoord : ∀ τ, V τ (axisDir k (n + 1)) = τ (Fin.last (n + 1)))
    (hdual : ∃ r : ℝ, V ((covectorValues w V)⁻¹ *ᵥ Pi.single (Fin.last (n + 1)) 1) =
      r • V (Pi.single (Fin.last (n + 1)) 1))
    {f : Coord (n + 2) → ℝ} (hf : ContDiff ℝ 2 f) (hfold : IsAxisFunction f (Fin.last (n + 1)))
    (X c : ℝ) :
    HasAxisValueAt (Fin.last (n + 1))
      (IsPairClass g ((Fin.last (n + 1) : Fin (n + 2)) : ℕ)) w V' f X c := by
  set e : Coord (n + 2) := Pi.single (Fin.last (n + 1)) 1 with he
  obtain ⟨r, hr⟩ := hdual
  have hτ : (covectorValues w V)⁻¹ *ᵥ e = r • e := hinj <| by
    show horizontal k (n + 1) _ = horizontal k (n + 1) _
    rw [hr, map_smul V]
  have hΓ := covectorValues_congr_horizontal hcov hhor
  have hcoord' : ∀ τ, V' τ (axisDir k (n + 1)) = τ (Fin.last (n + 1)) := fun τ ↦
    ((apply_axisDir_eq_horizontal_last _).trans (congrFun (hhor τ) _)).trans
      ((apply_axisDir_eq_horizontal_last _).symm.trans (hcoord τ))
  have hpos : 0 < r := by
    have e₁ := axisCoord_dual_pos hone h.isTopMark
    rwa [hr, Pi.smul_apply, hcoord, he, Pi.single_eq_same, smul_eq_mul, mul_one] at e₁
  have hne : V' e (axisDir k (n + 1)) ≠ 0 := by
    rw [hcoord', he, Pi.single_eq_same]
    exact one_ne_zero
  have h' : IsTopBirthMark g V' w := by
    refine ⟨⟨hΓ ▸ h.isTopMark.det_ne_zero, fun i u hu hu₀ ↦ ?_⟩, ?_, fun i ↦ ?_⟩
    · rw [hΓ] at hu₀ ⊢
      rw [markFrame_congr_horizontal hhor]
      exact h.isTopMark.pairing_pos i u hu hu₀
    · rw [hΓ, hτ, map_smul]
      show 0 < V' e ⬝ᵥ w.2.1.1 *ᵥ (r • V' e)
      rw [mulVec_smul, dotProduct_smul, smul_eq_mul]
      exact mul_pos hpos
        (by simpa using w.2.1.2.dotProduct_mulVec_pos fun e₂ ↦ hne (congrFun e₂ _))
    · rw [markFrame_congr_horizontal hhor]
      exact h.rise_pos i
  refine h'.hasAxisValueAt_of_close hf hfold X hcoord' fun _ ↦ ?_
  rw [hΓ, hτ, map_smul]
  exact isAxisClose_smul w.2.1.2 hne hpos.ne'

end Slopes

section Rows

variable {ι : Type*} [Fintype ι] {g : ι → Matrix (Fin (k + (n + 1))) (Fin (k + (n + 1))) ℝ}
  {l : ℕ} {F : TopFields k (n + 1) n l}

omit [Fintype ι] in
/-- The forms at the time one on the framing are the negative squares of the coordinates but the
last. -/
private theorem half_atOne_hessian {u : Fin (l + 1) → ℝ} (hB : F.rows u * F.framing u = 1)
    (P : Matrix (Fin (k + (n + 1))) (Fin (k + (n + 1))) ℝ) (z : Fin (n + 2) → ℝ) :
    1 / 2 * ((F.framing u *ᵥ z) ⬝ᵥ (F.atOne P).hessian u *ᵥ (F.framing u *ᵥ z)) =
      -(z ⬝ᵥ z - z (Fin.last (n + 1)) * z (Fin.last (n + 1))) := by
  simp only [TopFields.atOne, ← mulVec_mulVec]
  rw [dotProduct_mulVec, vecMul_transpose, mulVec_mulVec z, hB, one_mulVec]
  simp only [dotProduct, mulVec_diagonal]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (Fin.last (n + 1))),
    ← Finset.add_sum_erase _ (fun b ↦ z b * z b) (Finset.mem_univ (Fin.last (n + 1))),
    Function.update_self, zero_mul, mul_zero, zero_add, add_sub_cancel_left, Finset.mul_sum,
    ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun b hb ↦ by
    rw [Function.update_of_ne (Finset.mem_erase.1 hb).1]; ring

/-- **Marks without weights which read the rows of fields at the top axis** are marks of births on
velocities over the planes, their last dual vector along the last vector of the framing. -/
theorem IsTopFields.exists_isTopBirthMark_of_rows
    (h : IsTopFields (fun a ↦ topSlopeMatrix (g a)) F) (hone : ∃ a, g a = 1)
    (u : Fin (l + 1) → ℝ) {w : Mark k (n + 1)} (hwt : w.2.2 = 0)
    (hread : ∀ x z, horizontal k (n + 1) x = F.framing u *ᵥ z → ∀ b, w.1 b ⬝ᵥ x = z b) :
    ∃ V : Coord (n + 2) →L[ℝ] (Fin (k + (n + 2)) → ℝ),
      Injective (fun τ ↦ horizontal k (n + 1) (V τ)) ∧
      (∀ τ, ∃ z, F.framing u *ᵥ z = horizontal k (n + 1) (V τ)) ∧
      (∀ τ, horizontal k (n + 1) (V τ) (Fin.last (k + n)) = τ (Fin.last (n + 1))) ∧
      (∃ r : ℝ, horizontal k (n + 1) (V (Pi.single (Fin.last (n + 1)) 1)) =
        r • F.framing u *ᵥ Pi.single (Fin.last (n + 1)) 1) ∧
      IsTopBirthMark g V w ∧ (∀ b, w.1 b ⬝ᵥ lastUnit k (n + 1) = 0) ∧
      ∃ r : ℝ, V ((covectorValues w V)⁻¹ *ᵥ Pi.single (Fin.last (n + 1)) 1) =
        r • V (Pi.single (Fin.last (n + 1)) 1) := by
  set e : Coord (n + 2) := Pi.single (Fin.last (n + 1)) 1 with he
  have he₁ : e ≠ 0 := fun e' ↦ by simpa [he] using congrFun e' (Fin.last (n + 1))
  set φ := (F.framing u *ᵥ e) (Fin.last (k + n))
  have hφ : 0 < φ := h.framing_last_axis_pos hone
  -- the change of coordinates making the coordinate along the axis the last one
  let M : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ :=
    1 + vecMulVec e (φ⁻¹ • (e - F.framing u (Fin.last (k + n))))
  have hM : ∀ τ, M *ᵥ τ =
      τ + (φ⁻¹ * (τ (Fin.last (n + 1)) - (F.framing u *ᵥ τ) (Fin.last (k + n)))) • e := fun τ ↦ by
    rw [add_mulVec, one_mulVec, vecMulVec_mulVec, op_smul_eq_smul, smul_dotProduct, sub_dotProduct,
      he, single_dotProduct, one_mul, smul_eq_mul]
    rfl
  have hMax : ∀ τ, (F.framing u *ᵥ (M *ᵥ τ)) (Fin.last (k + n)) = τ (Fin.last (n + 1)) :=
    fun τ ↦ by
      rw [hM, mulVec_add, mulVec_smul]
      show _ + φ⁻¹ * _ * φ = _
      field_simp
      ring
  have hMinj : ∀ τ, M *ᵥ τ = 0 → τ = 0 := fun τ hτ ↦ funext fun b ↦ by
    rcases eq_or_ne b (Fin.last (n + 1)) with rfl | hb
    · simpa [hτ] using (hMax τ).symm
    · simpa [hM, he, hb] using congrFun hτ b
  let V : Coord (n + 2) →L[ℝ] (Fin (k + (n + 2)) → ℝ) := LinearMap.toContinuousLinearMap
    (slopeLift (k := k) (n := n + 1) (Fin.last (k + n)) 0 * F.framing u * M).mulVecLin
  have hV : ∀ τ, horizontal k (n + 1) (V τ) = F.framing u *ᵥ (M *ᵥ τ) := fun τ ↦ by
    show horizontal k (n + 1) ((slopeLift _ 0 * F.framing u * M) *ᵥ τ) = _
    rw [← mulVec_mulVec, ← mulVec_mulVec, slopeLift_mulVec, map_add, map_smul,
      horizontal_horizontalIncl, horizontal_lastUnit, smul_zero, add_zero]
  have hΓ : ∀ τ, covectorValues w V *ᵥ τ = M *ᵥ τ := fun τ ↦ funext fun b ↦
    (covectorValues_mulVec w V τ b).trans (hread _ _ (hV τ) b)
  have hdet : IsUnit (covectorValues w V).det :=
    (isUnit_iff_isUnit_det _).1 <| mulVec_injective_iff_isUnit.1 fun τ τ' h' ↦
      sub_eq_zero.1 (hMinj _ (by rw [mulVec_sub, ← hΓ, ← hΓ, h', sub_self]))
  have hMe : M *ᵥ (φ • e) = e := by
    rw [hM, mulVec_smul]
    funext b
    show φ * e b + φ⁻¹ * (φ * e (Fin.last (n + 1)) - φ * φ) * e b = e b
    rw [show e (Fin.last (n + 1)) = 1 from Pi.single_eq_same _ _]
    field_simp
    ring
  have hdual : (covectorValues w V)⁻¹ *ᵥ e = φ • e := by
    conv_lhs => rw [← hMe, ← hΓ, mulVec_mulVec, nonsing_inv_mul _ hdet, one_mulVec]
  have hVe : horizontal k (n + 1) (V e) = φ⁻¹ • F.framing u *ᵥ e := by
    refine (hV e).trans (Eq.trans ?_ (mulVec_smul _ _ _))
    refine congrArg _ ?_
    rw [← inv_smul_smul₀ hφ.ne' (M *ᵥ e), ← mulVec_smul, hMe]
  have hframe := markFrame_apply_of_weights_eq_zero hwt V
  have hinj : ∀ τ, horizontal k (n + 1) (V τ) = 0 → τ = 0 := fun τ hτ ↦
    hMinj τ (h.injective u _ ((hV τ).symm.trans hτ))
  refine ⟨V, fun τ τ' h' ↦ sub_eq_zero.1 (hinj _ ?_), fun τ ↦ ⟨_, (hV τ).symm⟩,
    fun τ ↦ by rw [hV, hMax], ⟨_, hVe⟩, ⟨⟨hdet.ne_zero, fun i τ hτ hτ₀ ↦ ?_⟩, ?_, fun i ↦ ?_⟩,
    fun b ↦ hread _ 0 (by rw [horizontal_lastUnit, mulVec_zero]) b, φ,
    by rw [hdual, map_smul]⟩
  · rw [map_sub, map_sub]
    exact sub_eq_zero.2 h'
  · rw [hΓ] at hτ₀ ⊢
    rw [hframe, hV, ← topSlopeMatrix_mulVec_dotProduct (g i) _ hτ₀]
    exact h.pairing_pos u i _ (fun e' ↦ hτ (hMinj τ e')) hτ₀
  · rw [hdual, map_smul]
    show 0 < V e ⬝ᵥ w.2.1.1 *ᵥ (φ • V e)
    rw [mulVec_smul, dotProduct_smul, smul_eq_mul]
    exact mul_pos hφ (by
      simpa using w.2.1.2.dotProduct_mulVec_pos fun e₂ ↦ he₁ (hinj e (by rw [e₂, map_zero])))
  · rw [hframe, hVe, mulVec_smul, Pi.smul_apply, ← topSlopeMatrix_mulVec_succ, Fin.succ_last]
    exact mul_pos (inv_pos.2 hφ) ((h.atOne PosDef.one).axis_rise u i)

end Rows

variable {X : Type} [TopologicalSpace X] {π : C(X, Plane k (n + 2))}
  {d : (Fin (k + (n + 2)) → SimplexCategory)ᵒᵖ}
  {Z : ((markedTangles π (Mark k (n + 1))).obj d).Subcomplex} {S : SimplexData (Z : SSet)}
  {ax : Fin (k + (n + 1))} {ι : Type} [Fintype ι]
  {R₀ : ι → Matrix (Fin (n + 2)) (Fin (k + (n + 1))) ℝ}
  {g : ι → Matrix (Fin (k + (n + 1))) (Fin (k + (n + 1))) ℝ}

namespace GraphChoice

/-- **The data along the axes of released graphs at the top axis.** -/
theorem exists_hasMemberAxisData_releasedShare (G : GraphChoice S ax) (hone : ∃ i, g i = 1)
    {L : SimplexCategoryᵒᵖ} (w : Fin (L.unop.len + 1) → ℝ) (D : S.Data L)
    (haction : G.action = markTwistAction k (n + 1)) {F : TopFields k (n + 1) n L.unop.len}
    (hF : IsTopFields R₀ F) {a₀ : ι}
    (hR₀ : ∀ (a : Fin (n + 2)) (r : Fin (k + (n + 1))), n + 1 + 1 ≤ n + 1 + a →
      (r : ℕ) = k + (n + 1) + a - (n + 1 + 1) → ∀ y, (R₀ a₀ *ᵥ y) a = y r)
    (hax : ax = Fin.last (k + n))
    (hcentre : ∀ s : ExtSimplex L.unop.len, G.centre (fun _ ↦ 1) D s.1 = F.centre s.1)
    (hplanes : ∀ (s : ExtSimplex L.unop.len) y,
      G.plane (fun _ ↦ 1) D s.1 y = y ↔ F.plane s.1 y = y)
    (hheight : ∀ y (s : ExtSimplex L.unop.len) z, y - F.centre s.1 = F.framing s.1 *ᵥ z →
      G.height (fun _ ↦ 1) D (y, s.1) = F.profile (y ax, s.1) + 1 / 2 *
        ((F.framing s.1 *ᵥ z) ⬝ᵥ F.hessian s.1 *ᵥ (F.framing s.1 *ᵥ z)))
    (hJ : IsPlanePlaced F.centre F.plane ((F.frame R₀).timedHeight ax fun _ ↦ 0)
      (G.intervals (fun _ ↦ 1) D))
    (s : ExtSimplex L.unop.len) {a : ℝ}
    (hsrc : ∀ v, (pathStart (markProj π (Mark k (n + 1)))
        ((G.source (fun _ ↦ 1) D).label ⟨(G.point D s, s), G.point_mem _ D s⟩)).1 v = 0 ↔
      ∃ x, F.plane s.1 x = x ∧ euclidVectorL (k + (n + 2)) (slopeLift ax a *ᵥ x) = v)
    {V : Coord (n + 2) →L[ℝ] (Fin (k + (n + 2)) → ℝ)}
    (hinj : Injective fun τ ↦ horizontal k (n + 1) (V τ))
    (hplane : ∀ x, F.plane s.1 (horizontal k (n + 1) (V x)) = horizontal k (n + 1) (V x))
    (hVp : ∀ x, horizontal k (n + 1) (V x) ax = x (Fin.last (n + 1)))
    (hVe : ∃ r : ℝ, horizontal k (n + 1) (V (Pi.single (Fin.last (n + 1)) 1)) = r • F.axis s.1)
    (hmark : IsTopBirthMark g V (G.sourceMark D s))
    (hcov : ∀ b, (G.sourceMark D s).1 b ⬝ᵥ lastUnit k (n + 1) = 0)
    (hdual : ∃ r : ℝ,
      V ((covectorValues (G.sourceMark D s) V)⁻¹ *ᵥ Pi.single (Fin.last (n + 1)) 1) =
        r • V (Pi.single (Fin.last (n + 1)) 1)) :
    ∃ dom φ F' sh, IsBirthChart (l := 0) (Fin.last (n + 1))
        (memberOverPoint (planeGraphLabelled (G.isPlaneField _ D) (G.contDiff_centre _ D)
          (G.contDiff_height _ D) (G.placed _ D) G.action (G.releasedShare w D)
          (G.source (fun _ ↦ 1) D) (sectionPoints _ (G.point D) (G.point_mem (fun _ ↦ 1) D))
          fun q ↦ G.isSource (fun _ ↦ 1) D q.1.2).M s) dom φ F' sh ∧
      HasMemberAxisData (Fin.last (n + 1))
        (IsPairClass g ((Fin.last (n + 1) : Fin (n + 2)) : ℕ))
        (simplexMembers (planeGraphLabelled (G.isPlaneField _ D) (G.contDiff_centre _ D)
          (G.contDiff_height _ D) (G.placed _ D) G.action (G.releasedShare w D)
          (G.source (fun _ ↦ 1) D) (sectionPoints _ (G.point D) (G.point_mem (fun _ ↦ 1) D))
          fun q ↦ G.isSource (fun _ ↦ 1) D q.1.2) s) dom φ F' := by
  have hU : ∀ t : ExtSimplex L.unop.len, IsSourcePlane (F.plane t.1) ax
      (pathStart (markProj π (Mark k (n + 1)))
        ((G.source (fun _ ↦ 1) D).label ⟨(G.point D t, t), G.point_mem _ D t⟩)) := fun t ↦
    let hS := G.isSource (fun _ ↦ 1) D t
    ⟨hS.apply_vertical, hS.axis_ne, hS.axis_mem.imp fun u hu ↦ ⟨(hplanes t u).1 hu.1, hu.2⟩,
      fun v hv hr ↦ (hplanes t _).1 (hS.over v hv hr)⟩
  have e : planeGraphLabelled (G.isPlaneField _ D) (G.contDiff_centre _ D)
      (G.contDiff_height _ D) (G.placed _ D) G.action (G.releasedShare w D)
      (G.source (fun _ ↦ 1) D) (sectionPoints _ (G.point D) (G.point_mem (fun _ ↦ 1) D))
      (fun q ↦ G.isSource (fun _ ↦ 1) D q.1.2) =
      planeGraphLabelled hF.isStraightFrame_frame.isPlaneField
        hF.isStraightFrame_frame.contDiff_centre
        (hF.isStraightFrame_frame.contDiff_timedHeight ax fun _ ↦ 0) hJ (markTwistAction k (n + 1))
        (G.releasedShare w D) (G.source (fun _ ↦ 1) D)
        (sectionPoints _ (G.point D) (G.point_mem (fun _ ↦ 1) D)) fun q ↦ hU q.1.2 := by
    rw [planeGraphLabelled_congr (hU := fun q ↦ G.isSource (fun _ ↦ 1) D q.1.2)
      (hP' := hF.isStraightFrame_frame.isPlaneField)
      (hc' := hF.isStraightFrame_frame.contDiff_centre)
      (hh' := hF.isStraightFrame_frame.contDiff_timedHeight ax fun _ ↦ 0) (hJ' := hJ)
      (hU' := fun q ↦ hU q.1.2) (PBordSimplex.ext rfl ?_) rfl rfl rfl, haction]
    refine planeGraphSet_congr hcentre hplanes fun y t hy ↦ ?_
    obtain ⟨z, hz⟩ := hF.exists_framing_eq t hy
    exact (hheight y t z hz.symm).trans (hF.timedHeight_frame_zero ax t hz.symm).symm
  rw [e]
  exact hF.exists_hasMemberAxisData_sharedGraph hR₀ (by simp [hax]; omega) hJ _ _ _ hU hsrc
    (T := (horizontal k (n + 1)).comp V) hinj hplane hVp hVe
    (V := fun c ↦ (LinearMap.toContinuousLinearMap (slopeLift ax c).mulVecLin).comp
      ((horizontal k (n + 1)).comp V))
    (fun _ _ ↦ rfl) (A := (1 : ℝ) • halfForm (F.hessian s.1) ((horizontal k (n + 1)).comp V))
    one_pos (fun x y ↦ by rw [one_smul, one_mul, halfForm_add_flip (hF.symm s.1)])
    fun b c ↦ hmark.hasAxisValueAt_slope hone hcov
      (fun τ ↦ by
        show horizontal k (n + 1) (slopeLift ax _ *ᵥ horizontal k (n + 1) (V τ)) = _
        rw [slopeLift_mulVec, map_add, map_smul, horizontal_horizontalIncl, horizontal_lastUnit,
          smul_zero, add_zero])
      hinj (fun τ ↦ (apply_axisDir_eq_horizontal_last _).trans (hax ▸ hVp τ)) hdual
      ((contDiff_cubeFormHeight (p := Fin.last (n + 1))).comp
        (contDiff_id.prodMk contDiff_const) |>.of_le (WithTop.coe_le_coe.2 le_top))
      (hF.isAxisFunction_cubeFormHeight s hinj hplane hVe.choose_spec one_pos) _ _

section Keep

variable {B : Sub (markedTangles π (Mark k (n + 1)))}
  {P : ∀ {K : (Fin (k + (n + 2)) → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ},
    ((markedTangles π (Mark k (n + 1))).obj K).obj L → Prop}
  {hP : (newMarking π (filtrationCondition k (n + 1)
    (((Fin.last (n + 1) : Fin (n + 2)) : ℕ) + 1))).IsCentreCondition P}
  (hstep : IsCentredStep (newMarking π (filtrationCondition k (n + 1)
      (((Fin.last (n + 1) : Fin (n + 2)) : ℕ) + 1)))
    (oneNewSub π (middleCondition k (n + 1) (((Fin.last (n + 1) : Fin (n + 2)) : ℕ) + 1)) hP))
include hstep

/-- **Released values keep the part at the births and its new middle** at the top axis. -/
theorem releasedShare_mem_top (hone : ∃ i, g i = 1)
    (hπ : ∀ x, (π x).toSubmodule = basePlane 0 k (n + 2))
    (hBP : ∀ {d L} (z : ((markedTangles π (Mark k (n + 1))).obj d).obj L), B.Mem z → P z)
    (hall : B ≤ markedSub
      (filtrationCondition k (n + 1) (((Fin.last (n + 1) : Fin (n + 2)) : ℕ) + 2)) π)
    (hB : memberwiseSub (HasBirthFormNear (Fin.last (n + 1))
      (IsPairClass g ((Fin.last (n + 1) : Fin (n + 2)) : ℕ))) (fun g _ h ↦ h.restrict g) ≤ B)
    {S : SimplexData ((birthPart π (Fin.last (n + 1))
      (IsPairClass g ((Fin.last (n + 1) : Fin (n + 2)) : ℕ)) B IsStarMember d ⊓
        newPart hstep.mem_of_simplicial d :
          ((markedTangles π (Mark k (n + 1))).obj d).Subcomplex) : SSet)}
    (G : GraphChoice S ax)
    {L : SimplexCategoryᵒᵖ} (w : Fin (L.unop.len + 1) → ℝ) (D : S.Data L)
    (haction : G.action = markTwistAction k (n + 1)) {F : TopFields k (n + 1) n L.unop.len}
    (hF : IsTopFields R₀ F) {a₀ : ι}
    (hR₀ : ∀ (a : Fin (n + 2)) (r : Fin (k + (n + 1))), n + 1 + 1 ≤ n + 1 + a →
      (r : ℕ) = k + (n + 1) + a - (n + 1 + 1) → ∀ y, (R₀ a₀ *ᵥ y) a = y r)
    (hax : ax = Fin.last (k + n))
    (hcentre : ∀ s : ExtSimplex L.unop.len, G.centre (fun _ ↦ 1) D s.1 = F.centre s.1)
    (hplanes : ∀ (s : ExtSimplex L.unop.len) y,
      G.plane (fun _ ↦ 1) D s.1 y = y ↔ F.plane s.1 y = y)
    (hheight : ∀ y (s : ExtSimplex L.unop.len) z, y - F.centre s.1 = F.framing s.1 *ᵥ z →
      G.height (fun _ ↦ 1) D (y, s.1) = F.profile (y ax, s.1) + 1 / 2 *
        ((F.framing s.1 *ᵥ z) ⬝ᵥ F.hessian s.1 *ᵥ (F.framing s.1 *ᵥ z)))
    (hJ : IsPlanePlaced F.centre F.plane ((F.frame R₀).timedHeight ax fun _ ↦ 0)
      (G.intervals (fun _ ↦ 1) D))
    {slope : ExtSimplex L.unop.len → ℝ}
    (hsrc : ∀ (s : ExtSimplex L.unop.len) v, (pathStart (markProj π (Mark k (n + 1)))
        ((G.source (fun _ ↦ 1) D).label ⟨(G.point D s, s), G.point_mem _ D s⟩)).1 v = 0 ↔
      ∃ x, F.plane s.1 x = x ∧ euclidVectorL (k + (n + 2)) (slopeLift ax (slope s) *ᵥ x) = v)
    {V : ExtSimplex L.unop.len → Coord (n + 2) →L[ℝ] (Fin (k + (n + 2)) → ℝ)}
    (hinj : ∀ s, Injective fun τ ↦ horizontal k (n + 1) (V s τ))
    (hplane : ∀ s x, F.plane s.1 (horizontal k (n + 1) (V s x)) = horizontal k (n + 1) (V s x))
    (hVp : ∀ s x, horizontal k (n + 1) (V s x) ax = x (Fin.last (n + 1)))
    (hVe : ∀ s, ∃ r : ℝ,
      horizontal k (n + 1) (V s (Pi.single (Fin.last (n + 1)) 1)) = r • F.axis s.1)
    (hmark : ∀ s, IsTopBirthMark g (V s) (G.sourceMark D s))
    (hcov : ∀ s b, (G.sourceMark D s).1 b ⬝ᵥ lastUnit k (n + 1) = 0)
    (hdual : ∀ s, ∃ r : ℝ,
      V s ((covectorValues (G.sourceMark D s) (V s))⁻¹ *ᵥ Pi.single (Fin.last (n + 1)) 1) =
        r • V s (Pi.single (Fin.last (n + 1)) 1)) :
    planeGraphLabelled (G.isPlaneField _ D) (G.contDiff_centre _ D) (G.contDiff_height _ D)
        (G.placed _ D) G.action (G.releasedShare w D) (G.source (fun _ ↦ 1) D)
        (sectionPoints _ (G.point D) (G.point_mem (fun _ ↦ 1) D))
        (fun q ↦ G.isSource (fun _ ↦ 1) D q.1.2) ∈
      (birthPart π (Fin.last (n + 1)) (IsPairClass g ((Fin.last (n + 1) : Fin (n + 2)) : ℕ)) B
        IsStarMember d ⊓ newPart hstep.mem_of_simplicial d :
          ((markedTangles π (Mark k (n + 1))).obj d).Subcomplex).obj L :=
  G.releaseMem_of_data hstep hπ (Nat.succ_pos n) hBP hB hall D w fun s ↦
    G.exists_hasMemberAxisData_releasedShare hone w D haction hF hR₀ hax hcentre hplanes hheight hJ
      s (hsrc s) (hinj s) (hplane s) (hVp s) (hVe s) (hmark s) (hcov s) (hdual s)

/-- **Released values keep the part at the births and its new middle** on graphs with the heights
at the time one of fields at the top axis on their planes, for marks without weights which read
the rows. -/
theorem releasedShare_mem_top_of_rows {a₀ : ι} (hone : g a₀ = 1)
    (hπ : ∀ x, (π x).toSubmodule = basePlane 0 k (n + 2))
    (hBP : ∀ {d L} (z : ((markedTangles π (Mark k (n + 1))).obj d).obj L), B.Mem z → P z)
    (hall : B ≤ markedSub
      (filtrationCondition k (n + 1) (((Fin.last (n + 1) : Fin (n + 2)) : ℕ) + 2)) π)
    (hB : memberwiseSub (HasBirthFormNear (Fin.last (n + 1))
      (IsPairClass g ((Fin.last (n + 1) : Fin (n + 2)) : ℕ))) (fun g _ h ↦ h.restrict g) ≤ B)
    {S : SimplexData ((birthPart π (Fin.last (n + 1))
      (IsPairClass g ((Fin.last (n + 1) : Fin (n + 2)) : ℕ)) B IsStarMember d ⊓
        newPart hstep.mem_of_simplicial d :
          ((markedTangles π (Mark k (n + 1))).obj d).Subcomplex) : SSet)}
    (G : GraphChoice S ax)
    {L : SimplexCategoryᵒᵖ} (w : Fin (L.unop.len + 1) → ℝ) (D : S.Data L)
    (haction : G.action = markTwistAction k (n + 1)) {F : TopFields k (n + 1) n L.unop.len}
    (hF : IsTopFields (fun a ↦ topSlopeMatrix (g a)) F)
    (hax : (ax : ℕ) + 1 = k + (n + 1))
    (hcentre : ∀ s : ExtSimplex L.unop.len, G.centre (fun _ ↦ 1) D s.1 = F.centre s.1)
    (hplanes : ∀ s : ExtSimplex L.unop.len, G.plane (fun _ ↦ 1) D s.1 = F.plane s.1)
    (hheight : ∀ y (s : ExtSimplex L.unop.len),
      F.plane s.1 (y - F.centre s.1) = y - F.centre s.1 → G.height (fun _ ↦ 1) D (y, s.1) =
        (F.frame fun a ↦ topSlopeMatrix (g a)).timedHeight ax (fun _ ↦ 1) (y, s.1))
    {slope : ExtSimplex L.unop.len → ℝ}
    (hsrc : ∀ (s : ExtSimplex L.unop.len) v, (pathStart (markProj π (Mark k (n + 1)))
        ((G.source (fun _ ↦ 1) D).label ⟨(G.point D s, s), G.point_mem _ D s⟩)).1 v = 0 ↔
      ∃ x, F.plane s.1 x = x ∧ euclidVectorL (k + (n + 2)) (slopeLift ax (slope s) *ᵥ x) = v)
    (hwt : ∀ s, (G.sourceMark D s).2.2 = 0)
    (hcov : ∀ (s : ExtSimplex L.unop.len) x z, horizontal k (n + 1) x = F.framing s.1 *ᵥ z →
      ∀ a, (G.sourceMark D s).1 a ⬝ᵥ x = z a) :
    planeGraphLabelled (G.isPlaneField _ D) (G.contDiff_centre _ D) (G.contDiff_height _ D)
        (G.placed _ D) G.action (G.releasedShare w D) (G.source (fun _ ↦ 1) D)
        (sectionPoints _ (G.point D) (G.point_mem (fun _ ↦ 1) D))
        (fun q ↦ G.isSource (fun _ ↦ 1) D q.1.2) ∈
      (birthPart π (Fin.last (n + 1)) (IsPairClass g ((Fin.last (n + 1) : Fin (n + 2)) : ℕ)) B
        IsStarMember d ⊓ newPart hstep.mem_of_simplicial d :
          ((markedTangles π (Mark k (n + 1))).obj d).Subcomplex).obj L := by
  obtain rfl : ax = Fin.last (k + n) := Fin.ext (by simp; omega)
  have h₁ := hF.atOne (P := 1) PosDef.one
  have hheight₁ : ∀ y (s : ExtSimplex L.unop.len) z,
      y - F.centre s.1 = F.framing s.1 *ᵥ z → G.height (fun _ ↦ 1) D (y, s.1) =
        F.model (y (Fin.last (k + n)), s.1) + 1 / 2 *
          ((F.framing s.1 *ᵥ z) ⬝ᵥ (F.atOne 1).hessian s.1 *ᵥ (F.framing s.1 *ᵥ z)) :=
    fun y s z hz ↦ by
      rw [hheight y s (by rw [hz, hF.plane_framing]), hF.timedHeight_frame_one _ s hz,
        half_atOne_hessian (hF.rows_framing s.1), sub_eq_add_neg]
  have hJ : IsPlanePlaced (F.atOne 1).centre (F.atOne 1).plane
      (((F.atOne 1).frame fun a ↦ topSlopeMatrix (g a)).timedHeight (Fin.last (k + n)) fun _ ↦ 0)
      (G.intervals (fun _ ↦ 1) D) :=
    (G.placed _ D).congr_on_planes h₁.isPlaneField (G.contDiff_height _ D)
      (h₁.isStraightFrame_frame.contDiff_timedHeight _ _) (fun u ↦ (hcentre u).symm)
      (fun u ↦ (hplanes u).symm) fun y u hy ↦ by
        obtain ⟨z, hz⟩ := h₁.exists_framing_eq u hy
        exact (h₁.timedHeight_frame_zero _ u hz.symm).trans (hheight₁ y u z hz.symm).symm
  choose V hinj hplane hVp hVe hmark hcov₀ hdual using fun s : ExtSimplex L.unop.len ↦
    hF.exists_isTopBirthMark_of_rows ⟨a₀, hone⟩ s.1 (hwt s) (hcov s)
  exact G.releasedShare_mem_top hstep ⟨a₀, hone⟩ hπ hBP hall hB w D haction h₁
    (fun b r hb hr y ↦ by rw [hone]; exact topSlopeMatrix_one_mulVec_timed hb hr y) rfl hcentre
    (fun s y ↦ by rw [hplanes s]; rfl) hheight₁ hJ hsrc hinj
    (fun s x ↦ by
      obtain ⟨z, hz⟩ := hplane s x
      rw [← hz]
      exact hF.plane_framing s z)
    hVp hVe hmark hcov₀ hdual

end Keep

end GraphChoice

end TangleGeneral.Higher

end
