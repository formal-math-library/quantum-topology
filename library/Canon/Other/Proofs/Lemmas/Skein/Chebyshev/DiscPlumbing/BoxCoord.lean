import Canon.Other.Proofs.Lemmas.Manifold.Orientation.Local
import Canon.Other.Proofs.Lemmas.Manifold.ThickenedOrientation
import Canon.Other.Proofs.Lemmas.Skein.Homotopy.PositiveEmbedding
import Canon.Other.Proofs.Lemmas.Skein.TwicePuncturedDisc.Deformation

/-!
# Coordinates of the crossing cube on the thickened disc

The affine map that inverts the window of the crossing in the twice-punctured disc is smooth,
injective and orientation preserving on the whole thickened disc, and along the straight part of
the squeezed figure eight it returns the coordinates of the closed crossing.
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Real Set Module Filter

namespace Canon.Skein.DiscPlumbing

open Closure TwicePuncturedDisc Skein.Torus

/-- The linear part of `boxCoord`. -/
def boxLinear : (ℝ × ℝ) × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => pt (3 / holeScale * v.1.1) (10 * v.1.2) (8 * v.2)
      map_add' := fun v w => by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun c v => by ext i; fin_cases i <;> simp <;> ring }

/-- The coordinates of the cube of the crossing, extended affinely to the thickened disc. -/
def boxCoord (x : twicePuncturedDisc × openUnitInterval) : EuclideanSpace ℝ (Fin 3) :=
  boxLinear ((x.1 : ℝ × ℝ), (x.2 : ℝ) - 1 / 2)

lemma boxCoord_apply (x : twicePuncturedDisc × openUnitInterval) :
    boxCoord x = pt (3 / holeScale * (x.1 : ℝ × ℝ).1) (10 * (x.1 : ℝ × ℝ).2)
      (8 * ((x.2 : ℝ) - 1 / 2)) := rfl

lemma contMDiff_boxCoord : ContMDiff discModel (𝓡 3) ∞ boxCoord := by
  have h1 : ContMDiff discModel 𝓘(ℝ, ℝ × ℝ) ∞
      fun x : twicePuncturedDisc × openUnitInterval => (x.1 : ℝ × ℝ) :=
    (contMDiff_subtype_val (I := 𝓘(ℝ, ℝ × ℝ)) (n := ∞) (U := twicePuncturedDisc)).comp contMDiff_fst
  have h2 : ContMDiff discModel 𝓘(ℝ) ∞
      fun x : twicePuncturedDisc × openUnitInterval => (x.2 : ℝ) :=
    (contMDiff_subtype_val (I := 𝓘(ℝ)) (n := ∞) (U := openUnitInterval)).comp contMDiff_snd
  have h3 : ContMDiff discModel 𝓘(ℝ) ∞
      fun x : twicePuncturedDisc × openUnitInterval => (x.2 : ℝ) - 1 / 2 :=
    (contDiff_id.sub contDiff_const).contMDiff.comp h2
  exact boxLinear.contDiff.contMDiff.comp (h1.prodMk_space h3)

lemma boxCoord_injective : Function.Injective boxCoord := fun x y h => by
  rw [boxCoord_apply, boxCoord_apply, pt_eq_iff] at h
  have := holeScale_pos
  refine Prod.ext (Subtype.ext (Prod.ext ?_ ?_)) (Subtype.ext ?_)
  · exact mul_left_cancel₀ (by positivity) h.1
  · linarith [h.2.1]
  · linarith [h.2.2]

/-- The differential is the linear part. -/
lemma differential_boxCoord (x : twicePuncturedDisc × openUnitInterval) :
    differential discModel (𝓡 3) boxCoord x = boxLinear := by
  have h1 : HasMFDerivAt discModel 𝓘(ℝ, ℝ × ℝ)
      (fun y : twicePuncturedDisc × openUnitInterval => (y.1 : ℝ × ℝ)) x
      (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ) := by
    have h := ((contMDiff_subtype_val
        (I := 𝓘(ℝ, ℝ × ℝ)) (n := ∞) (U := twicePuncturedDisc)).mdifferentiableAt
      (by simp) (x := x.1)).hasMFDerivAt
    rw [mfderiv_opens_val] at h
    exact h.comp x (hasMFDerivAt_fst x)
  have h2 : HasMFDerivAt discModel 𝓘(ℝ)
      (fun y : twicePuncturedDisc × openUnitInterval => (y.2 : ℝ) - 1 / 2) x
      (ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ) := by
    have h := ((contMDiff_subtype_val
        (I := 𝓘(ℝ)) (n := ∞) (U := openUnitInterval)).mdifferentiableAt
      (by simp) (x := x.2)).hasMFDerivAt
    rw [mfderiv_opens_val] at h
    have h' := h.comp x (hasMFDerivAt_snd (I := 𝓘(ℝ, ℝ × ℝ)) (I' := 𝓘(ℝ)) x)
    exact ((hasFDerivAt_id (x.2 : ℝ)).sub_const (1 / 2)).hasMFDerivAt.comp x h'
  have h3 : HasMFDerivAt discModel 𝓘(ℝ, (ℝ × ℝ) × ℝ)
      (fun y : twicePuncturedDisc × openUnitInterval => ((y.1 : ℝ × ℝ), (y.2 : ℝ) - 1 / 2)) x
      (ContinuousLinearMap.id ℝ ((ℝ × ℝ) × ℝ)) := ⟨h1.1.prodMk h2.1, h1.2.prodMk h2.2⟩
  exact (boxLinear.hasFDerivAt.hasMFDerivAt.comp x h3).mfderiv

/-- On the cube the coordinates invert the chart of the crossing. -/
lemma boxCoord_crossChart {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ modelBox) :
    boxCoord (crossChart p) = p := by
  have hb : ∀ k, squash (p k) = p k := Window.mem_box_squash hp
  have h1 : ((crossChart p).1 : ℝ × ℝ) = crossWindow.angles (squash (p 0)) (squash (p 1)) :=
    congrArg Prod.fst (congrFun val_crossChart p)
  have h2 : ((crossChart p).2 : ℝ) = Window.height (squash (p 2)) :=
    coe_toHeight (Window.height_mem (squash_abs_lt _))
  rw [boxCoord_apply, h1, h2, crossWindow_angles, hb, hb, hb, Window.height]
  conv_rhs => rw [exists_pt p]
  have := holeScale_pos.ne'
  rw [pt_eq_iff]
  exact ⟨by field_simp, by ring, by ring⟩

/-- The thickened disc is oriented the same way at all points. -/
lemma orient_thickening (x : twicePuncturedDisc × openUnitInterval) :
    (thickeningOrientation TwicePuncturedDisc.orientation).orient x =
      (thickeningOrientation TwicePuncturedDisc.orientation).orient (crossChart 0) := by
  have hd : ∀ v, TwicePuncturedDisc.orientation.orient v = planeOrientation := fun v => by
    have hp := isOrientationPreserving_val v
    rw [show differential 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (Subtype.val : twicePuncturedDisc → ℝ × ℝ) v =
      ContinuousLinearMap.id ℝ _ from mfderiv_opens_val _ _] at hp
    exact ((preservesOrientation_id _).unique hp).trans rfl
  show prodOrientation (TwicePuncturedDisc.orientation.orient x.1) (heightOrientation.orient x.2) =
    prodOrientation (TwicePuncturedDisc.orientation.orient (crossChart 0).1)
      (heightOrientation.orient (crossChart 0).2)
  rw [hd, hd, heightOrientation_orient, heightOrientation_orient]
  rfl

/-- The coordinates preserve orientations. -/
lemma isOrientationPreserving_boxCoord :
    IsOrientationPreserving (thickeningOrientation TwicePuncturedDisc.orientation)
      (standardOrientation 3) boxCoord := by
  have hopen : IsOpen modelBox := by
    simp only [modelBox, ofPred_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_lt (by fun_prop) continuous_const
  have h0 : (0 : EuclideanSpace ℝ (Fin 3)) ∈ modelBox := fun i => by simp
  have hid : boxCoord ∘ crossChart =ᶠ[𝓝 0] id := by
    filter_upwards [hopen.mem_nhds h0] with p hp using boxCoord_crossChart hp
  have h := PreservesOrientationAt.of_comp_right
    (isPositiveEmbedding_crossChart.isOrientationPreserving 0)
    (PreservesOrientationAt.congr (preservesOrientationAt_id 0) hid)
    (contMDiff_boxCoord.mdifferentiableAt (by simp))
    (contMDiff_crossChart.mdifferentiableAt (by simp))
  intro x
  unfold PreservesOrientationAt at h
  rw [differential_boxCoord] at h ⊢
  rw [orient_thickening x]
  exact h

/-- Along the straight part of the squeezed figure eight the coordinates are those of the closed
crossing. -/
lemma boxCoord_kinkPoint {t z : ℝ} (ht : sn t ^ 2 < 1 / 8) (hz : |z| < 3) :
    boxCoord (toDisc (kinkCurve 0 t), toHeight (Window.height z)) =
      pt (ucoord t) (wcoord t) z := by
  have hu : |ucoord t / 3| ≤ 1 := by
    rw [← sq_le_one_iff_abs_le_one, div_pow, ucoord_sq, gsq_of_le (by linarith)]
    nlinarith [sq_nonneg (sn t)]
  rw [boxCoord_apply, coe_toDisc ((isDiscLink_kinkCurve unitInterval.zero_mem).mem 0 t),
    coe_toHeight (Window.height_mem hz), pt_eq_iff]
  have := holeScale_pos.ne'
  refine ⟨?_, ?_, by rw [Window.height]; ring⟩
  · simp only [kinkCurve, squeezeX, squash_eq_self hu]
    field_simp
    ring
  · simp only [kinkCurve, wcoord]
    ring

/-- The coordinates send the upward vector of length `1/8` to the vertical one. -/
lemma boxLinear_up : boxLinear ((0, 1 / 8) : (ℝ × ℝ) × ℝ) = vertical := by
  show pt (3 / holeScale * (0 : ℝ × ℝ).1) (10 * (0 : ℝ × ℝ).2) (8 * (1 / 8)) = vertical
  ext i
  fin_cases i <;> simp [vertical]

/-- The coordinates carry the squeezed framed points of the straight part to vertical ones. -/
lemma tangentMap_boxCoord_kinkPoint {t z : ℝ} (ht : sn t ^ 2 < 1 / 8) (hz : |z| < 3) :
    tangentMap discModel (𝓡 3) boxCoord (discPoint (1 / 8) (kinkCurve 0 t) (Window.height z)) =
      ⟨pt (ucoord t) (wcoord t) z, vertical⟩ := by
  refine Bundle.TotalSpace.ext (boxCoord_kinkPoint ht hz) (heq_of_eq ?_)
  show differential discModel (𝓡 3) boxCoord _ ((0, 1 / 8) : (ℝ × ℝ) × ℝ) = _
  rw [differential_boxCoord]
  exact boxLinear_up

end Canon.Skein.DiscPlumbing

end
