import Canon.Other.Proofs.Lemmas.Skein.StatedTurn.Turn
import Canon.Other.Proofs.Lemmas.Skein.Bigon.Profiles

/-!
# Segments with turning framings

In a column through which a stated tangle runs straight, the framing of the segment may turn by
any angle that is a number of full turns near both faces. Where such an angle rests at full turns,
a smaller column has again a straight segment, and one more turn there adds to the angle.
-/

noncomputable section

open Real Set Filter
open scoped Manifold ContDiff Topology

namespace Canon.Skein

open LineKink
open Bigon (wideRamp wideWeight)

/-- A smooth angle that is a number of full turns outside the middle half. -/
structure IsTurnAngle (θ : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ θ
  turns : ∀ σ, 1 / 2 ≤ |σ| → ∃ k : ℤ, θ σ = k * (2 * π)

/-- Angles that differ by full turns give the same framing. -/
lemma twistFrame_add_int (θ : ℝ) (k : ℤ) : twistFrame (θ + k * (2 * π)) = twistFrame θ := by
  ext i
  fin_cases i <;> simp [twistFrame, sin_add_int_mul_two_pi, cos_add_int_mul_two_pi]

/-- A number of full turns gives the vertical framing. -/
lemma twistFrame_int (k : ℤ) : twistFrame (k * (2 * π)) = vertical := by
  rw [← zero_add ((k : ℝ) * (2 * π)), twistFrame_add_int]
  ext i
  fin_cases i <;> simp [twistFrame, vertical]

/-- The segment of half length `1 / 128` about `σ₀` on the axis, stretched over the unit. -/
def segmentPoint (σ₀ : ℝ) (p : Space) : Space :=
  !₂[p 0, σ₀ + wideRamp (p 1) / 128, p 2]

/-- The same change of coordinates in the plane. -/
def segmentPlane (σ₀ : ℝ) (v : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  !₂[v 0, σ₀ + wideRamp (v 1) / 128]

/-- The change of coordinates is smooth. -/
lemma contDiff_segmentPoint (σ₀ : ℝ) : ContDiff ℝ ∞ (segmentPoint σ₀) := by
  have := Bigon.contDiff_wideRamp
  exact contDiff_euclidean.2 fun i => by fin_cases i <;> simp [segmentPoint] <;> fun_prop

/-- The change of coordinates in the plane is smooth. -/
lemma contDiff_segmentPlane (σ₀ : ℝ) : ContDiff ℝ ∞ (segmentPlane σ₀) := by
  have := Bigon.contDiff_wideRamp
  exact contDiff_euclidean.2 fun i => by fin_cases i <;> simp [segmentPlane] <;> fun_prop

/-- The change of coordinates leaves vectors across the axis. -/
lemma fderiv_segmentPoint (σ₀ : ℝ) (p : Space) {v : Space} (hv : v 1 = 0) :
    fderiv ℝ (segmentPoint σ₀) p v = v := by
  have h : HasFDerivAt (segmentPoint σ₀)
      ((EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearMap.comp (ContinuousLinearMap.pi
        ![EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3),
          (wideWeight (p 1) / 128) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3),
          EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)])) p := by
    refine hasFDerivWithinAt_univ.1 (hasFDerivWithinAt_euclidean.2 fun i => ?_)
    fin_cases i
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt.hasFDerivWithinAt.congr_fderiv
        (by ext; simp)
    · exact ((((Bigon.hasDerivAt_wideRamp _).div_const 128).const_add σ₀).comp_hasFDerivAt p
        (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).hasFDerivAt).hasFDerivWithinAt.congr_fderiv
          (by ext x; simp)
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt.hasFDerivWithinAt.congr_fderiv
        (by ext; simp)
  rw [h.fderiv]
  ext i
  fin_cases i <;> simp [hv]

/-- A positive chart read over a shorter segment of the axis is positive. -/
lemma IsPositivePlaneChart.comp_segmentPlane {F : Type*} [TopologicalSpace F]
    [ChartedSpace (EuclideanHalfSpace 2) F] [IsManifold (𝓡∂ 2) ∞ F]
    {o : ManifoldOrientation (𝓡∂ 2) F} {ψ : EuclideanSpace ℝ (Fin 2) → F}
    (hψ : IsPositivePlaneChart o ψ) (σ₀ : ℝ) : IsPositivePlaneChart o (ψ ∘ segmentPlane σ₀) := by
  have hs := contDiff_segmentPlane σ₀
  refine StatedClosed.isPositivePlaneChart_of_isOrientationPreserving (hψ.2.1.comp hs.contMDiff)
    (hψ.1.injective.comp fun a b e => ?_) fun v => ?_
  · have e0 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) => x 0) e
    have e1 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) => x 1) e
    simp [segmentPlane] at e0 e1
    refine PiLp.ext fun i => ?_
    fin_cases i
    exacts [e0, Bigon.strictMono_wideRamp.injective e1]
  refine PreservesOrientationAt.comp (o' := standardOrientation 2)
    (StatedClosed.IsPositivePlaneChart.isOrientationPreserving hψ _) ?_
    (hψ.2.1.mdifferentiableAt (by simp)) (hs.contMDiff.mdifferentiableAt (by simp))
  set L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    LinearMap.toContinuousLinearMap
      (Matrix.toLpLin 2 2 (Matrix.diagonal ![1, wideWeight (v 1) / 128]))
  have hd : HasFDerivAt (segmentPlane σ₀) L v := by
    refine hasFDerivWithinAt_univ.1 (hasFDerivWithinAt_euclidean.2 fun i => ?_)
    fin_cases i
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt.hasFDerivWithinAt.congr_fderiv
        (by ext x; simp [L, Matrix.toLpLin_apply, Matrix.mulVec_diagonal])
    · exact ((((Bigon.hasDerivAt_wideRamp _).div_const 128).const_add σ₀).comp_hasFDerivAt v
        (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt).hasFDerivWithinAt.congr_fderiv
        (by ext x; simp [L, Matrix.toLpLin_apply, Matrix.mulVec_diagonal])
  unfold PreservesOrientationAt
  rw [show differential (𝓡 2) (𝓡 2) (segmentPlane σ₀) v = L from
    (mfderiv_eq_fderiv ..).trans hd.fderiv]
  refine (preservesOrientation_self_iff_det_pos _ _).2 ?_
  have := Bigon.wideWeight_pos (v 1)
  simp [L, this]

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] {χ : EuclideanSpace ℝ (Fin 2) → F} {c r σ₀ : ℝ}

omit [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F] [IsManifold (𝓡∂ 2) ∞ F] in
/-- The column over the shorter segment. -/
lemma windowMap_segmentPlane (p : Space) :
    windowMap (χ ∘ segmentPlane σ₀) (fun _ => c) r p =
      windowMap χ (fun _ => c) r (segmentPoint σ₀ p) := by
  simp only [windowMap, Function.comp_apply]
  refine Prod.ext (congrArg χ ?_) (by simp [segmentPoint])
  ext i; fin_cases i <;> simp [segmentPlane, segmentPoint, planePoint]

omit [IsManifold (𝓡∂ 2) ∞ F] in
/-- Framed points of the column over the shorter segment, with vectors across the axis. -/
lemma columnFramed_segmentPlane (hχ : IsPlaneChartMap χ) {p v : Space} (hv : v 1 = 0) :
    columnFramed (χ ∘ segmentPlane σ₀) c r (p, v) = columnFramed χ c r (segmentPoint σ₀ p, v) := by
  have hA := contDiff_segmentPoint σ₀
  have he : windowMap (χ ∘ segmentPlane σ₀) (fun _ => c) r =
      windowMap χ (fun _ => c) r ∘ segmentPoint σ₀ := funext windowMap_segmentPlane
  show tangentMap (𝓡 3) thickeningModel _ ⟨p, v⟩ = _
  rw [he, tangentMap_comp_at _
    ((contMDiff_windowMap hχ contDiff_const).mdifferentiableAt (by simp))
    (hA.contMDiff.mdifferentiableAt (by simp))]
  refine congrArg (tangentMap (𝓡 3) thickeningModel _)
    (Bundle.TotalSpace.ext rfl (heq_of_eq ?_))
  show mfderiv (𝓡 3) (𝓡 3) (segmentPoint σ₀) p v = v
  rw [mfderiv_eq_fderiv]
  exact fderiv_segmentPoint σ₀ p hv

/-- The axis of the shorter segment lies on the axis. -/
lemma segmentPoint_axis (τ : ℝ) : segmentPoint σ₀ (axis τ) = axis (σ₀ + wideRamp τ / 128) := by
  ext i; fin_cases i <;> simp [segmentPoint, axis]

/-- The shorter column lies in the column. -/
lemma segmentPoint_mem (hσ : |σ₀| ≤ 1 / 2) {p : Space} (hp : p ∈ modelBox) :
    segmentPoint σ₀ p ∈ modelBox := by
  intro i
  fin_cases i
  · simpa [segmentPoint] using hp 0
  · have h1 := abs_lt.1 (hp 1)
    simp [segmentPoint, Bigon.wideRamp_of_abs_le (x := p 1) (by linarith [hp 1])]
    obtain ⟨a, b⟩ := abs_le.1 hσ
    exact abs_lt.2 ⟨by linarith, by linarith⟩
  · simpa [segmentPoint] using hp 2

namespace IsColumnTrack

variable [T2Space F] {T : StatedTangle F}
  (W : IsColumnTrack χ c r modelBox axisCurve T.toTangle) {θ θ' : ℝ → ℝ}
include W

/-- The tangle with the framing of the segment turned by the angle. -/
def twisted (hθ : IsTurnAngle θ) : StatedTangle F :=
  W.replaced (isLocalFamily_retwist hθ.smooth hθ.smooth fun σ h => ⟨rfl, hθ.turns σ h⟩) 0

/-- The framed points with a turning framing. -/
theorem support_twisted (hθ : IsTurnAngle θ) : (W.twisted hθ).support =
    {p ∈ T.support | p.proj ∉ windowMap χ (fun _ => c) r '' modelBox} ∪
      (fun σ => columnFramed χ c r (axis σ, twistFrame (θ σ))) '' Ioo (-1) 1 := by
  rw [twisted, replaced, moved, IsTrack.support_moved]
  congr 1
  refine image_congr fun σ _ => ?_
  simp [retwist, smoothTransition.zero]

/-- Turning keeps the signed ends. -/
theorem statedEnds_twisted (hθ : IsTurnAngle θ) : (W.twisted hθ).statedEnds = T.statedEnds := by
  rw [twisted, replaced, moved, IsTrack.statedEnds_moved]

/-- Without turns the framed points are those of the tangle. -/
theorem support_twisted_of_forall (hθ : IsTurnAngle θ)
    (h : ∀ σ ∈ Ioo (-1 : ℝ) 1, ∃ k : ℤ, θ σ = k * (2 * π)) :
    (W.twisted hθ).support = T.support := by
  rw [support_twisted, W.support_eq, image_image]
  congr 1
  · ext p
    constructor
    · rintro ⟨h1 | ⟨σ, hσ, rfl⟩, h2⟩
      · exact h1
      · exact absurd ⟨_, W.mem_box σ (abs_lt.2 hσ), rfl⟩ h2
    · exact fun hp => ⟨.inl hp, hp.2⟩
  · refine image_congr fun σ hσ => ?_
    obtain ⟨k, hk⟩ := h σ hσ
    simp only [hk, twistFrame_int]
    rfl

/-- Where the angle rests at full turns, a shorter column has a straight segment. -/
theorem subTrack (hθ : IsTurnAngle θ) (hσ : |σ₀| ≤ 1 / 2) {ψ : EuclideanSpace ℝ (Fin 2) → F}
    (hψ : ψ = χ ∘ segmentPlane σ₀) (hψc : IsPlaneChartMap ψ)
    (h : ∀ σ, |σ - σ₀| < 1 / 128 → ∃ k : ℤ, θ σ = k * (2 * π)) :
    IsColumnTrack ψ c r modelBox axisCurve (W.twisted hθ).toTangle := by
  have hmem : ∀ τ, |τ| < 1 → columnFramed ψ c r (axisCurve τ) =
      columnFramed χ c r (axis (σ₀ + τ / 128), twistFrame (θ (σ₀ + τ / 128))) := fun τ hτ => by
    obtain ⟨k, hk⟩ := h (σ₀ + τ / 128) (by
      rw [show σ₀ + τ / 128 - σ₀ = τ / 128 by ring, abs_div,
        abs_of_pos (by norm_num : (0 : ℝ) < 128)]
      linarith)
    rw [hk, twistFrame_int, hψ, axisCurve,
      columnFramed_segmentPlane W.chart (by simp [vertical]), segmentPoint_axis,
      Bigon.wideRamp_of_abs_le (by linarith)]
  have hin : ∀ τ, |τ| < 1 → σ₀ + τ / 128 ∈ Ioo (-1 : ℝ) 1 := fun τ hτ => by
    obtain ⟨a, b⟩ := abs_le.1 hσ
    obtain ⟨a', b'⟩ := abs_lt.1 hτ
    exact ⟨by linarith, by linarith⟩
  refine
    { chart := hψc
      pos := W.pos
      bottom := W.bottom
      top := W.top
      isOpen := W.isOpen
      subset := subset_rfl
      smooth := W.smooth
      coord := W.coord
      standard := W.standard
      mem_box := W.mem_box
      mem := fun τ hτ => ?_
      only := fun p hp hpB => ?_ }
  · rw [hmem τ hτ, support_twisted]
    exact .inr ⟨_, hin τ hτ, rfl⟩
  · obtain ⟨q, hq, e⟩ := hpB
    rw [hψ, windowMap_segmentPlane] at e
    rw [support_twisted] at hp
    rcases hp with ⟨-, hp⟩ | ⟨σ, hσ', rfl⟩
    · exact absurd ⟨_, segmentPoint_mem hσ hq, e⟩ hp
    · have e' := windowMap_injective W.chart W.pos.ne' e
      have e1 := congrArg (fun x : Space => x 1) e'
      simp [segmentPoint, axis, Bigon.wideRamp_of_abs_le (x := q 1) (by linarith [hq 1])] at e1
      refine ⟨q 1, hq 1, ?_⟩
      rw [hmem _ (hq 1), e1]

/-- One more turn in a shorter column adds to the angle. -/
theorem support_turned_subTrack (hθ : IsTurnAngle θ) (hσ : |σ₀| ≤ 1 / 2 - 1 / 128)
    {ψ : EuclideanSpace ℝ (Fin 2) → F} (hψ : ψ = χ ∘ segmentPlane σ₀)
    (W' : IsColumnTrack ψ c r modelBox axisCurve (W.twisted hθ).toTangle)
    (h : ∀ σ, |σ - σ₀| < 1 / 128 → ∃ k : ℤ, θ σ = k * (2 * π)) (hθ' : IsTurnAngle θ')
    (he : ∀ σ, θ' σ = θ σ + oneTurn (128 * (σ - σ₀))) :
    (W'.replaced isLocalFamily_turned 0).support = (W.twisted hθ').support := by
  rw [replaced, moved, IsTrack.support_moved, support_twisted, support_twisted]
  have hσ' : |σ₀| ≤ 1 / 2 := hσ.trans (by norm_num)
  have hnear : ∀ τ, |τ| < 1 →
      columnFramed ψ c r (turned (0, τ)) =
        columnFramed χ c r (axis (σ₀ + τ / 128), twistFrame (θ' (σ₀ + τ / 128))) := fun τ hτ => by
    obtain ⟨k, hk⟩ := h (σ₀ + τ / 128) (by
      rw [show σ₀ + τ / 128 - σ₀ = τ / 128 by ring, abs_div,
        abs_of_pos (by norm_num : (0 : ℝ) < 128)]
      linarith)
    rw [he, hk, show (128 : ℝ) * (σ₀ + τ / 128 - σ₀) = τ by ring,
      add_comm ((k : ℝ) * (2 * π)) (oneTurn τ), twistFrame_add_int,
      hψ, show turned (0, τ) = (axis τ, twistFrame (oneTurn τ)) by
        simp [turned, retwist, smoothTransition.zero],
      columnFramed_segmentPlane W.chart (by simp [twistFrame]), segmentPoint_axis,
      Bigon.wideRamp_of_abs_le (by linarith)]
  ext p
  constructor
  · rintro (⟨hp | ⟨σ, hs, rfl⟩, hout⟩ | ⟨τ, hτ, rfl⟩)
    · exact .inl hp
    · refine .inr ⟨σ, hs, ?_⟩
      have hfar : 1 ≤ |128 * (σ - σ₀)| := by
        by_contra hlt
        refine hout ⟨axis (128 * (σ - σ₀)), axis_mem_modelBox.2 (not_le.1 hlt), ?_⟩
        rw [hψ, windowMap_segmentPlane, segmentPoint_axis, Bigon.wideRamp_of_abs_le
          (by linarith [not_le.1 hlt])]
        show _ = windowMap χ (fun _ => c) r (axis σ)
        rw [show σ₀ + 128 * (σ - σ₀) / 128 = σ by ring]
      obtain ⟨k, hk⟩ : ∃ k : ℤ, oneTurn (128 * (σ - σ₀)) = k * (2 * π) := by
        rcases le_abs'.1 hfar with hl | hl
        · exact ⟨0, by rw [oneTurn_of_le (by linarith)]; simp⟩
        · exact ⟨1, by rw [oneTurn_of_ge (by linarith)]; simp⟩
      simp only [he, hk, twistFrame_add_int]
    · refine .inr ⟨_, ⟨?_, ?_⟩, (hnear τ (abs_lt.2 hτ)).symm⟩
      all_goals obtain ⟨a, b⟩ := abs_le.1 hσ'; linarith [hτ.1, hτ.2]
  · rintro (hp | ⟨σ, hs, rfl⟩)
    · refine .inl ⟨.inl hp, fun ⟨q, hq, e⟩ => hp.2 ⟨_, segmentPoint_mem hσ' hq, ?_⟩⟩
      rw [← e, hψ, windowMap_segmentPlane]
    · by_cases hlt : |128 * (σ - σ₀)| < 1
      · refine .inr ⟨128 * (σ - σ₀), abs_lt.1 hlt, ?_⟩
        show columnFramed ψ c r (turned (0, _)) = _
        rw [hnear _ hlt, show σ₀ + 128 * (σ - σ₀) / 128 = σ by ring]
      · obtain ⟨k, hk⟩ : ∃ k : ℤ, oneTurn (128 * (σ - σ₀)) = k * (2 * π) := by
          rcases le_abs'.1 (not_lt.1 hlt) with hl | hl
          · exact ⟨0, by rw [oneTurn_of_le (by linarith)]; simp⟩
          · exact ⟨1, by rw [oneTurn_of_ge (by linarith)]; simp⟩
        refine .inl ⟨.inr ⟨σ, hs, by simp only [he, hk, twistFrame_add_int]⟩, ?_⟩
        rintro ⟨q, hq, e⟩
        rw [hψ, windowMap_segmentPlane] at e
        have e1 := congrArg (fun x : Space => x 1)
          (windowMap_injective W.chart W.pos.ne'
            (e : windowMap χ (fun _ => c) r (segmentPoint σ₀ q) =
            windowMap χ (fun _ => c) r (axis σ)))
        simp [segmentPoint, axis, Bigon.wideRamp_of_abs_le (x := q 1) (by linarith [hq 1])] at e1
        exact hlt (by rw [show 128 * (σ - σ₀) = q 1 by linarith]; exact hq 1)

end IsColumnTrack

end Canon.Skein

end
