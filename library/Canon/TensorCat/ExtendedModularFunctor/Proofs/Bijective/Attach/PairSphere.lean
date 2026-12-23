/-
A sphere with two holes exchanged by a rotation.
-/
import Canon.Bordism.ParametrizedGluing
import Canon.Lemmas.Bordism.StereographicRotation
import Canon.Lemmas.BordismPresentation.GenusZero.PlaneCircle
import Canon.Lemmas.Surface.PreservesOrientation

/-!
# The band as a sphere with two holes

The Riemann sphere with the hole `1` about the origin and the hole `0` about infinity is the band
`1 / 4 ≤ |x| ≤ 4`.  The rotation `x ↦ -1 / x` exchanges the holes with their parametrisations.

## Main definitions

* `BordismPresentation.ModularFunctor.pairSphere`: the sphere with the two holes.
* `BordismPresentation.ModularFunctor.pairPoint`: the points in the coordinate `z = 4x`.
* `BordismPresentation.ModularFunctor.pairCoord`: that coordinate.
* `BordismPresentation.ModularFunctor.pairFlip`: the exchange of the holes.

## Main results

* `BordismPresentation.ModularFunctor.mem_body_pairSphere`: the band.
* `BordismPresentation.ModularFunctor.isDiscHomeo_pairFlip`.
-/

open scoped Manifold ContDiff Topology
open BordismB BordismB.ParametrizedSurface BordismB.StereoSphere Metric Set Function
open BordismPresentation.GenusZero (isOrientationPreservingAt_affine)

noncomputable section

namespace BordismPresentation.ModularFunctor

/-- The point of the sphere with the coordinate `z / 4`. -/
def pairPoint (z : ℂ) : S2 :=
  StereoSphere.model ((z / 4 : ℂ) : OnePoint ℂ)

/-- The rotation `x ↦ -1 / x` of the sphere. -/
def pairFlip : S2 ≃ₜ S2 :=
  negate.trans invert

/-- Four times the stereographic coordinate, `0` at infinity. -/
def pairCoord (p : S2) : ℂ :=
  4 * OnePoint.elim (StereoSphere.model.symm p) 0 id

theorem continuous_pairPoint : Continuous pairPoint :=
  StereoSphere.model.continuous.comp (OnePoint.continuous_coe.comp (by fun_prop))

theorem pairPoint_injective : Injective pairPoint := fun z w h => by
  have := OnePoint.coe_injective (StereoSphere.model.injective h)
  linear_combination 4 * this

theorem isOpenEmbedding_pairPoint : Topology.IsOpenEmbedding pairPoint :=
  (StereoSphere.model.isOpenEmbedding.comp OnePoint.isOpenEmbedding_coe).comp
    (Homeomorph.mulRight₀ (1 / 4 : ℂ) (by norm_num)).isOpenEmbedding |> fun h => by
    have e : pairPoint = (StereoSphere.model ∘ OnePoint.some) ∘
        Homeomorph.mulRight₀ (1 / 4 : ℂ) (by norm_num) :=
      funext fun z => congrArg (fun w : ℂ => StereoSphere.model (w : OnePoint ℂ))
        (div_eq_mul_one_div z 4)
    exact e ▸ h

@[simp]
theorem pairCoord_pairPoint (z : ℂ) : pairCoord (pairPoint z) = z := by
  show 4 * OnePoint.elim (StereoSphere.model.symm (StereoSphere.model _)) 0 id = z
  rw [Homeomorph.symm_apply_apply]
  exact mul_div_cancel₀ z (by norm_num : (4 : ℂ) ≠ 0)

/-- Every point is a finite one or infinity. -/
theorem pairPoint_or_eq (p : S2) :
    (∃ z, pairPoint z = p) ∨ p = StereoSphere.model OnePoint.infty := by
  obtain ⟨x, rfl⟩ := StereoSphere.model.surjective p
  induction x using OnePoint.rec with
  | infty => exact Or.inr rfl
  | coe z => exact Or.inl ⟨4 * z, congrArg (fun w : ℂ => StereoSphere.model (w : OnePoint ℂ))
      (mul_div_cancel_left₀ z (by norm_num))⟩

theorem pairFlip_pairPoint {z : ℂ} (hz : z ≠ 0) :
    pairFlip (pairPoint z) = pairPoint (-16 / z) := by
  show invert (negate (pairPoint z)) = _
  rw [pairPoint, negate_model, invert_model (by simpa using hz), pairPoint]
  congr 2
  field_simp
  norm_num

theorem pairFlip_pairPoint_zero :
    pairFlip (pairPoint 0) = StereoSphere.model OnePoint.infty := by
  show invert (negate (pairPoint 0)) = _
  rw [pairPoint, zero_div, negate_model, neg_zero, invert_model_zero]

theorem pairFlip_infty : pairFlip (StereoSphere.model OnePoint.infty) = pairPoint 0 := by
  show invert (negate _) = _
  rw [negate_model_infty, invert_model_infty, pairPoint, zero_div]

theorem pairFlip_pairFlip (p : S2) : pairFlip (pairFlip p) = p := by
  rcases pairPoint_or_eq p with ⟨z, rfl⟩ | rfl
  · by_cases hz : z = 0
    · rw [hz, pairFlip_pairPoint_zero, pairFlip_infty]
    · rw [pairFlip_pairPoint hz, pairFlip_pairPoint (div_ne_zero (by norm_num) hz)]
      congr 1
      field_simp
  · rw [pairFlip_infty, pairFlip_pairPoint_zero]

theorem preserves_pairFlip :
    (ClosedOrientedManifold.sphere 2).orientation.HomeomorphPreserves
      (ClosedOrientedManifold.sphere 2).orientation pairFlip :=
  preserves_negate.trans_of_isInteriorPoint preserves_invert
    fun _ _ => BoundarylessManifold.isInteriorPoint

theorem preservesOrientationAt_pairPoint (z : ℂ) :
    Surface.PreservesOrientationAt (ClosedOrientedManifold.sphere 2).orientation pairPoint z := by
  refine ((preservesOrientationAt_model (1 / 4 * z + 0)).comp_right
    (g := fun w : ℂ => 1 / 4 * w + 0)
    (isOrientationPreservingAt_affine (by norm_num) 0 z)).congr
    (Filter.Eventually.of_forall fun w => ?_)
  simp [pairPoint, div_eq_inv_mul]

/-- The two discs: the hole `1` about the origin and the hole `0` about infinity. -/
def pairSphereDisc : Fin 2 → ℂ → S2 :=
  ![pairFlip ∘ pairPoint, pairPoint]

theorem norm_div_neg_sixteen (z : ℂ) : ‖-16 / z‖ = 16 / ‖z‖ := by
  simp

/-- The two closed discs are disjoint. -/
theorem pairFlip_pairPoint_ne {z w : ℂ} (hz : ‖z‖ < 4) (hw : ‖w‖ ≤ 4) :
    pairFlip (pairPoint z) ≠ pairPoint w := by
  intro h
  by_cases h0 : z = 0
  · rw [h0, pairFlip_pairPoint_zero] at h
    exact OnePoint.infty_ne_coe _ (StereoSphere.model.injective h)
  · rw [pairFlip_pairPoint h0] at h
    have := congrArg norm (pairPoint_injective h)
    rw [norm_div_neg_sixteen, div_eq_iff (norm_ne_zero_iff.2 h0)] at this
    nlinarith [norm_nonneg z, norm_nonneg w]

/-- The sphere with the two holes exchanged by `x ↦ -1 / x`. -/
abbrev pairSphere : ParametrizedSurface where
  toExtendedSurface := StereoSphere.extended
  index := Fin 2
  disc := pairSphereDisc
  continuousOn_disc := Fin.forall_fin_two.2
    ⟨(pairFlip.continuous.comp continuous_pairPoint).continuousOn,
      continuous_pairPoint.continuousOn⟩
  injOn_disc := Fin.forall_fin_two.2
    ⟨(pairFlip.injective.comp pairPoint_injective).injOn, pairPoint_injective.injOn⟩
  disjoint_disc i j hij := disjoint_left.2 fun x ⟨w, hw, hx⟩ ⟨v, hv, hx'⟩ => by
    rw [mem_closedBall_zero_iff] at hw hv
    fin_cases i <;> fin_cases j <;> simp only [ne_eq, not_true] at hij
    · exact pairFlip_pairPoint_ne (by linarith) (by linarith) (hx.trans hx'.symm)
    · exact pairFlip_pairPoint_ne (by linarith) (by linarith) (hx'.trans hx.symm)
  preserves_disc := Fin.forall_fin_two.2
    ⟨fun z _ => (preservesOrientationAt_pairPoint z).comp_homeomorph
      continuous_pairPoint.continuousAt preserves_pairFlip,
      fun z _ => preservesOrientationAt_pairPoint z⟩

/-- The points off the discs of radius one, closed or open. -/
theorem notMem_pairSphere_discs (p : S2) {A : Set ℂ} {B : Set ℝ}
    (hA : ∀ z, z ∈ A ↔ ‖z‖ ∈ B) (h0 : (0 : ℝ) ∈ B) :
    (p ∉ ⋃ i, pairSphereDisc i '' A) ↔ ∃ z, ‖z‖ ∉ B ∧ 16 / ‖z‖ ∉ B ∧ pairPoint z = p := by
  simp only [mem_iUnion, Fin.exists_fin_two, pairSphereDisc, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, not_or, mem_image, not_exists, not_and,
    comp_apply]
  constructor
  · rintro ⟨h0', h1⟩
    rcases pairPoint_or_eq p with ⟨z, rfl⟩ | rfl
    · refine ⟨z, fun h => h1 z ((hA z).2 h) rfl, fun h => ?_, rfl⟩
      have hz : z ≠ 0 := fun hz => h1 z ((hA z).2 (by simpa [hz] using h0)) rfl
      refine h0' (-16 / z) ((hA _).2 (by rwa [norm_div_neg_sixteen])) ?_
      rw [← pairFlip_pairPoint hz, pairFlip_pairFlip]
    · exact absurd pairFlip_pairPoint_zero (h0' 0 ((hA 0).2 (by simpa using h0)))
  · rintro ⟨z, h1, h2, rfl⟩
    refine ⟨fun w hw h => ?_, fun w hw h => h1 (pairPoint_injective h ▸ (hA w).1 hw)⟩
    have hz : z ≠ 0 := fun hz => h1 (by simpa [hz] using h0)
    have h' := congrArg pairFlip h
    rw [pairFlip_pairFlip, pairFlip_pairPoint hz] at h'
    exact h2 (by rw [← norm_div_neg_sixteen, ← pairPoint_injective h']; exact (hA w).1 hw)

/-- The body is the band `1 ≤ |z| ≤ 16`. -/
theorem mem_body_pairSphere {p : S2} :
    p ∈ pairSphere.body ↔ ∃ z, ‖z‖ ∈ Icc (1 : ℝ) 16 ∧ pairPoint z = p := by
  refine (notMem_pairSphere_discs p (B := Iio 1) (fun z => mem_ball_zero_iff)
    (mem_Iio.2 one_pos)).trans (exists_congr fun z => ?_)
  simp only [mem_Iio, not_lt, mem_Icc, and_assoc]
  refine and_congr_right fun h => and_congr_left fun _ => ?_
  rw [le_div_iff₀ (by linarith), one_mul]

/-- A homeomorphism respecting the discs carries the surface onto the surface. -/
theorem image_body_of_isDiscHomeo {S T : ParametrizedSurface} {σ : S.index ≃ T.index}
    {h : S.surface.carrier ≃ₜ T.surface.carrier} (hh : IsDiscHomeo σ h) : h '' S.body = T.body := by
  rw [body, body, ← Homeomorph.coe_toEquiv, Equiv.image_compl, image_iUnion]
  refine congrArg compl ((σ.surjective.iUnion_comp _).symm.trans (iUnion_congr fun i => ?_)).symm
  rw [image_image]
  exact (image_congr fun z hz => hh.2 i z (ball_subset_closedBall hz)).symm

/-- **The rotation exchanges the two holes.** -/
theorem isDiscHomeo_pairFlip :
    IsDiscHomeo (S := pairSphere) (T := pairSphere) (Equiv.swap (0 : Fin 2) 1) pairFlip := by
  refine ⟨preserves_pairFlip, Fin.forall_fin_two.2 ⟨fun z _ => ?_, fun z _ => ?_⟩⟩
  · exact pairFlip_pairFlip (pairPoint z)
  · rfl

end BordismPresentation.ModularFunctor

end
