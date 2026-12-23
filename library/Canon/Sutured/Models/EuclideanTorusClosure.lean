/-
The three-torus over Euclidean space as a closure of the exterior of the great circle.
-/
import Canon.Manifold.Orientation.ModelChange
import Canon.Sutured.KnotExterior.Sanity
import Canon.Sutured.Models.ClosureTransport

/-!
# The closure of the great circle's exterior, charted over Euclidean space

Carried along the identity, the three-torus, charted
over Euclidean space, is a closure of the solid torus with two meridional sutures; its surface has
genus one and a non-separating curve, and the longitude is dual to the capped hemisphere.  The
conjugate of the longitude and the dual of the surface do not turn positively around the
meridians.
-/

namespace Sutured.EuclideanTorus

open scoped Manifold ContDiff
open Set Topology Module

noncomputable section

/-- The three-torus charted over Euclidean space. -/
abbrev Torus : Type := Manifold.OverEuclidean 3 SolidTorus.Torus3

/-- The identity of the three-torus, as a diffeomorphism. -/
def toTorus : SolidTorus.Torus3 ≃ₘ^∞⟮𝓡∂ 3, 𝓡 3⟯ Torus :=
  Manifold.OverEuclidean.diffeomorph 3 SolidTorus.Torus3 ∞

/-- The closure of the exterior of the great circle on the three-torus. -/
def torusClosure :
    SolidTorus.sutures.Closure
      (Manifold.OverEuclidean.orientation 3 SolidTorus.torusOrientation) :=
  SolidTorus.closure.transport toTorus (Manifold.ModelChange.preserves_equiv _ _ _)

/-- The surface of the closure on the three-torus is the torus of height `-1`. -/
theorem surface_closure :
    SolidTorus.closure.surface = {y | (SolidTorus.coord3 y).1 = Circle.exp Real.pi} := by
  show SolidTorus.inclM '' SolidTorus.sutures.rPlus ∪ SolidTorus.inclT '' _ = _
  rw [show SolidTorus.sutures.rPlus = {p | SolidTorus.height p = 1} from
    Set.ext fun p => (SolidTorus.height_eq_one_iff p).symm]
  exact SolidTorus.image_union_eq (one_pow 2)

/-- Computed value. The surface of this closure has genus one. -/
theorem genus_torusClosure : torusClosure.genus = 1 := by
  unfold SuturedManifold.Closure.genus
  rw [show torusClosure.surface = toTorus.toHomeomorph '' SolidTorus.closure.surface from
      SolidTorus.closure.surface_transport toTorus (Manifold.ModelChange.preserves_equiv _ _ _),
    ← AlgebraicTopology.EulerCharacteristicSanity.eulerCharacteristic_homeomorph_invariant
      (toTorus.toHomeomorph.image _), surface_closure]
  have e := Test.eulerCharacteristic_level Surface.isOfType_torusOverHalfSpace
  show 1 - AlgebraicTopology.eulerCharacteristic
    {y : Test.CircleTimes Manifold.TorusOverHalfSpace |
      (Test.circleTimesCoord y).1 = Circle.exp Real.pi} / 2 = 1
  rw [e]
  norm_num

/-- The circle `{1/2} × S¹` of the annulus does not separate the surface at either height. -/
theorem isConnected_surface_diff {σ : ℝ} (hσ : σ ^ 2 = 1) :
    IsConnected (SolidTorus.closure.surface \ SolidTorus.closure.inclT ''
      {p | (p.1 : ℝ) = σ ∧ ((p.2.2 : unitInterval) : ℝ) = 1 / 2}) := by
  have e : SolidTorus.closure.surface \ SolidTorus.closure.inclT ''
      {p | (p.1 : ℝ) = σ ∧ ((p.2.2 : unitInterval) : ℝ) = 1 / 2} =
      (fun q : ℝ × Circle => SolidTorus.mk3 (Circle.exp Real.pi, Circle.exp q.1, q.2)) ''
        (Ioo (-Real.pi) Real.pi ×ˢ univ) := by
    rw [surface_closure]
    ext y
    obtain ⟨⟨a, b, c⟩, rfl⟩ : ∃ q, SolidTorus.mk3 q = y := ⟨_, SolidTorus.mk3_coord3 y⟩
    have hmem : SolidTorus.mk3 (a, b, c) ∈ SolidTorus.closure.inclT ''
        {p | (p.1 : ℝ) = σ ∧ ((p.2.2 : unitInterval) : ℝ) = 1 / 2} ↔
        a = Circle.exp Real.pi ∧ b = Circle.exp Real.pi := by
      constructor
      · rintro ⟨⟨t, z, s⟩, ⟨ht, hs⟩, h⟩
        have h' := SolidTorus.mk3_injective h
        simp only [Prod.mk.injEq] at h'
        refine ⟨?_, ?_⟩
        · rw [← h'.1, show (t : ℝ) = σ from ht, Test.exp_pi_mul_eq_exp_pi hσ]
        · rw [← h'.2.1, show ((s : unitInterval) : ℝ) = 1 / 2 from hs]
          norm_num
      · rintro ⟨rfl, rfl⟩
        refine ⟨(⟨σ, abs_le.1 ((sq_le_one_iff_abs_le_one σ).1 hσ.le)⟩,
          c, ⟨1 / 2, by norm_num, by norm_num⟩), ⟨rfl, rfl⟩, ?_⟩
        show SolidTorus.mk3 _ = _
        norm_num [Test.exp_pi_mul_eq_exp_pi hσ]
    rw [mem_sdiff, hmem, mem_ofPred_eq, SolidTorus.coord3_mk3]
    constructor
    · rintro ⟨rfl, hb⟩
      refine ⟨(Complex.arg (b : ℂ), c), ⟨⟨Complex.neg_pi_lt_arg _, ?_⟩, trivial⟩, ?_⟩
      · refine lt_of_le_of_ne (Complex.arg_le_pi _) fun h => hb ⟨rfl, ?_⟩
        rw [← h, Circle.exp_arg]
      · simp only [Circle.exp_arg]
    · rintro ⟨⟨θ, z⟩, ⟨hθ, -⟩, h⟩
      have h' := SolidTorus.mk3_injective h
      simp only [Prod.mk.injEq] at h'
      refine ⟨h'.1.symm, fun hb => ?_⟩
      rw [← h'.2.1] at hb
      have := congrArg (fun w : Circle => Complex.arg (w : ℂ)) hb.2
      simp only [Circle.arg_exp hθ.1 hθ.2.le,
        Circle.arg_exp (neg_lt_self Real.pi_pos) le_rfl] at this
      exact hθ.2.ne this
  rw [e]
  refine ((isConnected_Ioo (by linarith [Real.pi_pos])).prod isConnected_univ).image _ ?_
  exact (SolidTorus.contMDiff_mk3.continuous.comp (continuous_const.prodMk
    ((Circle.exp.continuous.comp continuous_fst).prodMk continuous_snd))).continuousOn

/-- The middle circle of the annulus is a non-separating curve. -/
theorem hasNonseparatingCurve_torusClosure : torusClosure.HasNonseparatingCurve := by
  let c : C(Circle, Circle × unitInterval) :=
    ⟨fun z => (z, ⟨1 / 2, by norm_num, by norm_num⟩), continuous_id.prodMk continuous_const⟩
  have hc : range c = {q : Circle × unitInterval | ((q.2 : unitInterval) : ℝ) = 1 / 2} := by
    ext ⟨z, s⟩
    exact ⟨fun ⟨w, hw⟩ => hw ▸ rfl, fun h => ⟨z, Prod.ext rfl (Subtype.ext h.symm)⟩⟩
  have key : ∀ σ : ℝ, σ ^ 2 = 1 → IsConnected (torusClosure.surface \
      torusClosure.inclT '' {p | (p.1 : ℝ) = σ ∧ p.2 ∈ range c}) := fun σ hσ => by
    have e : torusClosure.surface \ torusClosure.inclT '' {p | (p.1 : ℝ) = σ ∧ p.2 ∈ range c} =
        toTorus '' (SolidTorus.closure.surface \ SolidTorus.closure.inclT ''
          {p | (p.1 : ℝ) = σ ∧ ((p.2.2 : unitInterval) : ℝ) = 1 / 2}) := by
      rw [show torusClosure.surface = toTorus '' SolidTorus.closure.surface from
        SolidTorus.closure.surface_transport toTorus
          (Manifold.ModelChange.preserves_equiv _ _ _)]
      refine (congrArg (toTorus '' SolidTorus.closure.surface \ ·) ?_).trans
        (image_sdiff (f := toTorus) toTorus.injective _ _).symm
      refine (image_comp toTorus SolidTorus.closure.inclT _).trans
        (congrArg (fun A => toTorus '' (SolidTorus.closure.inclT '' A)) ?_)
      exact Set.ext fun p => and_congr_right' (Set.ext_iff.1 hc p.2)
    rw [e]
    exact (isConnected_surface_diff hσ).image _ toTorus.continuous.continuousOn
  refine ⟨c, (c.continuous.isClosedEmbedding fun z z' h => congrArg Prod.fst h).isEmbedding,
    ?_, key 1 (one_pow 2), key (-1) (by norm_num)⟩
  change Disjoint _ (TopManifold.boundary 2 (Circle × unitInterval))
  rw [TopManifold.boundary_circle_prod_unitInterval]
  refine Disjoint.mono_left (le_of_eq hc) (disjoint_left.2 ?_)
  rintro ⟨z, s⟩ (hs : (s : ℝ) = 1 / 2) (h | h) <;>
    · have := congrArg Subtype.val (show s = _ from h)
      norm_num [hs] at this

/-- The longitude on the three-torus charted over Euclidean space. -/
def longitudeDual : Torus → ℂ := SolidTorus.discDual ∘ toTorus.symm

/-- The longitude is dual to the capped hemisphere in this closure. -/
theorem isSeifertCapping_longitudeDual :
    torusClosure.IsSeifertCapping Knot.SphereTube.greatCircle SolidTorus.val
      KnotExteriorSanity.hemisphere longitudeDual := by
  obtain ⟨T, a, h1, h2, h3, ⟨-, hn, hfib, hreg⟩, ht⟩ :=
    KnotExteriorSanity.isSeifertCapping_hemisphere
  refine ⟨T, a, h1, h2, h3, ⟨SolidTorus.contMDiff_discDual.comp toTorus.symm.contMDiff,
    fun y => hn _, fun y => ?_, fun y hy => ?_⟩, ?_⟩
  · obtain ⟨z, rfl⟩ := toTorus.toEquiv.surjective y
    show SolidTorus.discDual (toTorus.symm (toTorus z)) = 1 ↔ toTorus z ∈
      (toTorus ∘ SolidTorus.closure.inclM) '' _ ∪ (toTorus ∘ SolidTorus.closure.inclT) '' _
    rw [toTorus.symm_apply_apply]
    refine (hfib z).trans ((toTorus.injective : Function.Injective toTorus).mem_set_image.symm.trans
      (iff_of_eq (congrArg (toTorus z ∈ ·) ((image_union ..).trans ?_))))
    exact congrArg₂ (· ∪ ·) (image_comp ..).symm (image_comp ..).symm
  · obtain ⟨z, rfl⟩ := toTorus.toEquiv.surjective y
    exact SuturedManifold.Closure.angularForm_ne_zero toTorus SolidTorus.contMDiff_discDual
      (hreg z (by simpa [longitudeDual] using hy))
  · show SuturedManifold.TurnsPositively T SolidTorus.val
      fun x => SolidTorus.discDual (toTorus.symm (toTorus (SolidTorus.closure.inclM x)))
    simpa using ht

/-- Non-example. The conjugate of the longitude belongs to the capped hemisphere with the other
orientation, and is the capped dual in no data on the standard exterior. -/
theorem not_conj (T : Knot.Tube Knot.SphereTube.greatCircle)
    (hr : range SolidTorus.val = T.exterior)
    (hT : T.PreservesOrientation (Manifold.sphereOrientation 3)) :
    ¬ SuturedManifold.TurnsPositively T SolidTorus.val
      fun x => (starRingEnd ℂ) (longitudeDual (torusClosure.inclM x)) := by
  intro hw
  obtain ⟨c, φ, hφ, hc, hl, h1⟩ := SolidTorus.exists_meridian_lift T hr hT
  have h := hw 0 c (fun s => -φ s) hφ.neg hc (fun s => by
    show (starRingEnd ℂ) (SolidTorus.discDual (toTorus.symm (toTorus (SolidTorus.inclM (c s))))) = _
    rw [toTorus.symm_apply_apply]
    show (starRingEnd ℂ) ((SolidTorus.coord3 (SolidTorus.inclM (c s))).2.2 : ℂ) = _
    simp only [SolidTorus.inclM, SolidTorus.coord3_mk3, SolidTorus.longitude]
    rw [hl s, ← Circle.coe_inv_eq_conj, ← Circle.exp_neg, Circle.coe_exp, mul_neg]) 0
  simp only [zero_add, h1] at h
  linarith

/-- Non-example. The dual of the surface of the closure does not turn around the meridians, so it
is not the capped dual. -/
theorem not_closureDual (T : Knot.Tube Knot.SphereTube.greatCircle)
    (hr : range SolidTorus.val = T.exterior)
    (hT : T.PreservesOrientation (Manifold.sphereOrientation 3)) :
    ¬ SuturedManifold.TurnsPositively T SolidTorus.val
      fun x => torusClosure.dual (torusClosure.inclM x) := by
  intro hw
  obtain ⟨c, φ, -, hc, -, -⟩ := SolidTorus.exists_meridian_lift T hr hT
  have hcc : c 1 = c 0 := SolidTorus.isEmbedding_val.injective <| by
    rw [hc, hc]
    simp [Complex.exp_two_pi_mul_I]
  have hcont : Continuous c := by
    rw [SolidTorus.isEmbedding_val.continuous_iff,
      show SolidTorus.val ∘ c = _ from funext hc]
    exact (T.contMDiff 0).continuous.comp (continuous_const.prodMk (by fun_prop))
  have h := hw 0 c (fun s => (SolidTorus.height (c s) + 1) / 2)
    (((SolidTorus.continuous_height.comp hcont).add continuous_const).div_const 2) hc (fun s => by
      show Test.ballDual (toTorus.symm (toTorus (SolidTorus.inclM (c s)))) = _
      rw [toTorus.symm_apply_apply]
      simp only [Test.ballDual, SolidTorus.inclM, SolidTorus.mk3, Test.circleTimesCoord_mk,
        Circle.coe_exp]
      rw [show ((2 * Real.pi * ((SolidTorus.height (c s) + 1) / 2) : ℝ) : ℂ) * Complex.I =
        ((Real.pi * SolidTorus.height (c s) : ℝ) : ℂ) * Complex.I + Real.pi * Complex.I by
          push_cast; ring, Complex.exp_add, Complex.exp_pi_mul_I, mul_neg, mul_one]) 0
  simp only [zero_add, hcc] at h
  linarith

end

end Sutured.EuclideanTorus
