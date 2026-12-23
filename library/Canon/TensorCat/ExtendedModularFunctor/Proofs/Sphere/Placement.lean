/-
Standard spheres placed on the round sphere.
-/
import Canon.Bordism.ParametrizedGluing
import Canon.DGGPR.Proofs.Universal.SurfaceIso
import Canon.Lemmas.Bordism.SphereLagrangian
import Canon.Lemmas.RibbonDiagram.FigureDiagram
import Canon.TensorCat.ExtendedModularFunctor.Proofs.SmoothModel
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Sphere.BallMotion
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Sphere.Profile

/-!
# Standard spheres on the round sphere

A placement sends the centres `0, 2, 4, …` of the holes of a standard sphere to given places of
the interval `(-1/2, 1/2)` of the plane, stretched by the slopes along the real axis and by two
along the imaginary one.  With the round sphere this is a smooth model in which the marks are the
points of a row on the face.

## Main definitions

* `BordismPresentation.ModularFunctor.Placement.model`: the smooth model.
* `BordismPresentation.ModularFunctor.Placement.placeIso`: its decorated surface is the sphere
  with the row.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function Metric BordismB BordismB.ParametrizedSurface RibbonGraphB AlgebraicTopology
open DGGPR DGGPR.Spanning

noncomputable section

universe u

namespace BordismPresentation.ModularFunctor

/-- The stretching of the plane by `a` along the real and by `b` along the imaginary axis. -/
def stretch (a b : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) : ℂ ≃L[ℝ] ℂ :=
  (Complex.equivRealProdCLM.trans
    ((ContinuousLinearEquiv.smulLeft (Units.mk0 a ha)).prodCongr
      (ContinuousLinearEquiv.smulLeft (Units.mk0 b hb)))).trans Complex.equivRealProdCLM.symm

@[simp]
theorem stretch_apply (a b : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) (z : ℂ) :
    stretch a b ha hb z = ⟨a * z.re, b * z.im⟩ := by
  apply Complex.ext <;> simp [stretch]

theorem det_stretch (a b : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) :
    LinearMap.det (((stretch a b ha hb : ℂ →L[ℝ] ℂ)) : ℂ →ₗ[ℝ] ℂ) = a * b := by
  rw [← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply]

/-- An affine diffeomorphism of the plane. -/
def affineDiffeo (p : ℂ) (L : ℂ ≃L[ℝ] ℂ) : ℂ ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ ℂ where
  toFun z := p + L z
  invFun z := L.symm (z - p)
  left_inv z := by simp
  right_inv z := by simp
  contMDiff_toFun := (contDiff_const.add L.contDiff).contMDiff
  contMDiff_invFun := (L.symm.contDiff.comp (contDiff_id.sub contDiff_const)).contMDiff

@[simp]
theorem affineDiffeo_apply (p : ℂ) (L : ℂ ≃L[ℝ] ℂ) (z : ℂ) : affineDiffeo p L z = p + L z :=
  rfl

/-- The derivative of a map which is near a point the sphere point of a map to the plane. -/
theorem mfderiv_apply_of_eventuallyEq_spherePoint {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : E → (ClosedOrientedManifold.sphere 2).carrier} {g : E → ℂ} {x : E}
    {L : E →L[ℝ] ℂ} {y : ℂ} (hf : f =ᶠ[𝓝 x] spherePoint ∘ g) (hg : HasFDerivAt g L x)
    (hy : g x = y) (v : E) :
    (mfderiv 𝓘(ℝ, E) (𝓡 2) f x v : EuclideanSpace ℝ (Fin 2)) =
      mfderiv 𝓘(ℝ, ℂ) (𝓡 2) spherePoint y (L v) := by
  subst hy
  rw [hf.mfderiv_eq, mfderiv_comp x (contMDiff_spherePoint.mdifferentiable (by simp) _)
    hg.differentiableAt.mdifferentiableAt, mfderiv_eq_fderiv, hg.fderiv]
  rfl

/-- Two maps which are near a point the sphere points of maps to the plane have the same
derivative on vectors with the same image in the plane. -/
theorem mfderiv_apply_eq_of_eventuallyEq_spherePoint {E E' : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {f : E → (ClosedOrientedManifold.sphere 2).carrier} {g : E → ℂ} {x : E} {L : E →L[ℝ] ℂ}
    {f' : E' → (ClosedOrientedManifold.sphere 2).carrier} {g' : E' → ℂ} {x' : E'}
    {L' : E' →L[ℝ] ℂ} {y : ℂ} (hf : f =ᶠ[𝓝 x] spherePoint ∘ g) (hg : HasFDerivAt g L x)
    (hy : g x = y) (hf' : f' =ᶠ[𝓝 x'] spherePoint ∘ g') (hg' : HasFDerivAt g' L' x')
    (hy' : g' x' = y) {v : E} {v' : E'} (h : L v = L' v') :
    (mfderiv 𝓘(ℝ, E) (𝓡 2) f x v : EuclideanSpace ℝ (Fin 2)) =
      mfderiv 𝓘(ℝ, E') (𝓡 2) f' x' v' :=
  (mfderiv_apply_of_eventuallyEq_spherePoint hf hg hy v).trans ((congrArg _ h).trans
    (mfderiv_apply_of_eventuallyEq_spherePoint hf' hg' hy' v').symm)

namespace Placement

variable {n : ℕ} (π : Placement n)

/-- The map of the plane: the profile along the real axis, doubling along the imaginary one. -/
def planeHomeo : ℂ ≃ₜ ℂ :=
  Complex.equivRealProdCLM.toHomeomorph.trans
    ((π.profileHomeo.prodCongr (Homeomorph.mulLeft₀ (2 : ℝ) two_ne_zero)).trans
      Complex.equivRealProdCLM.symm.toHomeomorph)

@[simp]
theorem planeHomeo_apply (z : ℂ) : π.planeHomeo z = ⟨π.profile z.re, 2 * z.im⟩ := by
  apply Complex.ext <;> simp [planeHomeo]

/-- The affine map which is the disc of the point `i` in the plane. -/
def discMap {i : ℕ} (hi : i < n) : ℂ ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ ℂ :=
  affineDiffeo (π.pos i : ℂ)
    (stretch (π.slope i / 2) 1 (by have := (π.slope_mem i hi).1; positivity) one_ne_zero)

theorem discMap_apply {i : ℕ} (hi : i < n) (w : ℂ) :
    π.discMap hi w = ⟨π.pos i + π.slope i / 2 * w.re, w.im⟩ := by
  apply Complex.ext <;> simp [discMap]

theorem planeHomeo_disc {i : ℕ} (hi : i < n) {w : ℂ} (hw : ‖w‖ ≤ 1) :
    π.planeHomeo ((2 * (i : ℕ) + w / 2 : ℂ)) = π.discMap hi w := by
  have h1 : |(2 * (i : ℂ) + w / 2).re - 2 * (i : ℝ)| ≤ 3 / 5 := by
    have := (Complex.abs_re_le_norm w).trans hw
    simp [abs_div]
    linarith
  rw [planeHomeo_apply, π.profile_eq_line_of_abs hi h1, discMap_apply]
  apply Complex.ext <;> simp <;> ring

variable {S : ParametrizedSurface} (P : StandardSphere S n)

/-- The standard sphere on the round sphere. -/
def homeo : S.surface.carrier ≃ₜ (ClosedOrientedManifold.sphere 2).carrier :=
  P.model.symm.trans (π.planeHomeo.onePointCongr.trans sphereModel)

@[simp]
theorem homeo_model (z : ℂ) : π.homeo P (P.model z) = spherePoint (π.planeHomeo z) := by
  show sphereModel (π.planeHomeo.onePointCongr (P.model.symm (P.model z))) = _
  rw [P.model.symm_apply_apply]
  rfl

theorem homeo_model_infty : π.homeo P (P.model OnePoint.infty) = spherePole := by
  show sphereModel (π.planeHomeo.onePointCongr (P.model.symm (P.model OnePoint.infty))) = _
  rw [P.model.symm_apply_apply]
  rfl

theorem homeo_disc (k : Fin n) {w : ℂ} (hw : ‖w‖ ≤ 1) :
    π.homeo P (S.disc (P.order k) w) = spherePoint (π.discMap k.2 w) := by
  rw [P.disc_eq k w (mem_closedBall_zero_iff.2 hw), homeo_model, π.planeHomeo_disc k.2 hw]

theorem eventuallyEq_disc (k : Fin n) {z : ℂ} (hz : ‖z‖ < 1) :
    π.homeo P ∘ S.disc (P.order k) =ᶠ[𝓝 z] spherePoint ∘ π.discMap k.2 :=
  eventually_of_mem (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hz)) fun _ hw =>
    π.homeo_disc P k (mem_ball_zero_iff.1 hw).le

theorem preserves_homeo : S.surface.orientation.HomeomorphPreserves
    (ClosedOrientedManifold.sphere 2).orientation (π.homeo P) := by
  have : ConnectedSpace S.surface.carrier :=
    P.model.surjective.connectedSpace P.model.continuous
  refine homeomorphPreserves_of_preservesOrientationAt
    (φ := fun w : ℂ => P.model (w : OnePoint ℂ)) (z := (-4 : ℂ))
    (P.model.continuous.comp OnePoint.continuous_coe).continuousAt (P.preserves _) ?_
  let L : ℂ →L[ℝ] ℂ := stretch 1 2 one_ne_zero two_ne_zero
  have hfar : ∀ᶠ z : ℂ in 𝓝 (-4 : ℂ), π.planeHomeo z = L z := by
    filter_upwards [(isOpen_lt Complex.continuous_re continuous_const).mem_nhds
      (show (-4 : ℂ).re < -(5 / 2) by norm_num)] with z hz
    rw [planeHomeo_apply, π.profile_of_le (le_of_lt hz)]
    simp [L]
  refine ((preservesOrientationAt_spherePoint (L (-4))).comp_right
    (isOrientationPreservingAt_of_hasFDerivAt L.hasFDerivAt
      (Eventually.of_forall fun y => L.continuous.continuousAt)
      (by rw [ContinuousLinearMap.det, det_stretch]; norm_num))).congr ?_
  filter_upwards [hfar] with z hz
  show spherePoint (L z) = π.homeo P (P.model z)
  rw [homeo_model, hz]

/-- **The smooth model of a placement.** -/
def model : SmoothModel S where
  surface := ClosedOrientedManifold.sphere 2
  homeo := π.homeo P
  preserves := π.preserves_homeo P
  smooth i z hz := by
    obtain ⟨k, rfl⟩ := P.order.surjective i
    refine IsLocalDiffeomorphAt.congr_of_eventuallyEq
      (((π.discMap k.2).isLocalDiffeomorph z).comp _ _ (isLocalDiffeomorph_spherePoint _))
      (π.eventuallyEq_disc P k ((mem_ball_zero_iff.1 hz).trans (by norm_num)))
  isLagrangian := ClosedOrientedManifold.exists_isIntersectionForm_isLagrangian_sphere _

theorem model_disc (k : Fin n) {w : ℂ} (hw : ‖w‖ ≤ 1) :
    (π.model P).disc (P.order k) w = spherePoint (π.discMap k.2 w) :=
  π.homeo_disc P k hw

theorem mark_model {C : Type u} (k : Fin n) (V : C) (q : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool)
    (hq : q = ((1 / 2, π.pos k + 1 / 2), (1, 0), V, true)) (B : Boundary C) (hB : q ∈ B.pts) :
    (π.model P).mark (P.order k) V = faceMark B ⟨q, hB⟩ := by
  subst hq
  have hpos := π.pos_mem k k.2
  have hq0 : faceCoord (1 / 2, π.pos k + 1 / 2) = (π.pos k : ℂ) := by
    apply Complex.ext <;> simp [faceCoord]
  have h2 : ‖faceCoord (1 / 2, π.pos k + 1 / 2)‖ < 2 := by
    rw [hq0, Complex.norm_real]
    exact (abs_lt.2 ⟨by linarith [hpos.1], by linarith [hpos.2]⟩ : |π.pos k| <
      1).trans (by norm_num)
  have hface : facePoint =ᶠ[𝓝 (1 / 2, π.pos k + 1 / 2)] spherePoint ∘ faceCoord :=
    eventually_of_mem ((isOpen_lt (continuous_norm.comp contDiff_faceCoord.continuous)
      continuous_const).mem_nhds h2) fun q hq => facePoint_eq_spherePoint hq.le
  have hdisc : (π.model P).disc (P.order k) =ᶠ[𝓝 (0 : ℂ)] spherePoint ∘ π.discMap k.2 :=
    π.eventuallyEq_disc P k (by simp)
  have hA : HasFDerivAt (π.discMap k.2)
      (stretch (π.slope k / 2) 1 (by have := (π.slope_mem k k.2).1; positivity) one_ne_zero :
        ℂ →L[ℝ] ℂ) (0 : ℂ) :=
    (ContinuousLinearEquiv.hasFDerivAt _).const_add _
  have hd0 : π.discMap k.2 (0 : ℂ) = (π.pos k : ℂ) := by
    apply Complex.ext <;> simp [discMap_apply]
  refine MarkedPoint.ext_of ?_ rfl (mfderiv_apply_eq_of_eventuallyEq_spherePoint hdisc hA hd0
    hface (hasFDerivAt_faceCoord _) hq0 ?_) rfl
  · show (π.model P).disc (P.order k) 0 = facePoint (1 / 2, π.pos k + 1 / 2)
    rw [π.model_disc P k (by simp), facePoint_eq_spherePoint h2.le, hq0, hd0]
  · simp [faceLin_apply, stretch_apply]

/-- **The row of a placement is its decorated surface.** -/
def placeIso {C : Type u} (B : Boundary C) (l : S.index → C)
    (hB : B.pts = range fun k : Fin n =>
      ((((1 / 2 : ℝ), π.pos k + 1 / 2), ((1 : ℝ), (0 : ℝ)), l (P.order k), true) :
        (ℝ × ℝ) × (ℝ × ℝ) × C × Bool)) :
    SurfaceIso (faceSphere B) ((π.model P).decorate l) where
  toDiffeomorph := Diffeomorph.refl (𝓡 2) (ClosedOrientedManifold.sphere 2).carrier ∞
  preserves := Manifold.Orientation.Preserves.id _
  image_marks := by
    refine ((image_congr fun p _ => MarkedPoint.map_refl p).trans (image_id' _)).trans ?_
    show range (faceMark B) = range fun i => (π.model P).mark i (l i)
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨⟨a, ha⟩, rfl⟩
      have ha' := ha
      rw [hB] at ha'
      obtain ⟨k, hk⟩ := ha'
      exact ⟨P.order k, π.mark_model P k _ a hk.symm B ha⟩
    · rintro _ ⟨i, rfl⟩
      obtain ⟨k, rfl⟩ := P.order.surjective i
      exact ⟨⟨_, hB ▸ mem_range_self k⟩, (π.mark_model P k _ _ rfl B _).symm⟩
  comap_lagrangian := by
    have : Subsingleton (singularCohomologyB ℝ (ClosedOrientedManifold.sphere 2).carrier ℝ 1) :=
      subsingleton_singularCohomology_one_sphere ℝ ℝ le_rfl
    have key : ∀ L L' : Submodule ℝ
        (singularCohomologyB ℝ (ClosedOrientedManifold.sphere 2).carrier ℝ 1), L = L' :=
      fun L L' => Submodule.ext fun x => by
        rw [Subsingleton.elim x 0]; simp
    exact key _ _

@[simp]
theorem placeIso_apply {C : Type u} (B : Boundary C) (l : S.index → C) (hB) (x) :
    (π.placeIso P B l hB).toDiffeomorph x = x :=
  rfl

end Placement

end BordismPresentation.ModularFunctor

end
