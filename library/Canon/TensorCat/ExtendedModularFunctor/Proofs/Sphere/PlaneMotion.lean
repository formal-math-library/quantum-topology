/-
Motions of the plane and the motions of the sphere that they give.
-/
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Sphere.Chart
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Sphere.Orientation
import Canon.Lemmas.CGP.SphereFrame

/-!
# Motions of the plane and of the sphere

A motion of the plane is a smooth family of diffeomorphisms over the time which starts at the
identity, is at rest near both ends of the unit interval and fixes all far points.  On the
compactified plane it gives a smooth family of diffeomorphisms of the sphere preserving
orientation.

## Main definitions

* `BordismPresentation.ModularFunctor.PlaneMotion`.
* `BordismPresentation.ModularFunctor.onSphere`, `PlaneMotion.sphereDiffeo`.

## Main results

* `BordismPresentation.ModularFunctor.PlaneMotion.contMDiff_onSphere`.
* `BordismPresentation.ModularFunctor.PlaneMotion.preserves_sphereDiffeo`.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function Metric BordismB

noncomputable section

namespace BordismPresentation.ModularFunctor

/-- **A motion of the plane**: diffeomorphisms smooth in the time together with their inverses,
the identity up to the time `1 / 12`, at rest from `11 / 12` on, fixing the far points. -/
structure PlaneMotion where
  /-- The diffeomorphism at a time. -/
  toFun : ℝ → ℂ → ℂ
  /-- Its inverse. -/
  invFun : ℝ → ℂ → ℂ
  left_inv : ∀ t w, invFun t (toFun t w) = w
  right_inv : ∀ t w, toFun t (invFun t w) = w
  contDiff_toFun : ContDiff ℝ ∞ fun p : ℝ × ℂ => toFun p.1 p.2
  contDiff_invFun : ContDiff ℝ ∞ fun p : ℝ × ℂ => invFun p.1 p.2
  of_le : ∀ t ≤ (1 / 12 : ℝ), ∀ w, toFun t w = w
  of_ge : ∀ t, (11 / 12 : ℝ) ≤ t → toFun t = toFun 1
  exists_fixed : ∃ R, ∀ t w, R ≤ ‖w‖ → toFun t w = w

namespace PlaneMotion

instance : CoeFun PlaneMotion fun _ => ℝ → ℂ → ℂ := ⟨toFun⟩

variable (φ : PlaneMotion)

/-- The inverse motion. -/
def symm : PlaneMotion where
  toFun := φ.invFun
  invFun := φ.toFun
  left_inv := φ.right_inv
  right_inv := φ.left_inv
  contDiff_toFun := φ.contDiff_invFun
  contDiff_invFun := φ.contDiff_toFun
  of_le t ht w := by
    conv_lhs => rw [← φ.of_le t ht w]
    exact φ.left_inv t w
  of_ge t ht := funext fun w => by
    conv_lhs => rw [← φ.right_inv 1 w, ← φ.of_ge t ht]
    exact φ.left_inv t _
  exists_fixed := by
    obtain ⟨R, hR⟩ := φ.exists_fixed
    refine ⟨R, fun t w hw => ?_⟩
    conv_lhs => rw [← hR t w hw]
    exact φ.left_inv t w

/-- One motion followed by another, time by time. -/
def trans (ψ : PlaneMotion) : PlaneMotion where
  toFun t := ψ t ∘ φ t
  invFun t := φ.invFun t ∘ ψ.invFun t
  left_inv t w := by simp [ψ.left_inv, φ.left_inv]
  right_inv t w := by simp [ψ.right_inv, φ.right_inv]
  contDiff_toFun := ψ.contDiff_toFun.comp (contDiff_fst.prodMk φ.contDiff_toFun)
  contDiff_invFun := φ.contDiff_invFun.comp (contDiff_fst.prodMk ψ.contDiff_invFun)
  of_le t ht w := by simp [φ.of_le t ht, ψ.of_le t ht]
  of_ge t ht := by rw [φ.of_ge t ht, ψ.of_ge t ht]
  exists_fixed := by
    obtain ⟨R, hR⟩ := φ.exists_fixed
    obtain ⟨R', hR'⟩ := ψ.exists_fixed
    refine ⟨max R R', fun t w hw => ?_⟩
    simp [hR t w ((le_max_left _ _).trans hw), hR' t w ((le_max_right _ _).trans hw)]

/-- A motion seen in coordinates `w ↦ p + L w`. -/
def conjAffine (p : ℂ) (L : ℂ ≃L[ℝ] ℂ) : PlaneMotion where
  toFun t w := p + L (φ t (L.symm (w - p)))
  invFun t w := p + L (φ.invFun t (L.symm (w - p)))
  left_inv t w := by simp [φ.left_inv]
  right_inv t w := by simp [φ.right_inv]
  contDiff_toFun := contDiff_const.add (L.contDiff.comp (φ.contDiff_toFun.comp
    (contDiff_fst.prodMk (L.symm.contDiff.comp (contDiff_snd.sub contDiff_const)))))
  contDiff_invFun := contDiff_const.add (L.contDiff.comp (φ.contDiff_invFun.comp
    (contDiff_fst.prodMk (L.symm.contDiff.comp (contDiff_snd.sub contDiff_const)))))
  of_le t ht w := by simp [φ.of_le t ht]
  of_ge t ht := by rw [φ.of_ge t ht]
  exists_fixed := by
    obtain ⟨R, hR⟩ := φ.exists_fixed
    refine ⟨‖p‖ + ‖(L : ℂ →L[ℝ] ℂ)‖ * max R 0 + 1, fun t w hw => ?_⟩
    rw [hR t _ ?_, L.apply_symm_apply, add_sub_cancel]
    by_contra h
    have h1 : ‖w - p‖ ≤ ‖(L : ℂ →L[ℝ] ℂ)‖ * ‖L.symm (w - p)‖ := by
      simpa using (L : ℂ →L[ℝ] ℂ).le_opNorm (L.symm (w - p))
    have h2 : ‖L.symm (w - p)‖ ≤ max R 0 := (not_le.1 h).le.trans (le_max_left _ _)
    have h3 := mul_le_mul_of_nonneg_left h2 (norm_nonneg (L : ℂ →L[ℝ] ℂ))
    linarith [norm_sub_norm_le w p]

theorem contDiff_apply (t : ℝ) : ContDiff ℝ ∞ (φ t) :=
  φ.contDiff_toFun.comp (contDiff_const.prodMk contDiff_id)

theorem bijective (t : ℝ) : Bijective (φ t) :=
  ⟨fun v w h => by rw [← φ.left_inv t v, h, φ.left_inv], fun w => ⟨_, φ.right_inv t w⟩⟩

/-- A motion fixes some point with all its neighbours at all times. -/
theorem exists_eventually_fixed : ∃ w₀ : ℂ, ∀ t, φ t =ᶠ[𝓝 w₀] id := by
  obtain ⟨R, hR⟩ := φ.exists_fixed
  refine ⟨((max R 0 + 1 : ℝ) : ℂ), fun t => ?_⟩
  have h : R < ‖((max R 0 + 1 : ℝ) : ℂ)‖ := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    linarith [le_max_left R 0]
  filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds h] with w hw
  exact hR t w hw.le

end PlaneMotion

/-- A map of the plane as a map of the sphere, fixing the point at infinity. -/
def onSphere (f : ℂ → ℂ) (x : (ClosedOrientedManifold.sphere 2).carrier) :
    (ClosedOrientedManifold.sphere 2).carrier :=
  sphereModel (OnePoint.map f (sphereModel.symm x))

theorem sphereModel_symm_spherePoint (w : ℂ) : sphereModel.symm (spherePoint w) = w :=
  sphereModel.symm_apply_eq.2 (sphereModel_coe w).symm

@[simp]
theorem onSphere_spherePoint (f : ℂ → ℂ) (w : ℂ) : onSphere f (spherePoint w) = spherePoint (f w) :=
  by rw [onSphere, sphereModel_symm_spherePoint, OnePoint.map_some, sphereModel_coe]

@[simp]
theorem onSphere_pole (f : ℂ → ℂ) : onSphere f spherePole = spherePole := by
  rw [onSphere, spherePole, sphereModel.symm_apply_apply, OnePoint.map_infty]

theorem onSphere_comp (f g : ℂ → ℂ) (x : (ClosedOrientedManifold.sphere 2).carrier) :
    onSphere (f ∘ g) x = onSphere f (onSphere g x) := by
  rcases eq_pole_or_exists x with rfl | ⟨w, rfl⟩ <;> simp

theorem onSphere_eq_self {f : ℂ → ℂ} (h : ∀ w, f w = w)
    (x : (ClosedOrientedManifold.sphere 2).carrier) : onSphere f x = x := by
  rcases eq_pole_or_exists x with rfl | ⟨w, rfl⟩ <;> simp [h]

/-- The complement of the images of a large disc is a neighbourhood of the point at infinity. -/
theorem eventually_far_pole (R : ℝ) :
    ∀ᶠ x in 𝓝 spherePole, ∀ w, spherePoint w = x → R ≤ ‖w‖ := by
  have hc : IsClosed (spherePoint '' closedBall 0 R) :=
    ((isCompact_closedBall 0 R).image contMDiff_spherePoint.continuous).isClosed
  have hp : spherePole ∉ spherePoint '' closedBall 0 R := fun ⟨w, _, h⟩ => spherePoint_ne_pole w h
  filter_upwards [hc.isOpen_compl.mem_nhds hp] with x hx w hw
  by_contra h
  exact hx ⟨w, mem_closedBall_zero_iff.2 (not_le.1 h).le, hw⟩

namespace PlaneMotion

variable (φ : PlaneMotion)

/-- The motion of the sphere is smooth in the time and the point together. -/
theorem contMDiff_onSphere :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 2) ∞
      fun p : ℝ × (ClosedOrientedManifold.sphere 2).carrier => onSphere (φ p.1) p.2 := by
  rintro ⟨t, x⟩
  rcases eq_pole_or_exists x with rfl | ⟨w, rfl⟩
  · obtain ⟨R, hR⟩ := φ.exists_fixed
    refine (contMDiff_snd.contMDiffAt (x := (t, spherePole))).congr_of_eventuallyEq ?_
    filter_upwards [continuousAt_snd (eventually_far_pole R)] with p hp
    rcases eq_pole_or_exists p.2 with h | ⟨v, hv⟩
    · rw [h, onSphere_pole]
    · rw [← hv, onSphere_spherePoint, hR _ v (hp v hv)]
  · obtain ⟨Φ, hw, hΦ⟩ := isLocalDiffeomorph_spherePoint w
    have hmem : spherePoint w ∈ Φ.target := hΦ hw ▸ Φ.map_source hw
    have hinv : ContMDiffAt (𝓡 2) 𝓘(ℝ, ℂ) ∞ Φ.symm (spherePoint w) :=
      Φ.symm.contMDiffOn.contMDiffAt (Φ.open_target.mem_nhds hmem)
    have hpair : ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 2)) 𝓘(ℝ, ℝ × ℂ) ∞
        (fun p : ℝ × (ClosedOrientedManifold.sphere 2).carrier => (p.1, Φ.symm p.2))
        (t, spherePoint w) :=
      contMDiffAt_fst.prodMk_space
        (hinv.comp (t, spherePoint w) (f := Prod.snd) contMDiffAt_snd)
    refine ((contMDiff_spherePoint.comp φ.contDiff_toFun.contMDiff).contMDiffAt.comp _
      hpair).congr_of_eventuallyEq ?_
    filter_upwards [continuousAt_snd (Φ.open_target.mem_nhds hmem)] with p hp
    have h : spherePoint (Φ.symm p.2) = p.2 :=
      (hΦ (Φ.map_target hp)).trans (Φ.right_inv hp)
    show onSphere (φ p.1) p.2 = spherePoint (φ p.1 (Φ.symm p.2))
    conv_lhs => rw [← h]
    exact onSphere_spherePoint _ _

theorem contMDiff_onSphere_apply (t : ℝ) : ContMDiff (𝓡 2) (𝓡 2) ∞ (onSphere (φ t)) :=
  ContMDiff.comp (I' := 𝓘(ℝ, ℝ).prod (𝓡 2)) φ.contMDiff_onSphere
    (f := fun x : (ClosedOrientedManifold.sphere 2).carrier => (t, x))
    (contMDiff_const.prodMk contMDiff_id)

theorem onSphere_left_inv (t : ℝ) (x : (ClosedOrientedManifold.sphere 2).carrier) :
    onSphere (φ.symm t) (onSphere (φ t) x) = x := by
  rw [← onSphere_comp]
  exact onSphere_eq_self (φ.left_inv t) x

/-- The diffeomorphism of the sphere at a time. -/
def sphereDiffeo (t : ℝ) : (ClosedOrientedManifold.sphere 2).carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯
    (ClosedOrientedManifold.sphere 2).carrier where
  toFun := onSphere (φ t)
  invFun := onSphere (φ.symm t)
  left_inv := φ.onSphere_left_inv t
  right_inv := φ.symm.onSphere_left_inv t
  contMDiff_toFun := φ.contMDiff_onSphere_apply t
  contMDiff_invFun := φ.symm.contMDiff_onSphere_apply t

@[simp]
theorem sphereDiffeo_apply (t : ℝ) (x : (ClosedOrientedManifold.sphere 2).carrier) :
    φ.sphereDiffeo t x = onSphere (φ t) x :=
  rfl

/-- The motion of the sphere preserves orientation. -/
theorem preserves_sphereDiffeo (t : ℝ) : (ClosedOrientedManifold.sphere 2).orientation.Preserves
    (ClosedOrientedManifold.sphere 2).orientation (φ.sphereDiffeo t) := by
  have := CGP.connectedSpace_sphere
  obtain ⟨w₀, hw₀⟩ := φ.exists_eventually_fixed
  refine (preserves_iff_homeomorphPreserves (φ.sphereDiffeo t)).2
    (homeomorphPreserves_of_preservesOrientationAt contMDiff_spherePoint.continuous.continuousAt
      (preservesOrientationAt_spherePoint w₀)
      ((preservesOrientationAt_spherePoint w₀).congr ?_))
  filter_upwards [hw₀ t] with w hw
  simp [hw]

end PlaneMotion

end BordismPresentation.ModularFunctor

end
