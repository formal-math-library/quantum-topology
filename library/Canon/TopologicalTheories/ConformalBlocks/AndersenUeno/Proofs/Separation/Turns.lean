/-
Turns and boosts of the sphere which keep the two halves of the great circle of the standard points.
-/
import Canon.Bordism.StandardMarkedSphere
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.StandardSpheres.Collapse
import Canon.Lemmas.Manifold.Orientation.DiffeomorphFamily
import Canon.Lemmas.Manifold.Orientation.Sphere
import Canon.Lemmas.Manifold.SphereBoost
import Canon.Lemmas.Surface.StandardSphereRotation
import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc

/-!
# Maps of the sphere which keep the circle of the standard points

The circle `x₀ = 0` carries the standard points, and the rays there point to `x₀ > 0`.  A map
which commutes with the mirror `x₀ ↦ -x₀` and multiplies `x₀` by a positive factor keeps the
circle, its two sides and these rays.  Turns about the first axis, boosts along the last one and
the two foldings are such maps.

## Main definitions and results

* `FarTopology.ConformalBlocks.Separation.turn θ t`: a boost followed by a turn.
* `FarTopology.ConformalBlocks.Separation.IsAxialAt f x`: the maps above.
* `FarTopology.ConformalBlocks.Separation.exists_mfderiv_eq_smul`: they keep the standard rays.
-/

open BordismB BordismB.MarkedSurface FarTopology.ConformalBlocks.StandardSpheres Manifold Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

attribute [local instance] Manifold.fact_finrank_euclideanSpace_succ

noncomputable section

namespace FarTopology.ConformalBlocks.Separation

/-- The last coordinate vector has length one. -/
theorem norm_axis : ‖(EuclideanSpace.single 2 1 : E3)‖ = 1 := by simp

/-- The turn of the sphere by `θ` about the first axis. -/
def rotate (θ : ℝ) : Sphere2 ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ Sphere2 where
  toEquiv := sphereEquiv (Surface.rotAxis θ)
  contMDiff_toFun := (contMDiff_sphereEquiv (n := 2) (Surface.rotAxis θ)).of_le le_top
  contMDiff_invFun := (contMDiff_sphereEquiv (n := 2) (Surface.rotAxis θ).symm).of_le le_top

/-- The boost of the sphere along the last axis with the parameter `t`. -/
def push (t : ℝ) : Sphere2 ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ Sphere2 where
  toFun := spherePull norm_axis t
  invFun := spherePull norm_axis (-t)
  left_inv y := by rw [← spherePull_add, neg_add_cancel, spherePull_zero]
  right_inv y := by rw [← spherePull_add, add_neg_cancel, spherePull_zero]
  contMDiff_toFun := contMDiff_sphereBoost_apply (n := 2) norm_axis
    (Real.cosh_sq_sub_sinh_sq t) (Real.cosh_pos t)
  contMDiff_invFun := contMDiff_sphereBoost_apply (n := 2) norm_axis
    (Real.cosh_sq_sub_sinh_sq (-t)) (Real.cosh_pos (-t))

/-- A boost by `t` followed by the turn by `θ`. -/
def turn (θ t : ℝ) : Sphere2 ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ Sphere2 :=
  (push t).trans (rotate θ)

/-- The coordinates of a turned point. -/
theorem rotate_apply (θ : ℝ) (y : Sphere2) : (rotate θ y : E3) = !₂[(y : E3) 0,
    Real.cos θ * (y : E3) 1 - Real.sin θ * (y : E3) 2,
    Real.sin θ * (y : E3) 1 + Real.cos θ * (y : E3) 2] :=
  Surface.rotAxis_apply θ y

/-- The denominator of a boost is positive. -/
theorem push_denom_pos (t : ℝ) (y : Sphere2) :
    0 < Real.cosh t + Real.sinh t * (y : E3) 2 := by
  simpa [EuclideanSpace.inner_single_left] using
    boost_denom_pos norm_axis (Real.cosh_sq_sub_sinh_sq t) (Real.cosh_pos t) y

/-- The coordinates of a boosted point. -/
theorem push_apply (t : ℝ) (y : Sphere2) : (push t y : E3) =
    !₂[(y : E3) 0 / (Real.cosh t + Real.sinh t * (y : E3) 2),
      (y : E3) 1 / (Real.cosh t + Real.sinh t * (y : E3) 2),
      (Real.sinh t + Real.cosh t * (y : E3) 2) / (Real.cosh t + Real.sinh t * (y : E3) 2)] := by
  have h := inner_sphereBoost norm_axis (Real.cosh_sq_sub_sinh_sq t) (Real.cosh_pos t) y
  have h' := fun (u : E3) hu =>
    inner_sphereBoost_of_orthogonal norm_axis (Real.cosh_sq_sub_sinh_sq t) (Real.cosh_pos t)
      (u := u) hu y
  have h0 := h' (EuclideanSpace.single 0 1) (by simp [EuclideanSpace.inner_single_left])
  have h1 := h' (EuclideanSpace.single 1 1) (by simp [EuclideanSpace.inner_single_left])
  simp only [EuclideanSpace.inner_single_left, map_one, one_mul] at h h0 h1
  ext i
  fin_cases i
  · exact h0
  · exact h1
  · exact h

/-- The turns preserve the orientation of the sphere. -/
theorem preserves_rotate (θ : ℝ) :
    (sphereOrientation 2).Preserves (sphereOrientation 2) (rotate θ) :=
  (preserves_sphereEquiv_iff 2 _).2 (Surface.det_rotAxis_pos θ)

/-- The boosts preserve the orientation of the sphere. -/
theorem preserves_push (t : ℝ) :
    (sphereOrientation 2).Preserves (sphereOrientation 2) (push t) :=
  (sphereOrientation 2).preserves_of_diffeomorph_family push
    (contMDiff_spherePull (n := 2) norm_axis)
    (Diffeomorph.ext fun y => by exact spherePull_zero norm_axis y) t

/-- Boosts and turns preserve the orientation of the sphere. -/
theorem preserves_turn (θ t : ℝ) :
    (sphereOrientation 2).Preserves (sphereOrientation 2) (turn θ t) := fun x =>
  (preserves_rotate θ _).comp (preserves_push t x) ((rotate θ).mdifferentiable (by simp) _)
    ((push t).mdifferentiable (by simp) _)

/-- The coordinates of a boosted and turned point. -/
theorem turn_apply (θ t : ℝ) (y : Sphere2) : (turn θ t y : E3) =
    !₂[(y : E3) 0 / (Real.cosh t + Real.sinh t * (y : E3) 2),
      (Real.cos θ * (y : E3) 1 - Real.sin θ * (Real.sinh t + Real.cosh t * (y : E3) 2)) /
        (Real.cosh t + Real.sinh t * (y : E3) 2),
      (Real.sin θ * (y : E3) 1 + Real.cos θ * (Real.sinh t + Real.cosh t * (y : E3) 2)) /
        (Real.cosh t + Real.sinh t * (y : E3) 2)] := by
  show (rotate θ (push t y) : E3) = _
  rw [rotate_apply, push_apply]
  ext i
  fin_cases i <;> simp <;> ring

/-- The mirror image at the plane of the standard points. -/
def IsMirror (y y' : Sphere2) : Prop :=
  (y' : E3) 0 = -(y : E3) 0 ∧ (y' : E3) 1 = (y : E3) 1 ∧ (y' : E3) 2 = (y : E3) 2

/-- The map commutes with the mirror and multiplies the first coordinate by a factor positive
at `x`. -/
def IsAxialAt (f : Sphere2 → Sphere2) (x : Sphere2) : Prop :=
  (∀ y y', IsMirror y y' → IsMirror (f y) (f y')) ∧
    ∃ m : Sphere2 → ℝ, Continuous m ∧ 0 < m x ∧ ∀ y, (f y : E3) 0 = m y * (y : E3) 0

/-- Composites of axial maps are axial. -/
theorem IsAxialAt.comp {f g : Sphere2 → Sphere2} {x : Sphere2} (hg : IsAxialAt g (f x))
    (hf : IsAxialAt f x) (hc : Continuous f) : IsAxialAt (g ∘ f) x := by
  obtain ⟨hf1, m, hm, hmx, hfm⟩ := hf
  obtain ⟨hg1, n, hn, hnx, hgn⟩ := hg
  refine ⟨fun y y' h => hg1 _ _ (hf1 _ _ h), fun y => n (f y) * m y, (hn.comp hc).mul hm,
    mul_pos hnx hmx, fun y => ?_⟩
  show (g (f y) : E3) 0 = _
  rw [hgn, hfm]
  ring

/-- The turns are axial. -/
theorem isAxialAt_rotate (θ : ℝ) (x : Sphere2) : IsAxialAt (rotate θ) x := by
  refine ⟨fun y y' ⟨h0, h1, h2⟩ => ?_, fun _ => 1, continuous_const, one_pos, fun y => ?_⟩
  · simp [IsMirror, rotate_apply, h0, h1, h2]
  · simp [rotate_apply]

/-- The coordinates of the sphere are continuous. -/
theorem continuous_coordinate (i : Fin 3) : Continuous fun y : Sphere2 => (y : E3) i :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp continuous_subtype_val

/-- Boosts and turns are axial. -/
theorem isAxialAt_turn (θ t : ℝ) (x : Sphere2) : IsAxialAt (turn θ t) x := by
  refine ⟨fun y y' ⟨h0, h1, h2⟩ => ?_,
    fun y => (Real.cosh t + Real.sinh t * (y : E3) 2)⁻¹,
    (continuous_const.add (continuous_const.mul (continuous_coordinate 2))).inv₀
      fun y => (push_denom_pos t y).ne',
    inv_pos.2 (push_denom_pos t x), fun y => ?_⟩
  · simp [IsMirror, turn_apply, h0, h1, h2, neg_div]
  · simp [turn_apply, div_eq_inv_mul]

/-- The foldings are axial on their hemispheres. -/
theorem isAxialAt_fold {e : ℝ} (he : e = 1 ∨ e = -1) {x : Sphere2} (hx : 0 < e * height x) :
    IsAxialAt (fold he) x := by
  refine ⟨fun y y' ⟨h0, h1, h2⟩ => ?_, fun y => e * (2 * (y : E3) 2),
    continuous_const.mul (continuous_const.mul (continuous_coordinate 2)), ?_, fun y => ?_⟩
  · simp [IsMirror, coe_fold, foldVec, h0, h1, h2]
  · have : 0 < e * (x : E3) 2 := hx
    linarith
  · simp [coe_fold, foldVec]
    ring

/-- A curve crossing the circle of the standard points upwards, evenly in the mirror. -/
def IsClimbing (γ : ℝ → Sphere2) : Prop :=
  (∀ t, IsMirror (γ t) (γ (-t))) ∧
    ∃ l : ℝ → ℝ, ContinuousAt l 0 ∧ 0 < l 0 ∧ ∀ t, (γ t : E3) 0 = l t * t

/-- An axial map carries climbing curves to climbing curves. -/
theorem IsClimbing.map {f : Sphere2 → Sphere2} {γ : ℝ → Sphere2} (hγ : IsClimbing γ)
    (hf : IsAxialAt f (γ 0)) (hc : ContinuousAt γ 0) : IsClimbing (f ∘ γ) := by
  obtain ⟨hγ1, l, hl, hl0, hγl⟩ := hγ
  obtain ⟨hf1, m, hm, hm0, hfm⟩ := hf
  refine ⟨fun t => hf1 _ _ (hγ1 t), fun t => m (γ t) * l t, (hm.continuousAt.comp hc).mul hl,
    mul_pos hm0 hl0, fun t => ?_⟩
  show (f (γ t) : E3) 0 = _
  rw [hfm, hγl]
  ring

/-- The meridians at the standard points are climbing. -/
theorem isClimbing_standardMeridian (n : ℕ) (j : Fin n) :
    IsClimbing (standardMeridian n j) := by
  refine ⟨fun t => ?_, Real.sinc, Real.continuous_sinc.continuousAt, by simp, fun t => ?_⟩
  · simp [IsMirror, standardMeridian]
  · show Real.sin t = _
    rcases eq_or_ne t 0 with rfl | ht
    · simp
    · rw [Real.sinc_of_ne_zero ht, div_mul_cancel₀ _ ht]

/-- The velocity in space of a climbing curve is a positive multiple of the first coordinate
vector. -/
theorem IsClimbing.exists_fderiv_eq {γ : ℝ → Sphere2} (h : IsClimbing γ)
    (hd : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 2) γ 0) :
    ∃ c > (0 : ℝ), fderiv ℝ (fun t => (γ t : E3)) 0 1 = EuclideanSpace.single 0 c := by
  obtain ⟨h1, l, hl, hl0, hγl⟩ := h
  refine ⟨l 0, hl0, ?_⟩
  have hg : DifferentiableAt ℝ (fun t => (γ t : E3)) 0 :=
    mdifferentiableAt_iff_differentiableAt.1 ((mdifferentiableAt_coe_sphere (γ 0)).comp 0 hd)
  have hi : ∀ i : Fin 3, HasDerivAt (fun t => (γ t : E3) i)
      ((fderiv ℝ (fun t => (γ t : E3)) 0 1) i) 0 := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt 0 hg.hasFDerivAt.hasDerivAt
  have hfirst : HasDerivAt (fun t => (γ t : E3) 0) (l 0) 0 := by
    rw [hasDerivAt_iff_tendsto_slope]
    refine (hl.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
    refine eventually_nhdsWithin_of_forall fun t ht => ?_
    rw [Set.mem_compl_singleton_iff] at ht
    simp [slope_def_field, hγl, ht]
  have hrest : ∀ i : Fin 3, (∀ t, (γ (-t) : E3) i = (γ t : E3) i) →
      (fderiv ℝ (fun t => (γ t : E3)) 0 1) i = 0 := fun i he => by
    have h2 := HasDerivAt.scomp (0 : ℝ) (g₁ := fun t => (γ t : E3) i)
      (h := fun t : ℝ => -t) (h' := -1) (by rw [neg_zero]; exact hi i) (hasDerivAt_neg _)
    have h3 := h2.unique ((hi i).congr_of_eventuallyEq (Eventually.of_forall fun t => he t))
    simp only [smul_eq_mul] at h3
    linarith
  ext i
  fin_cases i
  · simpa using (hi 0).unique hfirst
  · simpa using hrest 1 fun t => (h1 t).2.1
  · simpa using hrest 2 fun t => (h1 t).2.2

/-- **Climbing curves at a standard point go in the standard direction**. -/
theorem IsClimbing.exists_mfderiv_eq_smul {γ : ℝ → Sphere2} (h : IsClimbing γ) {n : ℕ}
    {j : Fin n} (h0 : γ 0 = standardPoint n j) (hd : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 2) γ 0) :
    ∃ c > (0 : ℝ), (mfderiv 𝓘(ℝ, ℝ) (𝓡 2) γ 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 2)) =
      c • (standardVector n j : EuclideanSpace ℝ (Fin 2)) := by
  have hm : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 2) (M' := Sphere2) (standardMeridian n j) 0 :=
    (contMDiff_standardMeridian n j).mdifferentiableAt (by simp)
  obtain ⟨a, ha, hγ⟩ := h.exists_fderiv_eq hd
  obtain ⟨b, hb, hμ⟩ := (isClimbing_standardMeridian n j).exists_fderiv_eq hm
  refine ⟨a / b, div_pos ha hb, injective_mvfderiv_subtypeVal_sphere (standardPoint n j) ?_⟩
  let D : EuclideanSpace ℝ (Fin 2) →L[ℝ] E3 :=
    mfderiv (𝓡 2) 𝓘(ℝ, E3) (fun y : Sphere2 => (y : E3)) (standardPoint n j)
  have key : ∀ δ : ℝ → Sphere2, δ 0 = standardPoint n j → MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 2) δ 0 →
      D (mfderiv 𝓘(ℝ, ℝ) (𝓡 2) δ 0 (1 : ℝ)) = fderiv ℝ (fun t => (δ t : E3)) 0 1 := by
    intro δ hδ hδd
    have h1 := mfderiv_comp_apply (0 : ℝ) (mdifferentiableAt_coe_sphere (δ 0)) hδd (1 : ℝ)
    rw [mfderiv_eq_fderiv, hδ] at h1
    exact h1.symm
  show D _ = D _
  refine (key γ h0 hd).trans ?_
  refine Eq.trans ?_ ((D.map_smul (a / b) _).trans
    (congrArg ((a / b) • ·) (key _ rfl hm))).symm
  rw [hγ, hμ]
  ext i
  fin_cases i <;> simp [div_mul_cancel₀ a hb.ne']

/-- An axial map carries the standard ray to the standard ray. -/
theorem exists_mfderiv_eq_smul {f : Sphere2 → Sphere2} {m n : ℕ} {i : Fin m} {j : Fin n}
    (hf : IsAxialAt f (standardPoint m i)) (hx : f (standardPoint m i) = standardPoint n j)
    (hd : MDifferentiableAt (𝓡 2) (𝓡 2) f (standardPoint m i)) :
    ∃ c > (0 : ℝ), (mfderiv (𝓡 2) (𝓡 2) f (standardPoint m i) (standardVector m i) :
      EuclideanSpace ℝ (Fin 2)) = c • (standardVector n j : EuclideanSpace ℝ (Fin 2)) := by
  have hm : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 2) (M' := Sphere2) (standardMeridian m i) 0 :=
    (contMDiff_standardMeridian m i).mdifferentiableAt (by simp)
  obtain ⟨c, hc, hv⟩ := ((isClimbing_standardMeridian m i).map hf
    hm.continuousAt).exists_mfderiv_eq_smul hx (hd.comp 0 hm)
  exact ⟨c, hc, (mfderiv_comp_apply (0 : ℝ) hd hm (1 : ℝ)).symm.trans hv⟩

end FarTopology.ConformalBlocks.Separation

end
