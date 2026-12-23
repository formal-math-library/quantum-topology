/-
Dilations of the sphere about points of the equator and changes of the charts centred there.
-/
import Canon.TopologicalTheories.ConformalBlocks.AndersenUeno.Proofs.Comparison.UprightDiffeo
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Comparison.PlanarTransfer
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Manifold.SphereBoost

/-!
# Dilations about points of the equator

The boost of the sphere towards a point of the equator multiplies the stereographic coordinate
centred there by a positive number, everywhere.  A diffeomorphism which reads as upright in the
chart centred at one point of the equator and at its antipode is upright, so dilations are.

## Main definitions and results

* `FarTopology.ConformalBlocks.dilation α τ`: the boost, `z ↦ exp (-τ) * z` in the chart at `α`.
* `FarTopology.ConformalBlocks.isUpright_of_charts`: uprightness from two antipodal charts.
* `FarTopology.ConformalBlocks.equatorChart_change`: the chart centred elsewhere.
-/

open BordismB BordismB.MarkedSurface
open scoped Manifold ContDiff Topology RealInnerProductSpace
open Filter Set

attribute [local instance] Manifold.fact_finrank_euclideanSpace_succ

noncomputable section

namespace FarTopology.ConformalBlocks

/-- The charts centred on the equator are local diffeomorphisms. -/
theorem isLocalDiffeomorph_equatorChart (α : ℝ) :
    IsLocalDiffeomorph 𝓘(ℝ, ℂ) (𝓡 2) ∞ (equatorChart α) := fun z =>
  Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
    BoundarylessManifold.isInteriorPoint (.of_forall fun _ =>
      (contMDiff_equatorChart α).contMDiffAt)
    (bijective_mfderiv_equatorChart α z)

/-- The charts are periodic in the angle of their centre. -/
theorem equatorChart_periodic (z : ℂ) :
    Function.Periodic (fun α => equatorChart α z) (2 * Real.pi) :=
  fun α => Subtype.ext <| by
    show chartVec (α + 2 * Real.pi) z = chartVec α z
    rw [chartVec_apply, chartVec_apply, Real.cos_add_two_pi, Real.sin_add_two_pi]

/-- The centre of a chart is the point of the equator at its angle. -/
theorem equatorChart_zero (α : ℝ) : (equatorChart α 0).1 = Surface.equatorPoint α := by
  show chartVec α 0 = _
  have h := chartVec_tan α 0 (by simp)
  simpa using h

/-- The chart centred at the antipode reads `-1 / z`. -/
theorem equatorChart_sub_pi' (α : ℝ) {z : ℂ} (hz : z ≠ 0) :
    equatorChart (α - Real.pi) z = equatorChart α (-z⁻¹) := by
  refine Subtype.ext ?_
  show chartVec (α - Real.pi) z = chartVec α (-z⁻¹)
  have hn : 0 < z.re ^ 2 + z.im ^ 2 := by
    simpa [Complex.normSq_apply, sq] using Complex.normSq_pos.2 hz
  rw [chartVec_apply, chartVec_apply, Real.cos_sub_pi, Real.sin_sub_pi]
  ext i
  fin_cases i <;> simp [Complex.inv_re, Complex.inv_im, Complex.normSq_apply, ← sq] <;>
    field_simp <;> ring

/-- The chart centred `δ` further on, in the chart itself. -/
theorem equatorChart_change (μ δ k : ℝ) (hδ : Real.cos (δ / 2) ≠ 0) (hk : Real.tan (δ / 2) = k)
    {z : ℂ} (h : 1 - (k : ℂ) * z ≠ 0) :
    equatorChart (μ + δ) z = equatorChart μ ((z + k) / (1 - k * z)) := by
  subst hk
  exact Subtype.ext (equatorChart_add μ hδ h)

/-- A point is the antipode of the centre of a chart or lies in its range. -/
theorem eq_centre_or_mem_range (α : ℝ) (p : (ClosedOrientedManifold.sphere 2).carrier) :
    p = equatorChart (α - Real.pi) 0 ∨ p ∈ range (equatorChart α) := by
  by_cases h : ⟪Surface.equatorPoint α, p.1⟫ = -1
  · left
    have hn : Surface.equatorPoint α + p.1 = 0 := norm_eq_zero.1 <| by
      rw [← sq_eq_zero_iff, norm_add_sq_real, h, Surface.norm_equatorPoint,
        mem_sphere_zero_iff_norm.1 p.2]
      ring
    refine Subtype.ext ?_
    rw [equatorChart_zero, (add_eq_zero_iff_eq_neg'.1 hn)]
    ext i
    fin_cases i <;> simp [Surface.equatorPoint]
  · exact Or.inr ⟨_, Subtype.ext (chartVec_equatorCoord (mem_sphere_zero_iff_norm.1 p.2) h)⟩

/-- The imaginary part of a coordinate has the height over the plane of the equator as a factor. -/
theorem im_equatorCoord (α : ℝ) (p : EuclideanSpace ℝ (Fin 3)) (hp : p 0 = 0) :
    (equatorCoord α p).im = 0 := by
  rw [← planeEquiv_one, equatorCoord, ContinuousLinearEquiv.apply_symm_apply,
    chartIso_symm_apply]
  simp [StereoSphere.unproj, hp]

/-- The real axis lies on the plane of the equator. -/
theorem chartVec_real_zero (α x : ℝ) : chartVec α (x : ℂ) 0 = 0 := by
  simp [chartVec_apply]

/-- **The change of chart at a real point is upright.** -/
theorem exists_transition {α β x : ℝ} (h : equatorChart β (x : ℂ) ∈ range (equatorChart α)) :
    ∃ (y c : ℝ) (T : ℂ → ℂ) (D : ℂ →L[ℝ] ℂ), 0 < c ∧ D Complex.I = c • Complex.I ∧
      T x = (y : ℂ) ∧ HasFDerivAt T D (x : ℂ) ∧ (∀ t : ℝ, (T t).im = 0) ∧
      equatorChart β =ᶠ[𝓝 (x : ℂ)] fun z => equatorChart α (T z) := by
  obtain ⟨w, hw⟩ := h
  have hw' : chartVec α w = chartVec β x := congrArg Subtype.val hw
  have hwy : w = ((w.re : ℝ) : ℂ) := Complex.ext rfl <| by
    have := im_equatorCoord α _ (chartVec_real_zero β x)
    rw [← hw', equatorCoord_chartVec] at this
    simpa using this
  generalize w.re = y at hwy
  subst hwy
  have hne : ⟪Surface.equatorPoint α, chartVec β x⟫ ≠ -1 := hw' ▸ inner_chartVec_ne α _
  have hc := ((contDiffAt_equatorCoord hne).differentiableAt (by simp)).hasFDerivAt
  have hv := ((contDiff_chartVec β).differentiable (by simp) (x : ℂ)).hasFDerivAt
  have hvI : ∀ γ t : ℝ, fderiv ℝ (chartVec γ) (t : ℂ) Complex.I =
      (2 / (1 + t ^ 2)) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) := fun γ t => by
    have h1 : HasDerivAt (fun s : ℝ => (t : ℂ) + (s : ℂ) * Complex.I) Complex.I 0 := by
      simpa using ((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const Complex.I).const_add
        (t : ℂ)
    exact (((contDiff_chartVec γ).differentiable (by simp) (t : ℂ)).hasFDerivAt
      |>.comp_hasDerivAt_of_eq (0 : ℝ) h1 (by simp)).unique (hasDerivAt_chartVec_I γ t)
  have hid : fderiv ℝ (equatorCoord α) (chartVec β x) (fderiv ℝ (chartVec α) (y : ℂ) Complex.I) =
      Complex.I := by
    have h1 := hc
    rw [← hw'] at h1
    have h2 := h1.comp (y : ℂ) ((contDiff_chartVec α).differentiable (by simp) (y : ℂ)).hasFDerivAt
    rw [show equatorCoord α ∘ chartVec α = id from funext (equatorCoord_chartVec α)] at h2
    rw [← hw']
    exact DFunLike.congr_fun (h2.unique (hasFDerivAt_id _)) Complex.I
  refine ⟨y, (1 + y ^ 2) / (1 + x ^ 2), fun z => equatorCoord α (chartVec β z), _, by positivity,
    ?_, ?_, hc.comp (x : ℂ) hv, fun t => im_equatorCoord α _ (chartVec_real_zero β t), ?_⟩
  · rw [hvI α y, map_smul] at hid
    rw [ContinuousLinearMap.comp_apply, hvI β x, map_smul, ← hid, smul_smul]
    congr 1
    field_simp
  · show equatorCoord α (chartVec β x) = _
    rw [← hw', equatorCoord_chartVec]
  · filter_upwards [(isOpen_ne_fun (continuous_const.inner (contDiff_chartVec β).continuous)
      continuous_const).mem_nhds (show ⟪Surface.equatorPoint α, chartVec β x⟫ ≠ -1 from hne)]
      with z hz
    exact (Subtype.ext (chartVec_equatorCoord (norm_chartVec β z) hz)).symm

/-- What uprightness asks at one real point of a chart. -/
def UprightAt
    (Ψ : (ClosedOrientedManifold.sphere 2).carrier → (ClosedOrientedManifold.sphere 2).carrier)
    (α x : ℝ) : Prop :=
  ∃ (β y c : ℝ) (g : ℂ → ℂ) (D : ℂ →L[ℝ] ℂ), 0 < c ∧
    D Complex.I = c • Complex.I ∧ g (x : ℂ) = (y : ℂ) ∧ HasFDerivAt g D (x : ℂ) ∧
    (∀ᶠ (t : ℝ) in 𝓝 x, (g (t : ℂ)).im = 0) ∧
    (fun z => Ψ (equatorChart α z)) =ᶠ[𝓝 (x : ℂ)] fun z => equatorChart β (g z)

/-- **A diffeomorphism which is upright in the chart at one point of the equator and at the
antipode is upright.** -/
theorem isUpright_of_charts (α : ℝ)
    {Ψ : (ClosedOrientedManifold.sphere 2).carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯
      (ClosedOrientedManifold.sphere 2).carrier}
    (hp : (Manifold.sphereOrientation 2).Preserves (Manifold.sphereOrientation 2) Ψ)
    (h : ∀ x, UprightAt Ψ α x) (h' : UprightAt Ψ (α - Real.pi) 0) : IsUpright Ψ := by
  refine ⟨hp, fun β x => ?_⟩
  obtain ⟨a, hr, hx⟩ : ∃ a, (∀ t : ℝ, equatorChart β (x : ℂ) = equatorChart a (t : ℂ) →
      UprightAt Ψ a t) ∧ equatorChart β (x : ℂ) ∈ range (equatorChart a) := by
    rcases eq_centre_or_mem_range α (equatorChart β (x : ℂ)) with e | e
    · refine ⟨α - Real.pi, fun t ht => ?_, ⟨0, e.symm⟩⟩
      rw [e] at ht
      rwa [← Complex.ofReal_inj.1
        ((injective_equatorChart _ ht).symm.trans Complex.ofReal_zero.symm)]
        at h'
    · exact ⟨α, fun t _ => h t, e⟩
  obtain ⟨y, c, T, D, hc, hD, hy, hT, hTr, hTe⟩ := exists_transition hx
  obtain ⟨γ, z, c', g, D', hc', hD', hz, hg, hgr, hge⟩ :=
    hr y (hTe.eq_of_nhds.trans (congrArg (equatorChart a) hy))
  refine ⟨γ, z, c' * c, g ∘ T, D'.comp D, mul_pos hc' hc, ?_, (congrArg g hy).trans hz,
    (hy.symm ▸ hg).comp (x : ℂ) hT, ?_, ?_⟩
  · rw [ContinuousLinearMap.comp_apply, hD, map_smul, hD', smul_smul, mul_comm]
  · have ht : Tendsto (fun t : ℝ => (T (t : ℂ)).re) (𝓝 x) (𝓝 y) := by
      have := (Complex.continuous_re.tendsto _).comp
        ((hy ▸ hT.continuousAt : Tendsto T (𝓝 (x : ℂ)) (𝓝 (y : ℂ))).comp
          (Complex.continuous_ofReal.tendsto x))
      simpa [Function.comp_def] using this
    filter_upwards [ht.eventually hgr] with t ht'
    show (g (T (t : ℂ))).im = 0
    rwa [show ((T (t : ℂ)).re : ℂ) = T t from Complex.ext rfl (hTr t).symm] at ht'
  · have hT' : Tendsto T (𝓝 (x : ℂ)) (𝓝 (y : ℂ)) := hy ▸ hT.continuousAt
    filter_upwards [hTe, hT'.eventually hge] with w h1 h2
    exact (congrArg Ψ h1).trans h2

/-- The boost of the sphere towards the point of the equator at `α`. -/
def dilation (α τ : ℝ) : (ClosedOrientedManifold.sphere 2).carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯
    (ClosedOrientedManifold.sphere 2).carrier where
  toFun := Manifold.spherePull (Surface.norm_equatorPoint α) τ
  invFun := Manifold.spherePull (Surface.norm_equatorPoint α) (-τ)
  left_inv p := (Manifold.spherePull_add (Surface.norm_equatorPoint α) (-τ) τ p).symm.trans
    (by rw [neg_add_cancel]; exact Manifold.spherePull_zero _ p)
  right_inv p := (Manifold.spherePull_add (Surface.norm_equatorPoint α) τ (-τ) p).symm.trans
    (by rw [add_neg_cancel]; exact Manifold.spherePull_zero _ p)
  contMDiff_toFun :=
    Manifold.contMDiff_sphereBoost_apply (Surface.norm_equatorPoint α)
      (Real.cosh_sq_sub_sinh_sq τ) (Real.cosh_pos τ)
  contMDiff_invFun :=
    Manifold.contMDiff_sphereBoost_apply (Surface.norm_equatorPoint α)
      (Real.cosh_sq_sub_sinh_sq (-τ)) (Real.cosh_pos (-τ))

/-- The inverse is the opposite boost. -/
theorem dilation_symm_apply (α τ : ℝ) (p : (ClosedOrientedManifold.sphere 2).carrier) :
    (dilation α τ).symm p = dilation α (-τ) p :=
  rfl

/-- **The boost is a dilation in the chart at its centre.** -/
theorem dilation_equatorChart (α τ : ℝ) (z : ℂ) :
    dilation α τ (equatorChart α z) = equatorChart α ((Real.exp (-τ) : ℝ) * z) := by
  refine Subtype.ext ?_
  show Manifold.boostVec (Surface.equatorPoint α) (Real.sinh τ) (Real.cosh τ) (chartVec α z) = _
  show _ = chartVec α ((Real.exp (-τ) : ℝ) * z)
  rw [Manifold.boostVec, inner_chartVec, chartVec_apply, chartVec_apply, Real.sinh_eq,
    Real.cosh_eq, Real.exp_neg]
  have he := Real.exp_pos τ
  generalize Real.exp τ = e at he
  have hq : 0 < 1 + z.re ^ 2 + z.im ^ 2 := by positivity
  have hp : 0 < e ^ 2 + z.re ^ 2 + z.im ^ 2 := by positivity
  have hD : (e + e⁻¹) / 2 +
      (e - e⁻¹) / 2 * ((1 - z.re ^ 2 - z.im ^ 2) / (1 + z.re ^ 2 + z.im ^ 2)) =
        (e ^ 2 + z.re ^ 2 + z.im ^ 2) / (e * (1 + z.re ^ 2 + z.im ^ 2)) := by
    field_simp
    ring
  have hE : (1 + (((e⁻¹ : ℝ) : ℂ) * z).re ^ 2 + (((e⁻¹ : ℝ) : ℂ) * z).im ^ 2) =
      (e ^ 2 + z.re ^ 2 + z.im ^ 2) / e ^ 2 := by
    simp only [Complex.re_ofReal_mul, Complex.im_ofReal_mul]
    field_simp
  rw [hD, hE, inv_div, inv_div]
  ext i
  fin_cases i <;> simp [Surface.equatorPoint] <;> field_simp <;> ring

/-- In the antipodal chart the boost is the opposite dilation. -/
theorem dilation_equatorChart_sub_pi (α τ : ℝ) (z : ℂ) :
    dilation α τ (equatorChart (α - Real.pi) z) =
      equatorChart (α - Real.pi) ((Real.exp τ : ℝ) * z) := by
  refine Eq.trans (Subtype.ext ?_) ((dilation_equatorChart (α - Real.pi) (-τ) z).trans ?_)
  · show Manifold.boostVec (Surface.equatorPoint α) (Real.sinh τ) (Real.cosh τ) _ =
      Manifold.boostVec (Surface.equatorPoint (α - Real.pi)) (Real.sinh (-τ)) (Real.cosh (-τ)) _
    rw [show Surface.equatorPoint (α - Real.pi) = -Surface.equatorPoint α from by
      ext i
      fin_cases i <;> simp [Surface.equatorPoint]]
    simp [Manifold.boostVec, inner_neg_left]
    module
  · rw [neg_neg]

/-- The boosts keep the orientation. -/
theorem preserves_dilation (α τ : ℝ) :
    (Manifold.sphereOrientation 2).Preserves (Manifold.sphereOrientation 2) (dilation α τ) :=
  (Manifold.sphereOrientation 2).preserves_of_diffeomorph_family (dilation α)
    (Manifold.contMDiff_spherePull (Surface.norm_equatorPoint α))
    (Diffeomorph.ext fun p => Manifold.spherePull_zero (Surface.norm_equatorPoint α) p) τ

/-- A dilation of the plane is upright at every real point. -/
theorem uprightAt_mul {Ψ : (ClosedOrientedManifold.sphere 2).carrier →
    (ClosedOrientedManifold.sphere 2).carrier} {α s : ℝ} (hs : 0 < s)
    (h : ∀ z, Ψ (equatorChart α z) = equatorChart α ((s : ℂ) * z)) (x : ℝ) : UprightAt Ψ α x :=
  ⟨α, s * x, s, fun z => (s : ℂ) * z, s • ContinuousLinearMap.id ℝ ℂ, hs, rfl,
    (Complex.ofReal_mul s x).symm, by
      refine ((hasFDerivAt_id (x : ℂ)).const_smul s).congr_of_eventuallyEq ?_
      exact Eventually.of_forall fun z => (Complex.real_smul (x := s) (z := z)).symm,
    Eventually.of_forall fun t => by simp, Eventually.of_forall h⟩

/-- **Boosts are upright.** -/
theorem isUpright_dilation (α τ : ℝ) : IsUpright (dilation α τ) :=
  isUpright_of_charts α (preserves_dilation α τ)
    (uprightAt_mul (Real.exp_pos _) (dilation_equatorChart α τ))
    (uprightAt_mul (Real.exp_pos _) (dilation_equatorChart_sub_pi α τ) 0)

/-- The inverse of a boost is upright. -/
theorem isUpright_dilation_symm (α τ : ℝ) : IsUpright (dilation α τ).symm := by
  rw [show (dilation α τ).symm = dilation α (-τ) from
    Diffeomorph.ext (dilation_symm_apply α τ)]
  exact isUpright_dilation α (-τ)

/-- The inverse of a rotation about the polar axis is upright. -/
theorem isUpright_polarTurn_symm (a : ℝ) : IsUpright (polarTurn a).symm := by
  rw [show (polarTurn a).symm = polarTurn (-a) from Diffeomorph.ext fun p =>
    (polarTurn a).injective <| by
      show polarTurn a ((polarTurn a).symm p) = polarTurn a (polarTurn (-a) p)
      rw [(polarTurn a).apply_symm_apply]
      rcases eq_centre_or_mem_range 0 p with rfl | ⟨z, rfl⟩ <;>
        rw [polarTurn_equatorChart, polarTurn_equatorChart, neg_add_cancel_right]]
  exact isUpright_polarTurn (-a)

end FarTopology.ConformalBlocks

end
