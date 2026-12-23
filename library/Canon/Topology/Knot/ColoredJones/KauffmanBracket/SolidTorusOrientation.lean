import Canon.Topology.Knot.ColoredJones.KauffmanBracket
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.LinearAlgebra.Orientation

noncomputable section

open Set Filter Topology
open scoped Manifold ContDiff

namespace SolidTorus

attribute [local instance] finrank_real_complex_fact'

/-- The model vector space `ℝ¹` of the circle.
See more: none (infrastructure: Mathlib's model of the circle).
Catalogue: infrastructure. -/
abbrev E1 := EuclideanSpace ℝ (Fin 1)

/-- The unit vector of `ℝ¹`.
See more: none (infrastructure).
Catalogue: infrastructure. -/
def e1 : E1 := EuclideanSpace.single 0 1

/-- Every vector of `ℝ¹` is its coordinate times the unit vector.
See more: none (infrastructure, linear algebra).
Catalogue: infrastructure. -/
theorem eq_smul_e1 (v : E1) : v = v 0 • e1 := by
  ext i
  fin_cases i
  simp only [Fin.zero_eta, Fin.isValue, e1, PiLp.smul_apply, PiLp.single_eq_same, smul_eq_mul,
    mul_one]

/-- The differential at `x` of the inclusion of the circle in `ℂ`, read in the chart at `x`.
See more: none (infrastructure).
Catalogue: infrastructure. -/
def circleJ (x : Circle) : E1 →L[ℝ] ℂ := mfderiv (𝓡 1) 𝓘(ℝ, ℂ) (fun z : Circle ↦ (z : ℂ)) x

/-- The differential of the inclusion of the circle is injective.
See more: none (infrastructure).
Catalogue: infrastructure. -/
theorem circleJ_injective (x : Circle) : Function.Injective (circleJ x) := by
  have h := injective_mvfderiv_subtypeVal_sphere (E := ℂ) (n := 1) x
  exact h

/-- The range of the differential of the inclusion at `x` is orthogonal to `x`.
See more: none (infrastructure).
Catalogue: infrastructure. -/
theorem circleJ_inner (x : Circle) (v : E1) : inner ℝ (x : ℂ) (circleJ x v) = 0 := by
  have h := range_mvfderiv_subtypeVal (E := ℂ) (n := 1) x
  have hv : circleJ x v ∈ (ℝ ∙ (x : ℂ))ᗮ := by
    rw [← h]
    exact LinearMap.mem_range_self _ v
  exact Submodule.mem_orthogonal_singleton_iff_inner_right.mp hv

/-- The sign number of the circle at `x`: `Im (x̄ · J e₁)`, the determinant `det (x, J e₁)` in
the basis `1, i` of `ℂ` (the position vector first), `J` the differential of the inclusion read
in the chart at `x`.
See more: none (infrastructure).
Catalogue: infrastructure. -/
def circleSign (x : Circle) : ℝ := ((starRingEnd ℂ) (x : ℂ) * circleJ x e1).im

/-- The sign number of the circle does not vanish.
See more: none (infrastructure).
Catalogue: infrastructure. -/
theorem circleSign_ne_zero (x : Circle) : circleSign x ≠ 0 := by
  intro h
  have hre : ((starRingEnd ℂ) (x : ℂ) * circleJ x e1).re = 0 := by
    have := circleJ_inner x e1
    rwa [Complex.inner, mul_comm] at this
  have h0 : (starRingEnd ℂ) (x : ℂ) * circleJ x e1 = 0 := Complex.ext hre h
  have hx : (starRingEnd ℂ) (x : ℂ) ≠ 0 := by
    simp only [ne_eq, map_eq_zero, Circle.coe_ne_zero, not_false_eq_true]
  have hv : circleJ x e1 = 0 := (mul_eq_zero.1 h0).resolve_left hx
  have he : e1 ≠ 0 := by
    intro h'
    have := congrArg (fun v : E1 ↦ v 0) h'
    simp only [Fin.isValue, e1, PiLp.single_eq_same, PiLp.zero_apply, one_ne_zero] at this
  exact he (circleJ_injective x (by rw [hv, map_zero]))

/-- The inverse of the chart of the circle at `x`, composed with the inclusion in `ℂ`.
See more: none (infrastructure).
Catalogue: infrastructure. -/
def circleG (x : Circle) (w : E1) : ℂ := ((extChartAt (𝓡 1) x).symm w : Circle)

/-- `circleG x` is smooth on all of `ℝ¹`.
See more: none (infrastructure).
Catalogue: infrastructure. -/
theorem circleG_contDiff (x : Circle) : ContDiff ℝ ∞ (circleG x) := by
  let y : Metric.sphere (0 : ℂ) 1 := x
  let U : (ℝ ∙ ((-y : Metric.sphere (0 : ℂ) 1) : ℂ))ᗮ ≃ₗᵢ[ℝ] E1 :=
      (OrthonormalBasis.fromOrthogonalSpanSingleton 1 (ne_zero_of_mem_unit_sphere (-y))).repr
  exact ((contDiff_stereoInvFunAux.comp
    (ℝ ∙ ((-y : Metric.sphere (0 : ℂ) 1) : ℂ))ᗮ.subtypeL.contDiff).comp U.symm.contDiff)

/-- The inclusion of the circle is differentiable.
See more: none (infrastructure).
Catalogue: infrastructure. -/
theorem circle_mdiff_val (x : Circle) :
    MDifferentiableAt (𝓡 1) 𝓘(ℝ, ℂ) (fun z : Circle ↦ (z : ℂ)) x :=
  (contMDiff_coe_sphere (E := ℂ) (n := 1) (m := 1) x).mdifferentiableAt one_ne_zero

/-- The differential at `y` of the chart of the circle at `x`.
See more: none (infrastructure).
Catalogue: infrastructure. -/
def circleChartD (x y : Circle) : E1 →L[ℝ] E1 := mfderiv (𝓡 1) 𝓘(ℝ, E1) (extChartAt (𝓡 1) x) y

/-- Chain rule for the inclusion of the circle through the chart at `x`.
See more: none (infrastructure).
Catalogue: infrastructure. -/
theorem circleJ_chain (x y : Circle) (hy : y ∈ (chartAt E1 x).source) :
    circleJ y = (fderiv ℝ (circleG x) (extChartAt (𝓡 1) x y)).comp (circleChartD x y) := by
  have h1 : MDifferentiableAt (𝓡 1) 𝓘(ℝ, E1) (extChartAt (𝓡 1) x) y :=
    mdifferentiableAt_extChartAt hy
  have h2 : MDifferentiableAt 𝓘(ℝ, E1) 𝓘(ℝ, ℂ) (circleG x) (extChartAt (𝓡 1) x y) :=
    ((circleG_contDiff x).differentiable (by norm_num)).differentiableAt.mdifferentiableAt
  have h3 := mfderiv_comp y h2 h1
  rw [mfderiv_eq_fderiv] at h3
  refine Eq.trans ?_ h3
  unfold circleJ
  apply Filter.EventuallyEq.mfderiv_eq
  have hs : (extChartAt (𝓡 1) x).source ∈ nhds y := by
    apply extChartAt_source_mem_nhds'
    rwa [extChartAt_source]
  filter_upwards [hs] with z hz
  simp only [Function.comp, circleG]
  rw [(extChartAt (𝓡 1) x).left_inv hz]

/-- `circleG x` undoes the chart at `x` on its domain.
See more: none (infrastructure).
Catalogue: infrastructure. -/
theorem circleG_chart (x y : Circle) (hy : y ∈ (chartAt E1 x).source) :
    circleG x (extChartAt (𝓡 1) x y) = (y : ℂ) := by
  unfold circleG
  rw [(extChartAt (𝓡 1) x).left_inv (by rwa [extChartAt_source])]

/-- The sign number read in the chart at `x`, at the chart point `w`.
See more: none (infrastructure).
Catalogue: infrastructure. -/
def circleEta (x : Circle) (w : E1) : ℝ :=
  ((starRingEnd ℂ) (circleG x w) * fderiv ℝ (circleG x) w e1).im

/-- `circleEta x` is continuous.
See more: none (infrastructure).
Catalogue: infrastructure. -/
theorem continuous_circleEta (x : Circle) : Continuous (circleEta x) := by
  unfold circleEta
  refine Complex.continuous_im.comp (Continuous.mul ?_ ?_)
  · exact Complex.continuous_conj.comp (circleG_contDiff x).continuous
  · exact ((circleG_contDiff x).continuous_fderiv (by norm_num)).clm_apply continuous_const

/-- The sign number at `x` is `circleEta x` at the chart point of `x`.
See more: none (infrastructure).
Catalogue: infrastructure. -/
theorem circleSign_eq_eta (x : Circle) : circleSign x = circleEta x (extChartAt (𝓡 1) x x) := by
  have hJ : circleJ x = (fderiv ℝ (circleG x) (extChartAt (𝓡 1) x x)).comp (circleChartD x x) :=
    circleJ_chain x x (mem_chart_source E1 x)
  have hD : circleChartD x x = ContinuousLinearMap.id ℝ E1 := by
    unfold circleChartD
    exact mfderiv_extChartAt_self
  rw [circleSign, circleEta, hJ, hD, circleG_chart x x (mem_chart_source E1 x)]
  rfl

/-- The sign number at `y`, read in the chart at `x`: the coordinate of the differential of the
chart times `circleEta x` at the chart point of `y`.
See more: none (infrastructure).
Catalogue: infrastructure. -/
theorem circleSign_chain (x y : Circle) (hy : y ∈ (chartAt E1 x).source) :
    circleSign y = circleChartD x y e1 0 * circleEta x (extChartAt (𝓡 1) x y) := by
  rw [circleSign, circleJ_chain x y hy, ContinuousLinearMap.comp_apply]
  conv_lhs => rw [eq_smul_e1 (circleChartD x y e1), map_smul]
  rw [circleEta, circleG_chart x y hy, Complex.real_smul, mul_left_comm, Complex.im_ofReal_mul]

/-- The model vector space `ℝ¹ × ℝ²` of the solid torus.
See more: none (infrastructure: the model of `SolidTorus.model`).
Catalogue: infrastructure. -/
abbrev E := E1 × ℝ × ℝ

/-- The model vector space of the solid torus has dimension `3`.
See more: none (infrastructure, linear algebra).
Catalogue: infrastructure. -/
theorem finrank_E : Module.finrank ℝ E = 3 := Fact.out

/-- The coordinate identification `ℝ³ ≃ ℝ¹ × ℝ²`, `(a, b, c) ↦ (a e₁, b, c)`.
See more: none (infrastructure, linear algebra).
Catalogue: infrastructure. -/
def coordEquiv : (ℝ × ℝ × ℝ) ≃L[ℝ] E :=
  (((EuclideanSpace.equiv (Fin 1) ℝ).trans
    (ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ)).symm).prodCongr
    (ContinuousLinearEquiv.refl ℝ (ℝ × ℝ))

/-- The standard orientation of the model space `ℝ¹ × ℝ²`: the image of the standard orientation
of `ℝ³` (`Canon.Skein.StandardBall.orientation`) under `coordEquiv`, indexed by
`Fin (finrank ℝ E)`.
See more: none (infrastructure, linear algebra).
Catalogue: infrastructure. -/
def stdOrientation : Orientation ℝ E (Fin (Module.finrank ℝ E)) :=
  Orientation.reindex ℝ E (finCongr finrank_E).symm
    (Orientation.map (Fin 3) coordEquiv.toLinearEquiv Canon.Skein.StandardBall.orientation)

/-- The value of the orientation of the solid torus at `p`, read in the chart at `p`: the
standard orientation of `ℝ¹ × ℝ²` where the sign number of the circle at `p.1` is positive, its
opposite where it is negative.
See more: none (infrastructure).
Catalogue: infrastructure. -/
def oFun (p : SolidTorus) : Orientation ℝ E (Fin (Module.finrank ℝ E)) := by
  classical
  exact if 0 < circleSign p.1 then stdOrientation else -stdOrientation

/-- Two bases of opposite orientations have a negative determinant, one in the other.
See more: none (infrastructure, linear algebra).
Catalogue: infrastructure. -/
theorem det_neg_of_orientation_eq_neg {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b b' : Module.Basis ι ℝ E) (h : b.orientation = -b'.orientation) : b.det b' < 0 := by
  rcases lt_trichotomy (b.det b') 0 with hlt | heq | hgt
  · exact hlt
  · exact absurd heq (b.isUnit_det b').ne_zero
  · have h' := (b.orientation_eq_iff_det_pos b').2 hgt
    rw [h'] at h
    exact absurd h (Module.Ray.ne_neg_self _)

/-- A linear map of `ℝ¹` is multiplication by its value on `e₁`.
See more: none (infrastructure, linear algebra).
Catalogue: infrastructure. -/
theorem eq_smul_id_E1 (A : E1 →L[ℝ] E1) : A = A e1 0 • ContinuousLinearMap.id ℝ E1 := by
  ext1 v
  conv_lhs => rw [eq_smul_e1 v, map_smul]
  rw [eq_smul_e1 (A e1)]
  simp only [smul_apply, ContinuousLinearMap.id_apply]
  conv_rhs => rw [eq_smul_e1 v]
  rw [smul_smul, smul_smul, mul_comm]
  simp only [e1, Fin.isValue, PiLp.smul_apply, PiLp.single_eq_same, smul_eq_mul, mul_one]

/-- The determinant of `A × id` on `ℝ¹ × ℝ²` is the value of `A` on `e₁`.
See more: none (infrastructure, linear algebra).
Catalogue: infrastructure. -/
theorem det_prodMap_id (A : E1 →L[ℝ] E1) :
    LinearMap.det ((A.prodMap (ContinuousLinearMap.id ℝ (ℝ × ℝ)) : E →L[ℝ] E) : E →ₗ[ℝ] E) =
      A e1 0 := by
  have h : ((A.prodMap (ContinuousLinearMap.id ℝ (ℝ × ℝ)) : E →L[ℝ] E) : E →ₗ[ℝ] E) =
      LinearMap.prodMap (A e1 0 • LinearMap.id) LinearMap.id := by
    conv_lhs => rw [eq_smul_id_E1 A]
    rfl
  rw [h, LinearMap.det_prodMap, LinearMap.det_smul, LinearMap.det_id, LinearMap.det_id]
  simp only [Fin.isValue, finrank_euclideanSpace, Fintype.card_unique, pow_one, mul_one]

/-- The differential at `q` of the chart of the solid torus at `p` is the differential of the
chart of the circle times the identity of `ℝ²`.
See more: none (infrastructure).
Catalogue: infrastructure. -/
theorem mfderiv_extChartAt_apply (p q : SolidTorus) (hq : q.1 ∈ (chartAt E1 p.1).source)
    (v : E) : mfderiv model 𝓘(ℝ, E) (extChartAt model p) q v =
      (circleChartD p.1 q.1).prodMap (ContinuousLinearMap.id ℝ (ℝ × ℝ)) v := by
  have hf : MDifferentiableAt (𝓡 1) 𝓘(ℝ, E1) (extChartAt (𝓡 1) p.1) q.1 :=
    mdifferentiableAt_extChartAt hq
  have hq' : q ∈ (chartAt (ModelProd (EuclideanSpace ℝ (Fin 1)) (ℝ × ℝ)) p).source := by
    rw [prodChartedSpace_chartAt]
    exact ⟨hq, Set.mem_univ _⟩
  have hF : MDifferentiableAt model 𝓘(ℝ, E) (extChartAt model p) q :=
    mdifferentiableAt_extChartAt hq'
  have he1 : ⇑(ContinuousLinearMap.fst ℝ E1 (ℝ × ℝ)) ∘ (extChartAt model p : SolidTorus → E) =
      (extChartAt (𝓡 1) p.1) ∘ Prod.fst := by
    rw [extChartAt_prod]
    rfl
  have he2 : ⇑(ContinuousLinearMap.snd ℝ E1 (ℝ × ℝ)) ∘ (extChartAt model p : SolidTorus → E) =
      Prod.snd := by
    rw [extChartAt_prod, extChartAt_model_space_eq_id]
    rfl
  have h1 := mfderiv_comp q (ContinuousLinearMap.fst ℝ E1 (ℝ × ℝ)).mdifferentiableAt hF
  have h2 := mfderiv_comp q (ContinuousLinearMap.snd ℝ E1 (ℝ × ℝ)).mdifferentiableAt hF
  have h1' := mfderiv_comp q hf (mdifferentiableAt_fst (I := 𝓡 1) (I' := 𝓘(ℝ, ℝ × ℝ)))
  rw [ContinuousLinearMap.mfderiv_eq] at h1 h2
  have hA : (ContinuousLinearMap.fst ℝ E1 (ℝ × ℝ)).comp
      (mfderiv model 𝓘(ℝ, E) (extChartAt model p) q) =
      (circleChartD p.1 q.1).comp (ContinuousLinearMap.fst ℝ E1 (ℝ × ℝ)) := by
    refine h1.symm.trans ?_
    rw [he1]
    refine h1'.trans ?_
    rw [mfderiv_fst]
    rfl
  have hB : (ContinuousLinearMap.snd ℝ E1 (ℝ × ℝ)).comp
      (mfderiv model 𝓘(ℝ, E) (extChartAt model p) q) =
      ContinuousLinearMap.snd ℝ E1 (ℝ × ℝ) := by
    refine h2.symm.trans ?_
    rw [he2, mfderiv_snd]
    rfl
  refine Prod.ext ?_ ?_
  · exact DFunLike.congr_fun hA v
  · exact DFunLike.congr_fun hB v

/-- The condition `ManifoldOrientation.eventually_det_pos` for `oFun`.
See more: none (infrastructure).
Catalogue: infrastructure. -/
theorem oFun_eventually (p : SolidTorus) : ∀ᶠ q in 𝓝 p,
    ∀ b b' : Module.Basis (Fin (Module.finrank ℝ E)) ℝ E,
      b.orientation = oFun p → b'.orientation = oFun q →
        0 < b.det fun i ↦ mfderiv model 𝓘(ℝ, E) (extChartAt model p) q (b' i) := by
  set cp := circleSign p.1 with hcp
  have hcp0 : cp ≠ 0 := circleSign_ne_zero p.1
  have hcont : ContinuousAt
      (fun q : SolidTorus ↦ circleEta p.1 (extChartAt (𝓡 1) p.1 q.1) * cp) p :=
    (((continuous_circleEta p.1).continuousAt).comp
      ((continuousAt_extChartAt p.1).comp continuousAt_fst)).mul continuousAt_const
  have hval : circleEta p.1 (extChartAt (𝓡 1) p.1 p.1) * cp = cp * cp := by
    rw [← circleSign_eq_eta]
  have hev : ∀ᶠ q in 𝓝 p, 0 < circleEta p.1 (extChartAt (𝓡 1) p.1 q.1) * cp := by
    have := hcont.eventually_mem (Ioi_mem_nhds (by rw [hval]; exact mul_self_pos.2 hcp0))
    exact this
  have hsrc : ∀ᶠ q in 𝓝 p, q.1 ∈ (chartAt E1 p.1).source :=
    continuousAt_fst.preimage_mem_nhds
      ((chartAt E1 p.1).open_source.mem_nhds (mem_chart_source E1 p.1))
  filter_upwards [hev, hsrc] with q hq hqs b b' hb hb'
  have key : (b.det fun i ↦ mfderiv model 𝓘(ℝ, E) (extChartAt model p) q (b' i)) =
      b.det ((((circleChartD p.1 q.1).prodMap (ContinuousLinearMap.id ℝ (ℝ × ℝ)) :
        E →L[ℝ] E) : E →ₗ[ℝ] E) ∘ b') := by
    congr 1
    funext i
    exact mfderiv_extChartAt_apply p q hqs (b' i)
  rw [key, Module.Basis.det_comp, det_prodMap_id]
  have hcq := circleSign_chain p.1 q.1 hqs
  set d := circleChartD p.1 q.1 e1 0
  set η := circleEta p.1 (extChartAt (𝓡 1) p.1 q.1)
  set cq := circleSign q.1 with hcq'
  have hcq0 : cq ≠ 0 := circleSign_ne_zero q.1
  unfold oFun at hb hb'
  rcases lt_or_gt_of_ne hcp0 with hp | hp <;> rcases lt_or_gt_of_ne hcq0 with hq' | hq'
  · rw [if_neg (not_lt.2 hp.le)] at hb
    rw [if_neg (not_lt.2 hq'.le)] at hb'
    have hdet := (b.orientation_eq_iff_det_pos b').1 (hb.trans hb'.symm)
    have hη : η < 0 := by nlinarith
    have hd : 0 < d := by nlinarith
    exact mul_pos hd hdet
  · rw [if_neg (not_lt.2 hp.le)] at hb
    rw [if_pos hq'] at hb'
    have hdet := det_neg_of_orientation_eq_neg b b' (by rw [hb, hb'])
    have hη : η < 0 := by nlinarith
    have hd : d < 0 := by nlinarith
    exact mul_pos_of_neg_of_neg hd hdet
  · rw [if_pos hp] at hb
    rw [if_neg (not_lt.2 hq'.le)] at hb'
    have hdet := det_neg_of_orientation_eq_neg b b'
      (by rw [hb, hb']; exact (neg_neg stdOrientation).symm)
    have hη : 0 < η := by nlinarith
    have hd : d < 0 := by nlinarith
    exact mul_pos_of_neg_of_neg hd hdet
  · rw [if_pos hp] at hb
    rw [if_pos hq'] at hb'
    have hdet := (b.orientation_eq_iff_det_pos b').1 (hb.trans hb'.symm)
    have hη : 0 < η := by nlinarith
    have hd : 0 < d := by nlinarith
    exact mul_pos hd hdet

/-- **The orientation of the open solid torus** `T = S¹ × ℝ²` (`SolidTorus = Circle × ℝ × ℝ`):
the product, in the order of the type, of the counter-clockwise orientation of the circle and
the standard orientation of `ℝ²`. At `(z, a, b)` a frame is positive when
`det ((z, 0, 0), v₁, v₂, v₃) > 0` in `ℂ × ℝ × ℝ = ℝ⁴` (basis `1, i` of `ℂ`, then `ℝ²`), the
position vector of the circle first; so `(i z, e_a, e_b)` is positive: the circle is run
counter-clockwise (`t ↦ e^{it}` increasing is positive), then the two real coordinates in their
order. Read in the chart at `(z, a, b)` (Mathlib's stereographic chart of the circle times the
identity of `ℝ²`): the standard orientation of `ℝ¹ × ℝ²` where the sign number
`Im (z̄ · J e₁) = det (z, J e₁)` of the chart of the circle is positive, its opposite where it is
negative (`oFun`); the sign is computed from the chart, not fixed by hand.
Not claimed: agreement with an orientation of `T` fixed by another rule.
See more: none (infrastructure).
Catalogue: infrastructure. -/
def orientation : ManifoldOrientation model SolidTorus where
  toFun := oFun
  eventually_det_pos := oFun_eventually

/-- `Orientation.map` along a composite is the composite of the maps.
See more: none (infrastructure, linear algebra).
Catalogue: infrastructure. -/
theorem orientation_map_trans {M N P : Type*} [AddCommGroup M] [Module ℝ M] [AddCommGroup N]
    [Module ℝ N] [AddCommGroup P] [Module ℝ P] (f : M ≃ₗ[ℝ] N) (g : N ≃ₗ[ℝ] P)
    (x : Orientation ℝ M (Fin 3)) :
    Orientation.map (Fin 3) (f.trans g) x =
      Orientation.map (Fin 3) g (Orientation.map (Fin 3) f x) := by
  induction x using Module.Ray.ind with
  | h v hv =>
    rw [Orientation.map_apply, Orientation.map_apply, Orientation.map_apply]
    rfl

/-- The derivative of `t ↦ e^{it}` in `ℂ`.
See more: none (infrastructure, calculus).
Catalogue: infrastructure. -/
theorem hasDerivAt_expI (t : ℝ) : HasDerivAt (fun t : ℝ ↦ Complex.exp (t * Complex.I))
    (Complex.exp (t * Complex.I) * Complex.I) t := by
  have h1 : HasDerivAt (fun t : ℝ ↦ (t : ℂ) * Complex.I) Complex.I t := by
    simpa using ((hasDerivAt_id t).ofReal_comp).mul_const Complex.I
  exact h1.cexp

/-- The velocity of `Circle.exp` at `t`, read in the chart of the circle at `Circle.exp t`, is
carried by the differential of the inclusion to `i e^{it}`.
See more: none (infrastructure, calculus).
Catalogue: infrastructure. -/
theorem circleJ_mfderiv_exp (t : ℝ) :
    circleJ (Circle.exp t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp t (1 : ℝ)) =
      Complex.exp (t * Complex.I) * Complex.I := by
  have hexp : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp t :=
    (contMDiff_circleExp (m := 1) t).mdifferentiableAt one_ne_zero
  have h := mfderiv_comp t (circle_mdiff_val (Circle.exp t)) hexp
  have hf : (fun z : Circle ↦ (z : ℂ)) ∘ Circle.exp = fun t : ℝ ↦ Complex.exp (t * Complex.I) := by
    funext s
    rfl
  rw [hf, mfderiv_eq_fderiv, (hasDerivAt_expI t).hasFDerivAt.fderiv] at h
  have h1 := DFunLike.congr_fun h (1 : ℝ)
  refine h1.symm.trans ?_
  exact one_smul ℝ (Complex.exp (t * Complex.I) * Complex.I)

/-- The velocity of `Circle.exp` at `t`, read in the chart of the circle at `Circle.exp t`.
See more: none (infrastructure).
Catalogue: infrastructure. -/
def circleVelocity (t : ℝ) : E1 := mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp t (1 : ℝ)

/-- The velocity of `Circle.exp` at `t` in the chart at `Circle.exp t` has first coordinate of
the sign of the sign number: their product is `1`.
See more: none (infrastructure).
Catalogue: infrastructure. -/
theorem velocity_mul_circleSign (t : ℝ) :
    circleVelocity t 0 * circleSign (Circle.exp t) = 1 := by
  set w : E1 := circleVelocity t with hw
  have h := circleJ_mfderiv_exp t
  change circleJ (Circle.exp t) w = _ at h
  rw [eq_smul_e1 w, map_smul] at h
  rw [circleSign, ← Complex.im_ofReal_mul, mul_left_comm, ← Complex.real_smul, h]
  have hx : ((Circle.exp t : Circle) : ℂ) = Complex.exp (t * Complex.I) := rfl
  rw [hx, ← mul_assoc, mul_comm ((starRingEnd ℂ) _), Complex.mul_conj, Complex.normSq_eq_norm_sq,
    Complex.norm_exp_ofReal_mul_I]
  simp only [Fin.isValue, one_pow, Complex.ofReal_one, one_mul, Complex.I_im]

/-- The curve `s ↦ e^{is}`, read in the chart of the circle at `e^{it}`, has at `t` the derivative
`circleVelocity t`.
See more: none (infrastructure, calculus).
Catalogue: infrastructure. -/
theorem hasFDerivAt_extChartAt_exp (t : ℝ) :
    HasFDerivAt (fun s : ℝ ↦ extChartAt (𝓡 1) (Circle.exp t) (Circle.exp s))
      (ContinuousLinearMap.toSpanSingleton ℝ (circleVelocity t)) t := by
  have hexp : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp t :=
    (contMDiff_circleExp (m := 1) t).mdifferentiableAt one_ne_zero
  have hext : MDifferentiableAt (𝓡 1) 𝓘(ℝ, E1) (extChartAt (𝓡 1) (Circle.exp t))
      (Circle.exp t) := mdifferentiableAt_extChartAt (mem_chart_source E1 (Circle.exp t))
  have hc := hext.hasMFDerivAt.comp t hexp.hasMFDerivAt
  have hf := hasMFDerivAt_iff_hasFDerivAt.1 hc
  refine hf.congr_fderiv ?_
  apply ContinuousLinearMap.ext_ring
  have hid := mfderiv_extChartAt_self (I := 𝓡 1) (x := Circle.exp t)
  exact (DFunLike.congr_fun hid _).trans (one_smul ℝ (circleVelocity t)).symm

/-- The coordinate of `ℝ¹` as a map from `ℝ`: `r ↦ r e₁`.
See more: none (infrastructure, linear algebra).
Catalogue: infrastructure. -/
theorem coordEquiv_apply_fst (v : ℝ × ℝ × ℝ) : (coordEquiv v).1 = v.1 • e1 := by
  ext i
  fin_cases i
  simp only [coordEquiv, ContinuousLinearEquiv.prodCongr_apply,
    ContinuousLinearEquiv.symm_trans_apply, ContinuousLinearEquiv.coe_funUnique_symm,
    PiLp.continuousLinearEquiv_symm_apply, ContinuousLinearEquiv.refl_apply, Fin.zero_eta,
    Fin.isValue,
    Function.const_apply, e1, PiLp.smul_apply, PiLp.single_eq_same, smul_eq_mul, mul_one]

/-- The determinant of `diag (c, 1, 1)` on `ℝ³` is `c`.
See more: none (infrastructure, linear algebra).
Catalogue: infrastructure. -/
theorem det_diag (c : ℝ) (hc : c ≠ 0) :
    LinearMap.det ((((LinearEquiv.smulOfNeZero ℝ ℝ c hc).toContinuousLinearEquiv.prodCongr
      (ContinuousLinearEquiv.refl ℝ (ℝ × ℝ))).toLinearEquiv : (ℝ × ℝ × ℝ) ≃ₗ[ℝ] (ℝ × ℝ × ℝ)) :
        (ℝ × ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ × ℝ)) = c := by
  have h : ((((LinearEquiv.smulOfNeZero ℝ ℝ c hc).toContinuousLinearEquiv.prodCongr
      (ContinuousLinearEquiv.refl ℝ (ℝ × ℝ))).toLinearEquiv : (ℝ × ℝ × ℝ) ≃ₗ[ℝ] (ℝ × ℝ × ℝ)) :
        (ℝ × ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ × ℝ)) = LinearMap.prodMap (c • LinearMap.id) LinearMap.id :=
    LinearMap.ext fun _ ↦ rfl
  rw [h, LinearMap.det_prodMap, LinearMap.det_smul, LinearMap.det_id, LinearMap.det_id]
  simp only [Module.finrank_self, pow_one, mul_one]

/-- **The chart `SolidTorus.chart` is an oriented cube chart of `SolidTorus.orientation`**: the
map `(x, y, z) ↦ (e^{ix/4}, y, z)`, injective for `|x| < 2`, has at every point a derivative that
carries the standard orientation of `ℝ³` to the orientation of the solid torus (the velocity of
`t ↦ e^{it}` and the sign number of the circle have the same sign:
`velocity_mul_circleSign`).
See more: none (infrastructure: used for `nonempty_solidTorusOrientation`).
Catalogue: infrastructure. -/
theorem chart_mem_orientedCharts : chart ∈ SkeinCube.orientedCharts orientation := by
  refine ⟨inferInstance, {y : ℝ × ℝ × ℝ | |y.1| < 2},
    fun y ↦ (Circle.exp (y.1 / 4), y.2.1, y.2.2), ?_, ?_, ?_, ?_, ?_, fun _ ↦ rfl⟩
  · exact isOpen_lt (continuous_abs.comp continuous_fst) continuous_const
  · intro q
    have h := q.1.2
    simp only [Set.mem_ofPred_eq]
    rw [abs_lt]
    exact ⟨by linarith [h.1], by linarith [h.2]⟩
  · apply ContMDiff.contMDiffOn
    refine ContMDiff.prodMk ?_ ?_
    · exact contMDiff_circleExp.comp
        ((contDiff_fst.div_const (4 : ℝ)).contMDiff)
    · exact contDiff_snd.contMDiff
  · rintro ⟨a, b⟩ ha ⟨a', b'⟩ ha' h
    simp only [Set.mem_ofPred_eq] at ha ha'
    simp only [Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h1
    have hm0 : m = 0 := by
      rw [abs_lt] at ha ha'
      have hpi := Real.two_le_pi
      rcases lt_trichotomy m 0 with hlt | heq | hgt
      · have : (m : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hlt
        nlinarith
      · exact heq
      · have : (1 : ℝ) ≤ m := by exact_mod_cast hgt
        nlinarith
    subst hm0
    simp only [Int.cast_zero, zero_mul, add_zero] at hm
    have : a = a' := by linarith
    exact Prod.ext this (Prod.ext h2.1 h2.2)
  · intro p _
    set t := p.1 / 4 with ht
    set c := circleSign (Circle.exp t) with hc
    set a := circleVelocity t 0 with ha
    have hac : a * c = 1 := velocity_mul_circleSign t
    have ha0 : a / 4 ≠ 0 := by
      intro h0
      have : a = 0 := by linarith
      rw [this, zero_mul] at hac
      exact zero_ne_one hac
    set diag : (ℝ × ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ × ℝ) :=
      (LinearEquiv.smulOfNeZero ℝ ℝ (a / 4) ha0).toContinuousLinearEquiv.prodCongr
        (ContinuousLinearEquiv.refl ℝ (ℝ × ℝ)) with hdiag
    refine ⟨diag.trans coordEquiv, ?_, ?_⟩
    · have hfun : (fun y : ℝ × ℝ × ℝ ↦ extChartAt model (Circle.exp (p.1 / 4), p.2.1, p.2.2)
          (Circle.exp (y.1 / 4), y.2.1, y.2.2)) =
          fun y ↦ (extChartAt (𝓡 1) (Circle.exp t) (Circle.exp (y.1 / 4)), y.2) := by
        funext y
        rw [extChartAt_prod]
        rfl
      have hq : HasFDerivAt (fun y : ℝ × ℝ × ℝ ↦ y.1 / 4)
          ((1 / 4 : ℝ) • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)) p := by
        have := ((1 / 4 : ℝ) • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt (x := p)
        refine this.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ ?_)
        simp only [FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.coe_fst',
          smul_eq_mul]
        ring
      have hφ := (hasFDerivAt_extChartAt_exp t).comp p hq
      have hD : HasFDerivAt (fun y : ℝ × ℝ × ℝ ↦
          (extChartAt (𝓡 1) (Circle.exp t) (Circle.exp (y.1 / 4)), y.2)) _ p :=
        hφ.prodMk (hasFDerivAt_snd (p := p))
      rw [hfun, hD.fderiv]
      refine ContinuousLinearMap.ext fun v ↦ Prod.ext ?_ rfl
      have h1 : (coordEquiv (diag v)).1 = (a / 4 * v.1) • e1 := by
        rw [coordEquiv_apply_fst]
        rfl
      have h2 : (((ContinuousLinearMap.toSpanSingleton ℝ (circleVelocity t)).comp
          ((1 / 4 : ℝ) • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ))).prod
            (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)) v).1 = (1 / 4 * v.1) • circleVelocity t := rfl
      refine (h1.trans ?_).trans h2.symm
      rw [eq_smul_e1 (circleVelocity t), smul_smul, ← ha]
      congr 1
      ring
    · have hmap : (diag.trans coordEquiv).toLinearEquiv =
          diag.toLinearEquiv.trans coordEquiv.toLinearEquiv := rfl
      have hcard : Fintype.card (Fin 3) = Module.finrank ℝ (ℝ × ℝ × ℝ) := by
        simp only [Fintype.card_fin, Module.finrank_prod, Module.finrank_self, Nat.reduceAdd]
      have hstd : Orientation.reindex ℝ E (finCongr (Fact.out : Module.finrank ℝ E = 3))
          stdOrientation =
          Orientation.map (Fin 3) coordEquiv.toLinearEquiv Canon.Skein.StandardBall.orientation :=
        (Orientation.reindex ℝ E (finCongr finrank_E)).apply_symm_apply _
      rw [hmap, orientation_map_trans]
      change _ = Orientation.reindex ℝ E _ (oFun (Circle.exp t, p.2.1, p.2.2))
      unfold oFun
      rcases lt_or_gt_of_ne (circleSign_ne_zero (Circle.exp t)) with hneg | hpos
      · have han : a / 4 < 0 := by nlinarith
        rw [if_neg (not_lt.2 hneg.le)]
        have hd : Orientation.map (Fin 3) diag.toLinearEquiv Canon.Skein.StandardBall.orientation =
            -Canon.Skein.StandardBall.orientation :=
          (Orientation.map_eq_neg_iff_det_neg _ _ hcard).2 (by rw [det_diag]; exact han)
        rw [hd, Orientation.map_neg, ← hstd]
        exact (Module.Ray.map_neg _ _).symm
      · have hap : 0 < a / 4 := by nlinarith
        rw [if_pos hpos]
        have hd : Orientation.map (Fin 3) diag.toLinearEquiv Canon.Skein.StandardBall.orientation =
            Canon.Skein.StandardBall.orientation :=
          (Orientation.map_eq_iff_det_pos _ _ hcard).2 (by rw [det_diag]; exact hap)
        rw [hd, ← hstd]

end SolidTorus
