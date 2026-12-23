import Canon.Geometry.Manifold.ChernSimons.Wilson
import Canon.Geometry.Manifold.ChernSimons.Wilson.Sanity
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Geometry.Manifold.Algebra.Structures
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.VectorBundle.Tangent
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

open MeasureTheory Set
open scoped Manifold ContDiff Real

noncomputable section
attribute [local instance] LieRing.ofAssociativeRing Matrix.normedAddCommGroup Matrix.normedSpace

namespace QT.Witnesses.Geometry.Manifold.ChernSimons.Wilson

open _root_.ChernSimons _root_.ChernSimons.Sanity

local notation "𝔼" => EuclideanSpace ℝ (Fin 2)

/-- The standard basis vectors `e₀ = (1, 0)`, `e₁ = (0, 1)`. -/
def e (i : Fin 2) : 𝔼 := EuclideanSpace.single i 1

/-- The vector `(a, b) ∈ ℝ²`. -/
def vec (a b : ℝ) : 𝔼 := a • e 0 + b • e 1

theorem vec_apply₀ (a b : ℝ) : vec a b 0 = a := by simp [vec, e]

theorem vec_apply₁ (a b : ℝ) : vec a b 1 = b := by simp [vec, e]

theorem smul_vec (r a b : ℝ) : r • vec a b = vec (r * a) (r * b) := by
  simp [vec, smul_add, smul_smul]

theorem e_zero_ne_e_one : e 0 ≠ e 1 := fun h ↦ by
  have := congrArg (fun v : 𝔼 ↦ v 0) h
  simp [e] at this

theorem single_zero_zero : (EuclideanSpace.single (0 : Fin 2) (1 : ℝ) : 𝔼) 0 = 1 := by simp
theorem single_zero_one : (EuclideanSpace.single (0 : Fin 2) (1 : ℝ) : 𝔼) 1 = 0 := by simp
theorem single_one_zero : (EuclideanSpace.single (1 : Fin 2) (1 : ℝ) : 𝔼) 0 = 0 := by simp
theorem single_one_one : (EuclideanSpace.single (1 : Fin 2) (1 : ℝ) : 𝔼) 1 = 1 := by simp

/-- `|w|² = w₀² + w₁²`, written without norms. -/
def nsq (w : 𝔼) : ℝ := w 0 ^ 2 + w 1 ^ 2

theorem nsq_vec (a b : ℝ) : nsq (vec a b) = a ^ 2 + b ^ 2 := by
  simp [nsq, vec_apply₀, vec_apply₁]

theorem contDiff_nsq : ContDiff ℝ ∞ nsq :=
  ((EuclideanSpace.proj (0 : Fin 2) : 𝔼 →L[ℝ] ℝ).contDiff.pow 2).add
    ((EuclideanSpace.proj (1 : Fin 2) : 𝔼 →L[ℝ] ℝ).contDiff.pow 2)

theorem nsq_pos {w : 𝔼} (hw : w ≠ 0) : 0 < nsq w := by
  rcases (add_nonneg (sq_nonneg (w 0)) (sq_nonneg (w 1))).lt_or_eq with h | h
  · exact h
  · exfalso
    apply hw
    have h' := h.symm
    rw [add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)] at h'
    refine PiLp.ext (Fin.forall_fin_two.2 ⟨?_, ?_⟩)
    · simpa using (pow_eq_zero_iff two_ne_zero).1 h'.1
    · simpa using (pow_eq_zero_iff two_ne_zero).1 h'.2

theorem nsq_ne_zero {w : 𝔼} (hw : w ≠ 0) : nsq w ≠ 0 := (nsq_pos hw).ne'

/-- `dθ_p = ((y - p)₀ dy₁ - (y - p)₁ dy₀) / |y - p|²` at `y` (zero at `y = p`). -/
def angleForm (p y : 𝔼) : 𝔼 →L[ℝ] ℝ :=
  ((y - p) 0 / nsq (y - p)) • (EuclideanSpace.proj (1 : Fin 2) : 𝔼 →L[ℝ] ℝ) -
    ((y - p) 1 / nsq (y - p)) • (EuclideanSpace.proj (0 : Fin 2) : 𝔼 →L[ℝ] ℝ)

theorem angleForm_apply (p y v : 𝔼) :
    angleForm p y v = (y - p) 0 / nsq (y - p) * v 1 - (y - p) 1 / nsq (y - p) * v 0 := rfl

theorem contDiffOn_coeff (p : 𝔼) (i : Fin 2) :
    ContDiffOn ℝ ∞ (fun y : 𝔼 ↦ (y - p) i / nsq (y - p)) {y | y ≠ p} := by
  refine ContDiffOn.div ?_ ?_ fun y hy ↦ nsq_ne_zero (sub_ne_zero.2 hy)
  · exact ((EuclideanSpace.proj i : 𝔼 →L[ℝ] ℝ).contDiff.comp
      (contDiff_id.sub contDiff_const)).contDiffOn
  · exact (contDiff_nsq.comp (contDiff_id.sub contDiff_const)).contDiffOn

/-- On the tangent bundle of the plane, `(y, v) ↦ dθ_p(y)(v)` is smooth off `p`. -/
theorem contMDiffOn_angleForm (p : 𝔼) {s : Set 𝔼} (hs : ∀ y ∈ s, y ≠ p) :
    ContMDiffOn (𝓡 2).tangent 𝓘(ℝ, ℝ) ∞
      (fun q : TangentBundle (𝓡 2) 𝔼 ↦ angleForm p q.1 q.2) {q | q.1 ∈ s} := by
  have hproj : ContMDiffOn (𝓡 2).tangent (𝓡 2) ∞ (fun q : TangentBundle (𝓡 2) 𝔼 ↦ q.1)
      {q | q.1 ∈ s} := (Bundle.contMDiff_proj (TangentSpace (𝓡 2))).contMDiffOn
  have hc : ∀ i : Fin 2, ContMDiffOn (𝓡 2).tangent 𝓘(ℝ, ℝ) ∞
      (fun q : TangentBundle (𝓡 2) 𝔼 ↦ (q.1 - p) i / nsq (q.1 - p)) {q | q.1 ∈ s} := fun i ↦
    (contMDiffOn_iff_contDiffOn.2 (contDiffOn_coeff p i)).comp hproj fun q hq ↦ hs q.1 hq
  have hv : ∀ i : Fin 2, ContMDiff (𝓡 2).tangent 𝓘(ℝ, ℝ) ∞
      (fun q : TangentBundle (𝓡 2) 𝔼 ↦ (EuclideanSpace.proj i : 𝔼 →L[ℝ] ℝ) q.2) := fun i ↦
    (EuclideanSpace.proj i : 𝔼 →L[ℝ] ℝ).contMDiff.comp
      (contMDiff_snd_tangentBundle_modelSpace 𝔼 (𝓡 2))
  refine ContMDiffOn.congr (f := fun q : TangentBundle (𝓡 2) 𝔼 ↦
      (q.1 - p) 0 / nsq (q.1 - p) * (EuclideanSpace.proj (1 : Fin 2) : 𝔼 →L[ℝ] ℝ) q.2 -
        (q.1 - p) 1 / nsq (q.1 - p) * (EuclideanSpace.proj (0 : Fin 2) : 𝔼 →L[ℝ] ℝ) q.2)
    (((hc 0).mul (hv 1).contMDiffOn).sub ((hc 1).mul (hv 0).contMDiffOn))
    fun q _ ↦ angleForm_apply p q.1 q.2

variable {m : ℕ}

/-- The scalar `Σ_i c_i dθ_{z_i}(y)(v)`. -/
def coeff (z : Fin m → 𝔼) (c : Fin m → ℝ) (y v : 𝔼) : ℝ := ∑ i, c i * angleForm (z i) y v

/-- `A(y) = ω(y) ⊗ T`, `ω = Σ_i c_i dθ_{z_i}`, as a map on `ℝ²` (the tangent space at `y`). -/
def vortexForm (T : Matrix (Fin 2) (Fin 2) ℂ) (z : Fin m → 𝔼) (c : Fin m → ℝ) (y : 𝔼) :
    𝔼 →L[ℝ] Matrix (Fin 2) (Fin 2) ℂ :=
  (∑ i, c i • angleForm (z i) y).smulRight T

theorem vortexForm_apply (T : Matrix (Fin 2) (Fin 2) ℂ) (z : Fin m → 𝔼) (c : Fin m → ℝ)
    (y v : 𝔼) : vortexForm T z c y v = coeff z c y v • T := by
  simp [vortexForm, coeff, _root_.sum_apply]

/-- The connection `A = Σ_i c_i dθ_{z_i} ⊗ T` with sources `c_i T` at the points `z_i`. -/
def vortexConn (T : Matrix (Fin 2) (Fin 2) ℂ) (z : Fin m → 𝔼) (c : Fin m → ℝ) (y : 𝔼) :
    TangentSpace (𝓡 2) y →L[ℝ] Matrix (Fin 2) (Fin 2) ℂ :=
  vortexForm T z c y

theorem vortexConn_apply (T : Matrix (Fin 2) (Fin 2) ℂ) (z : Fin m → 𝔼) (c : Fin m → ℝ)
    (y v : 𝔼) : vortexConn T z c y v = coeff z c y v • T :=
  vortexForm_apply T z c y v

/-- `A` is smooth off the marked points. -/
theorem contMDiffOn_vortexConn (T : Matrix (Fin 2) (Fin 2) ℂ) (z : Fin m → 𝔼) (c : Fin m → ℝ)
    (i j : Fin 2) :
    ContMDiffOn (𝓡 2).tangent 𝓘(ℝ, ℂ) ∞
      (fun v : TangentBundle (𝓡 2) 𝔼 ↦ vortexConn T z c v.1 v.2 i j) {v | v.1 ∉ range z} := by
  show ContMDiffOn (𝓡 2).tangent 𝓘(ℝ, ℂ) ∞
    (fun v : TangentBundle (𝓡 2) 𝔼 ↦ vortexForm T z c v.1 v.2 i j) {v | v.1 ∉ range z}
  have h : ∀ v : TangentBundle (𝓡 2) 𝔼, vortexForm T z c v.1 v.2 i j =
      ContinuousLinearMap.toSpanSingleton ℝ (T i j) (∑ l, c l * angleForm (z l) v.1 v.2) :=
    fun v ↦ congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M i j) (vortexForm_apply T z c v.1 v.2)
  refine ContMDiffOn.congr (f := fun v : TangentBundle (𝓡 2) 𝔼 ↦
      ContinuousLinearMap.toSpanSingleton ℝ (T i j) (∑ l, c l * angleForm (z l) v.1 v.2)) ?_
    fun v _ ↦ h v
  refine (ContinuousLinearMap.toSpanSingleton ℝ (T i j)).contMDiff.comp_contMDiffOn ?_
  refine contMDiffOn_finsetSum fun l _ ↦ ?_
  exact (contMDiffOn_const (c := c l)).mul
    (contMDiffOn_angleForm (z l) (s := {y | y ∉ range z}) fun y hy h ↦ hy ⟨l, h.symm⟩)

/-- The unit vector `u θ = (cos θ, sin θ)`. -/
def u (θ : ℝ) : 𝔼 := vec (Real.cos θ) (Real.sin θ)

theorem nsq_u (θ : ℝ) : nsq (u θ) = 1 := by rw [u, nsq_vec, Real.cos_sq_add_sin_sq]

theorem u_ne_zero (θ : ℝ) : u θ ≠ 0 := fun h ↦ by
  have := nsq_u θ
  rw [h] at this
  simp [nsq] at this

theorem continuous_u : Continuous u :=
  (Real.continuous_cos.smul continuous_const).add (Real.continuous_sin.smul continuous_const)

theorem norm_e (i : Fin 2) : ‖e i‖ = 1 := by simp [e]

theorem norm_u_le (θ : ℝ) : ‖u θ‖ ≤ 2 := by
  have h0 : ‖Real.cos θ • e 0‖ ≤ 1 := by
    rw [norm_smul, norm_e, mul_one, Real.norm_eq_abs]
    exact Real.abs_cos_le_one θ
  have h1 : ‖Real.sin θ • e 1‖ ≤ 1 := by
    rw [norm_smul, norm_e, mul_one, Real.norm_eq_abs]
    exact Real.abs_sin_le_one θ
  calc ‖u θ‖ ≤ ‖Real.cos θ • e 0‖ + ‖Real.sin θ • e 1‖ := norm_add_le _ _
    _ ≤ 2 := by linarith

theorem smul_u_apply₀ (r θ : ℝ) : (r • u θ) 0 = r * Real.cos θ := by rw [u, smul_vec, vec_apply₀]

theorem smul_u_apply₁ (r θ : ℝ) : (r • u θ) 1 = r * Real.sin θ := by rw [u, smul_vec, vec_apply₁]

theorem nsq_smul_u (r θ : ℝ) : nsq (r • u θ) = r ^ 2 := by
  rw [u, smul_vec, nsq_vec, mul_pow, mul_pow, ← mul_add, Real.cos_sq_add_sin_sq, mul_one]

/-- `ℝ × ℝ ≃ᵐ ℝ²`, `(a, b) ↦ (a, b)`, volume preserving. -/
def toE : ℝ × ℝ ≃ᵐ 𝔼 :=
  MeasurableEquiv.finTwoArrow.symm.trans (MeasurableEquiv.toLp 2 (Fin 2 → ℝ))

theorem toE_apply (q : ℝ × ℝ) : toE q = vec q.1 q.2 := by
  refine PiLp.ext (Fin.forall_fin_two.2 ⟨?_, ?_⟩)
  · rw [vec_apply₀]
    rfl
  · rw [vec_apply₁]
    rfl

theorem toE_measurePreserving : MeasurePreserving toE volume volume :=
  ((EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)).symm _).comp
    ((volume_preserving_finTwoArrow ℝ).symm _)

theorem integral_toE (g : 𝔼 → ℝ) : ∫ y, g y = ∫ q : ℝ × ℝ, g (toE q) :=
  (toE_measurePreserving.integral_comp' g).symm

theorem integrable_toE_iff (g : 𝔼 → ℝ) :
    Integrable (fun q : ℝ × ℝ ↦ g (toE q)) ↔ Integrable g :=
  toE_measurePreserving.integrable_comp_emb toE.measurableEmbedding

/-- The radial derivative `∂_r f(r u_θ) = Df(r u_θ)(u_θ)` in polar coordinates. -/
def rad (f : 𝔼 → ℝ) (p : ℝ × ℝ) : ℝ := fderiv ℝ f (p.1 • u p.2) (u p.2)

theorem hasDerivAt_rad {f : 𝔼 → ℝ} (hf : ContDiff ℝ 1 f) (θ r : ℝ) :
    HasDerivAt (fun r : ℝ ↦ f (r • u θ)) (rad f (r, θ)) r := by
  have h1 : HasDerivAt (fun r : ℝ ↦ r • u θ) ((1 : ℝ) • u θ) r :=
    (hasDerivAt_id' r).smul_const (u θ)
  rw [one_smul] at h1
  exact ((hf.differentiable one_ne_zero) (r • u θ)).hasFDerivAt.comp_hasDerivAt r h1

/-- The polar integrand `r · (y · ∇f(y)) / |y|²` at `y = r u_θ` is the radial derivative. -/
theorem polar_integrand (f : 𝔼 → ℝ) (p : ℝ × ℝ) (hr : 0 < p.1) :
    p.1 • ((toE (polarCoord.symm p) 0 * fderiv ℝ f (toE (polarCoord.symm p)) (e 0) +
      toE (polarCoord.symm p) 1 * fderiv ℝ f (toE (polarCoord.symm p)) (e 1)) /
        nsq (toE (polarCoord.symm p))) = rad f p := by
  have hr' : p.1 ≠ 0 := hr.ne'
  have hy : toE (polarCoord.symm p) = p.1 • u p.2 := by
    rw [polarCoord_symm_apply, toE_apply, u, smul_vec]
  have hu : ∀ D : 𝔼 →L[ℝ] ℝ, D (u p.2) = Real.cos p.2 * D (e 0) + Real.sin p.2 * D (e 1) := by
    intro D
    rw [u, vec, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  rw [hy, rad, hu, smul_u_apply₀, smul_u_apply₁, nsq_smul_u, smul_eq_mul]
  field_simp

/-- Outside a large disc a compactly supported `f` and its derivative vanish. -/
theorem exists_nsq_bound {f : 𝔼 → ℝ} (hc : HasCompactSupport f) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ y, R < nsq y → f y = 0 ∧ fderiv ℝ f y = 0 := by
  obtain ⟨C, hC⟩ :=
    hc.isCompact.exists_bound_of_continuousOn contDiff_nsq.continuous.continuousOn
  refine ⟨max C 0, le_max_right _ _, fun y hy ↦ ?_⟩
  have hy' : y ∉ tsupport f := fun h ↦ by
    have := hC y h
    rw [Real.norm_eq_abs] at this
    linarith [le_abs_self (nsq y), le_max_left C 0]
  exact ⟨image_eq_zero_of_notMem_tsupport hy',
    image_eq_zero_of_notMem_tsupport fun h ↦ hy' (tsupport_fderiv_subset (𝕜 := ℝ) h)⟩

theorem continuous_rad {f : 𝔼 → ℝ} (hf : ContDiff ℝ 1 f) : Continuous (rad f) := by
  unfold rad
  exact ((hf.continuous_fderiv one_ne_zero).comp
    (continuous_fst.smul (continuous_u.comp continuous_snd))).clm_apply
    (continuous_u.comp continuous_snd)

/-- The radial derivative is integrable on the polar domain `(0, ∞) × (-π, π)`. -/
theorem integrableOn_rad {f : 𝔼 → ℝ} (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f) :
    IntegrableOn (rad f) (Ioi (0 : ℝ) ×ˢ Ioo (-π) π) := by
  obtain ⟨R, hR0, hR⟩ := exists_nsq_bound hc
  obtain ⟨M, hM⟩ :=
    (hc.fderiv (𝕜 := ℝ)).exists_bound_of_continuous (hf.continuous_fderiv one_ne_zero)
  have hzero : ∀ p : ℝ × ℝ, R + 1 < p.1 → rad f p = 0 := by
    intro p hp
    have : R < nsq (p.1 • u p.2) := by
      rw [nsq_smul_u]
      nlinarith
    rw [rad, (hR _ this).2]
    simp
  have hs : IntegrableOn (rad f) (Icc 0 (R + 1) ×ˢ Ioo (-π) π) := by
    refine Measure.integrableOn_of_bounded ?_ (continuous_rad hf).aestronglyMeasurable
      (M := M * 2) (ae_of_all _ fun p ↦ ?_)
    · rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Ioo]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
    · calc ‖rad f p‖ ≤ ‖fderiv ℝ f (p.1 • u p.2)‖ * ‖u p.2‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ ≤ M * 2 := mul_le_mul (hM _) (norm_u_le p.2) (norm_nonneg _)
            ((norm_nonneg (fderiv ℝ f (p.1 • u p.2))).trans (hM (p.1 • u p.2)))
  have ht : IntegrableOn (rad f) (Ioi (R + 1) ×ˢ Ioo (-π) π) := by
    refine integrableOn_zero.congr_fun (fun p hp ↦ ?_) (measurableSet_Ioi.prod measurableSet_Ioo)
    exact (hzero p hp.1).symm
  refine (hs.union ht).mono_set fun p hp ↦ ?_
  rcases le_or_gt p.1 (R + 1) with h | h
  · exact Or.inl ⟨⟨hp.1.le, h⟩, hp.2⟩
  · exact Or.inr ⟨h, hp.2⟩

/-- `∫_{(0,∞) × (-π,π)} ∂_r f(r u_θ) dr dθ = -2π f(0)`. -/
theorem integral_rad {f : 𝔼 → ℝ} (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f) :
    ∫ p in Ioi (0 : ℝ) ×ˢ Ioo (-π) π, rad f p = -(2 * π) * f 0 := by
  have hint := integrableOn_rad hf hc
  have hinner : ∀ θ : ℝ, ∫ r in Ioi (0 : ℝ), rad f (r, θ) = -f 0 := by
    intro θ
    have hemb : Topology.IsClosedEmbedding (fun r : ℝ ↦ r • u θ) :=
      LinearMap.isClosedEmbedding_of_injective (f := LinearMap.toSpanSingleton ℝ 𝔼 (u θ))
        (LinearMap.ker_toSpanSingleton (R := ℝ) (M := 𝔼) (u_ne_zero θ))
    have hg : ContDiff ℝ 1 fun r : ℝ ↦ f (r • u θ) := hf.comp (contDiff_id.smul contDiff_const)
    have hgc : HasCompactSupport fun r : ℝ ↦ f (r • u θ) := hc.comp_isClosedEmbedding hemb
    have hd : (fun r : ℝ ↦ rad f (r, θ)) = deriv fun r : ℝ ↦ f (r • u θ) :=
      funext fun r ↦ ((hasDerivAt_rad hf θ r).deriv).symm
    rw [hd, hgc.integral_Ioi_deriv_eq hg 0]
    simp
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict,
    integral_prod_symm _ (by rw [Measure.prod_restrict]; exact hint)]
  simp_rw [hinner]
  rw [setIntegral_const, Real.volume_real_Ioo_of_le (by linarith [Real.pi_pos]), smul_eq_mul]
  ring

/-- `∫_{ℝ²} (y · ∇f(y)) / |y|² dy = -2π f(0)` for a compactly supported `C¹` function `f`. -/
theorem integral_radial_zero {f : 𝔼 → ℝ} (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f) :
    ∫ y : 𝔼, (y 0 * fderiv ℝ f y (e 0) + y 1 * fderiv ℝ f y (e 1)) / nsq y =
      -(2 * π) * f 0 := by
  rw [integral_toE, ← integral_comp_polarCoord_symm, polarCoord_target, ← integral_rad hf hc]
  exact setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo)
    fun p hp ↦ polar_integrand f p hp.1

theorem integrable_radial_zero {f : 𝔼 → ℝ} (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f) :
    Integrable fun y : 𝔼 ↦ (y 0 * fderiv ℝ f y (e 0) + y 1 * fderiv ℝ f y (e 1)) / nsq y := by
  rw [← integrable_toE_iff, ← integrableOn_univ,
    ← integrableOn_congr_set_ae polarCoord_source_ae_eq_univ,
    ← polarCoord.symm_image_target_eq_source,
    integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume
      polarCoord.open_target.measurableSet
      (fun p _ ↦ (hasFDerivAt_polarCoord_symm p).hasFDerivWithinAt) polarCoord.symm.injOn,
    polarCoord_target]
  refine (integrableOn_rad hf hc).congr_fun (fun p hp ↦ ?_)
    (measurableSet_Ioi.prod measurableSet_Ioo)
  rw [det_fderivPolarCoordSymm, abs_of_pos hp.1]
  exact (polar_integrand f p hp.1).symm

/-- `∫_{ℝ²} ((y - p) · ∇f(y)) / |y - p|² dy = -2π f(p)`: the angle form around `p` has
distributional exterior derivative `2π δ_p`. -/
theorem integral_radial {f : 𝔼 → ℝ} (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f) (p : 𝔼) :
    ∫ y : 𝔼, ((y - p) 0 * fderiv ℝ f y (e 0) + (y - p) 1 * fderiv ℝ f y (e 1)) / nsq (y - p) =
      -(2 * π) * f p := by
  have hg : ContDiff ℝ 1 fun w : 𝔼 ↦ f (w + p) := hf.comp (contDiff_id.add contDiff_const)
  have hgc : HasCompactSupport fun w : 𝔼 ↦ f (w + p) :=
    hc.comp_isClosedEmbedding (Homeomorph.addRight p).isClosedEmbedding
  have key := integral_radial_zero hg hgc
  simp only [fderiv_comp_add_right, zero_add] at key
  rw [← key]
  conv_rhs => rw [← integral_sub_right_eq_self _ p]
  congr 1
  funext y
  simp only [sub_add_cancel]

theorem integrable_radial {f : 𝔼 → ℝ} (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f) (p : 𝔼) :
    Integrable fun y : 𝔼 ↦
      ((y - p) 0 * fderiv ℝ f y (e 0) + (y - p) 1 * fderiv ℝ f y (e 1)) / nsq (y - p) := by
  have hg : ContDiff ℝ 1 fun w : 𝔼 ↦ f (w + p) := hf.comp (contDiff_id.add contDiff_const)
  have hgc : HasCompactSupport fun w : 𝔼 ↦ f (w + p) :=
    hc.comp_isClosedEmbedding (Homeomorph.addRight p).isClosedEmbedding
  have key := (integrable_radial_zero hg hgc).comp_sub_right p
  simpa only [fderiv_comp_add_right, sub_add_cancel] using key

/-- `∂₀f ω(e₁) - ∂₁f ω(e₀) = Σ_i c_i ((y - z_i) · ∇f) / |y - z_i|²` for `ω = Σ_i c_i dθ_{z_i}`. -/
theorem density_eq (z : Fin m → 𝔼) (c : Fin m → ℝ) (f : 𝔼 → ℝ) (y : 𝔼) :
    fderiv ℝ f y (EuclideanSpace.single 0 1) * coeff z c y (EuclideanSpace.single 1 1) -
      fderiv ℝ f y (EuclideanSpace.single 1 1) * coeff z c y (EuclideanSpace.single 0 1) =
    ∑ i, c i * (((y - z i) 0 * fderiv ℝ f y (e 0) + (y - z i) 1 * fderiv ℝ f y (e 1)) /
      nsq (y - z i)) := by
  simp only [coeff, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [angleForm_apply, angleForm_apply, single_one_one, single_one_zero, single_zero_zero,
    single_zero_one, e, e]
  ring

/-- Two multiples of one matrix commute: `A ∧ A = 0` for `A = ω ⊗ T`. -/
theorem smul_comm_sub (a b : ℝ) (T : Matrix (Fin 2) (Fin 2) ℂ) :
    (a • T) * (b • T) - (b • T) * (a • T) = 0 := by
  rw [smul_mul_smul_comm, smul_mul_smul_comm, mul_comm a b, sub_self]

/-- `A = Σ_i c_i dθ_{z_i} ⊗ T` with `k c_i = -μ_i` solves `F + (2π/k) Σ_i (μ_i T) δ(z - z_i) = 0`
as currents (AGS (2.21)): `A ∧ A = 0`, and `-∫ df ∧ A = 2π Σ_i c_i f(z_i) T`. -/
theorem isModifiedFlat_vortexConn (T : Matrix (Fin 2) (Fin 2) ℂ) (k : ℕ+) (z : Fin m ↪ 𝔼)
    (c μ : Fin m → ℝ) (hck : ∀ i, ((k : ℕ) : ℝ) * c i = -μ i) :
    IsModifiedFlat planeOrientation k (vortexConn T z c) z (fun i ↦ μ i • T) := by
  have : CompleteSpace (Matrix (Fin 2) (Fin 2) ℂ) :=
    (inferInstance : CompleteSpace (Fin 2 → Fin 2 → ℂ))
  have hk : ((k : ℕ) : ℝ) ≠ 0 := by exact_mod_cast k.ne_zero
  intro x f hf hc _
  have hf' : ContDiff ℝ 1 f := (contMDiff_iff_contDiff.1 hf).of_le (mod_cast le_top)
  have hA : ∀ (y v : 𝔼), vortexConn T z c y v = coeff z c y v • T := vortexConn_apply T z c
  have hint : Integrable fun y : 𝔼 ↦
      fderiv ℝ f y (EuclideanSpace.single 0 1) * coeff z c y (EuclideanSpace.single 1 1) -
        fderiv ℝ f y (EuclideanSpace.single 1 1) * coeff z c y (EuclideanSpace.single 0 1) := by
    simp only [density_eq]
    exact integrable_finsetSum _ fun i _ ↦ (integrable_radial hf' hc (z i)).const_mul (c i)
  have hI : ∫ y : 𝔼, (fderiv ℝ f y (EuclideanSpace.single 0 1) *
        coeff z c y (EuclideanSpace.single 1 1) -
      fderiv ℝ f y (EuclideanSpace.single 1 1) * coeff z c y (EuclideanSpace.single 0 1)) =
      ∑ i, c i * (-(2 * π) * f (z i)) := by
    simp only [density_eq]
    rw [integral_finsetSum _ fun i _ ↦ (integrable_radial hf' hc (z i)).const_mul (c i)]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [integral_const_mul, integral_radial hf' hc]
  simp only [extChartAt_model_space_eq_id, PartialEquiv.refl_symm, PartialEquiv.refl_coe,
    Function.comp_id, id_eq, PartialEquiv.refl_target, tangentCoordChange_euclidean_eq_id,
    ContinuousLinearMap.coe_id, ContinuousLinearMap.id_apply, LinearMap.det_id, sign_one,
    SignType.coe_one, planeOrientation_sign, Units.val_one, Int.cast_one, mul_one, one_smul,
    integrableOn_univ, setIntegral_univ, hA, smul_comm_sub, smul_zero, zero_sub, smul_smul,
    ← sub_smul]
  refine ⟨fun i j ↦ ?_, ?_⟩
  · simp only [Matrix.neg_apply, Matrix.smul_apply]
    exact (hint.smul_const (T i j)).neg
  · rw [integral_neg, integral_smul_const, hI, Finset.smul_sum, ← neg_smul,
      ← Finset.sum_neg_distrib, Finset.sum_smul, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [smul_smul, ← add_smul]
    have hμ : μ i = -(((k : ℕ) : ℝ) * c i) := by rw [hck i, neg_neg]
    have h2 : 2 * π / ((k : ℕ) : ℝ) * (f (z i) * -(((k : ℕ) : ℝ) * c i)) =
        -(2 * π * f (z i) * c i) := by
      rw [mul_neg, mul_neg, neg_inj, div_mul_eq_mul_div, div_eq_iff hk]
      ring
    rw [hμ]
    convert zero_smul ℝ T using 2
    rw [h2]
    ring

/-- The point of `ℑ(I₁, …, I_m)` with marked points `z_i` and orbit points `μ_i • T` in `GL₂(ℂ)`
at level `k`: the connection `A = -(1/k) Σ_i μ_i dθ_{z_i} ⊗ T`. -/
def vortex (T : Matrix (Fin 2) (Fin 2) ℂ) (k : ℕ+) (z : Fin m ↪ 𝔼) (μ : Fin m → ℝ) :
    MarkedConnection planeOrientation (⊤ : Subgroup (GL (Fin 2) ℂ))
      (⊤ : Submodule ℝ (Matrix (Fin 2) (Fin 2) ℂ)) k z (fun i ↦ μ i • T) where
  conn := vortexConn T z fun i ↦ -μ i / ((k : ℕ) : ℝ)
  mem _ _ := Submodule.mem_top
  contMDiffOn := contMDiffOn_vortexConn T z _
  orbitPt i := μ i • T
  mem_orbit _ := ⟨1, by simp⟩
  flat := isModifiedFlat_vortexConn T k z _ μ fun i ↦
    mul_div_cancel₀ (-μ i) (by exact_mod_cast k.ne_zero)

/-- The marked points `e₀`, `e₁` (those of the Sanity file's vertical Wilson lines). -/
def twoPoints : Fin 2 ↪ 𝔼 where
  toFun := ![e 0, e 1]
  inj' := by
    refine Fin.forall_fin_two.2 ⟨Fin.forall_fin_two.2 ⟨fun _ ↦ rfl, fun h ↦ ?_⟩,
      Fin.forall_fin_two.2 ⟨fun h ↦ ?_, fun _ ↦ rfl⟩⟩
    · exact absurd h e_zero_ne_e_one
    · exact absurd h.symm e_zero_ne_e_one

/-- The orbit points `σ₃`, `-σ₃` of the two Wilson lines. -/
def twoWeights : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ := fun i ↦ ![(1 : ℝ), -1] i • sigma3

/-- A point of `ℑ(I₁, I₂)` (AGS §2.2, after (2.22), pdf p. 7). The surface is the plane `ℝ²`
with the two marked points `e₀`, `e₁` of the vertical Wilson lines `wilsonLine₀`, `wilsonLine₁`.
The orbit points are `σ₃` and `-σ₃` in `GL₂(ℂ)` and the level is `2`. The connection
`A = -(1/2)(σ₃ dθ_{e₀} - σ₃ dθ_{e₁})` is smooth off the marked points and solves
`F + π (σ₃ δ(z - e₀) - σ₃ δ(z - e₁)) = 0` as currents. -/
def twoVortex : MarkedConnection planeOrientation (⊤ : Subgroup (GL (Fin 2) ℂ))
    (⊤ : Submodule ℝ (Matrix (Fin 2) (Fin 2) ℂ)) 2 twoPoints twoWeights :=
  vortex sigma3 2 twoPoints ![1, -1]

theorem twoVortex_orbitPt_zero : twoVortex.orbitPt 0 = sigma3 := by
  show (![(1 : ℝ), -1] 0) • sigma3 = sigma3
  simp

theorem twoVortex_orbitPt_one : twoVortex.orbitPt 1 = -sigma3 := by
  show (![(1 : ℝ), -1] 1) • sigma3 = -sigma3
  simp

/-- The two marked points carry different orbit points (`σ₃ ≠ -σ₃`). -/
theorem twoVortex_orbitPt_ne : twoVortex.orbitPt 0 ≠ twoVortex.orbitPt 1 := by
  rw [twoVortex_orbitPt_zero, twoVortex_orbitPt_one]
  exact sigma3_ne_neg

/-- The marked points are those of the Sanity file's vertical Wilson lines. -/
theorem twoPoints_eq_markedPoint (i : Fin 2) : twoPoints i = (wilsonLines i).markedPoint := by
  revert i
  exact Fin.forall_fin_two.2 ⟨rfl, rfl⟩

/-- The orbit points are the weights of the Sanity file's vertical Wilson lines. -/
theorem twoVortex_orbitPt_eq_weight (i : Fin 2) :
    twoVortex.orbitPt i = (wilsonLines i).weight := by
  revert i
  refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
  · rw [twoVortex_orbitPt_zero]
    rfl
  · rw [twoVortex_orbitPt_one]
    rfl

/-- The connection is not zero: at `(2, 0)` on `e₁` it is `-(3/10) σ₃`
(`dθ_{e₀} = 1`, `dθ_{e₁} = 2/5` there). -/
theorem twoVortex_conn_apply : twoVortex.conn (vec 2 0) (e 1) = (-(3 / 10) : ℝ) • sigma3 := by
  show vortexConn sigma3 twoPoints (fun i ↦ -(![(1 : ℝ), -1] i) / (((2 : ℕ+) : ℕ) : ℝ))
    (vec 2 0) (e 1) = _
  rw [vortexConn_apply, coeff, Fin.sum_univ_two]
  have h0 : angleForm (twoPoints 0) (vec 2 0) (e 1) = 1 := by
    rw [angleForm_apply]
    simp [twoPoints, nsq, vec, e]
    norm_num
  have h1 : angleForm (twoPoints 1) (vec 2 0) (e 1) = 2 / 5 := by
    rw [angleForm_apply]
    simp [twoPoints, nsq, vec, e]
    norm_num
  rw [h0, h1]
  norm_num

end QT.Witnesses.Geometry.Manifold.ChernSimons.Wilson
