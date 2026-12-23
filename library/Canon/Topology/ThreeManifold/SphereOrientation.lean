import Canon.Topology.Knot.ColoredJones.KauffmanBracket
import Canon.Topology.ThreeManifold.KnotComplement
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Geometry.Manifold.ContMDiff.Defs
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.Defs
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.Geometry.Manifold.SmoothEmbedding
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Orientation
import Mathlib.Tactic
import Mathlib.Topology.Connected.PathConnected


noncomputable section

open Topology
open scoped Manifold ContDiff
open Metric Module

namespace ThreeSphere

abbrev E3 := EuclideanSpace ℝ (Fin 3)

abbrev E4 := EuclideanSpace ℝ (Fin 4)

abbrev S3 := Metric.sphere (0 : E4) 1


def D4 : E4 [⋀^Fin 4]→ₗ[ℝ] ℝ := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.det

theorem D4_apply (v : Fin 4 → E4) : D4 v = Matrix.det (Matrix.of fun i j ↦ v j i) := by
  unfold D4
  rw [Basis.det_apply]
  congr 1

theorem continuous_D4_comp {X : Type*} [TopologicalSpace X] (f : X → Fin 4 → E4)
    (hf : ∀ j, Continuous (fun w ↦ f w j)) : Continuous (fun w ↦ D4 (f w)) := by
  simp only [D4_apply]
  apply Continuous.matrix_det
  apply continuous_matrix
  intro i j
  exact (EuclideanSpace.proj i).continuous.comp (hf j)

def altCurry {n : ℕ} (f : E4 [⋀^Fin (n+1)]→ₗ[ℝ] ℝ) (m : E4) : E4 [⋀^Fin n]→ₗ[ℝ] ℝ :=
  { f.toMultilinearMap.curryLeft m with
    map_eq_zero_of_eq' := fun v i j hv hij =>
      f.map_eq_zero_of_eq _ (by simpa using hv) ((Fin.succ_injective _).ne hij) }

def form (x : E4) (L : E3 →L[ℝ] E4) : E3 [⋀^Fin 3]→ₗ[ℝ] ℝ :=
  (altCurry D4 x).compLinearMap (L : E3 →ₗ[ℝ] E4)

theorem form_apply (x : E4) (L : E3 →L[ℝ] E4) (v : Fin 3 → E3) :
    form x L v = D4 (Fin.cons x (fun i ↦ L (v i))) := rfl

theorem orientation_eq_ray_iff (b : Basis (Fin 3) ℝ E3) (f : E3 [⋀^Fin 3]→ₗ[ℝ] ℝ) (hf : f ≠ 0) :
    b.orientation = rayOfNeZero ℝ f hf ↔ 0 < f b := by
  unfold Basis.orientation
  rw [ray_eq_iff]
  have hfb : f b ≠ 0 := (f.map_basis_ne_zero_iff b).2 hf
  have h := sameRay_smul_right_iff_of_ne (R := ℝ) b.det_ne_zero hfb
  rw [← f.eq_smul_basis_det b] at h
  exact h

theorem form_eq_mul (f : E3 [⋀^Fin 3]→ₗ[ℝ] ℝ) (b : Basis (Fin 3) ℝ E3) (v : Fin 3 → E3) :
    f v = f b * b.det v := by
  conv_lhs => rw [f.eq_smul_basis_det b]
  rfl


def J (x : S3) : E3 →L[ℝ] E4 := mfderiv (𝓡 3) 𝓘(ℝ, E4) (Subtype.val : S3 → E4) x

theorem J_injective (x : S3) : Function.Injective (J x) := by
  have := injective_mvfderiv_subtypeVal_sphere (n := 3) x
  exact this

theorem J_range (x : S3) (v : E3) : inner ℝ (x : E4) (J x v) = 0 := by
  have h := range_mvfderiv_subtypeVal (n := 3) x
  have hv : J x v ∈ (ℝ ∙ (x : E4))ᗮ := by
    rw [← h]
    exact ⟨v, rfl⟩
  exact Submodule.mem_orthogonal_singleton_iff_inner_right.mp hv

theorem form_basis_ne_zero (x : S3) (b : Basis (Fin 3) ℝ E3) : form (x : E4) (J x) b ≠ 0 := by
  rw [form_apply]
  have hx : (x : E4) ≠ 0 := ne_zero_of_mem_unit_sphere x
  have hli : LinearIndependent ℝ (Fin.cons (x : E4) (fun i ↦ J x (b i)) : Fin 4 → E4) := by
    rw [linearIndependent_finCons]
    refine ⟨?_, ?_⟩
    · exact b.linearIndependent.map' (J x : E3 →ₗ[ℝ] E4) (LinearMap.ker_eq_bot.2 (J_injective x))
    · intro hmem
      have hsub : Submodule.span ℝ (Set.range fun i ↦ J x (b i)) ≤ (ℝ ∙ (x : E4))ᗮ := by
        rw [Submodule.span_le]
        rintro _ ⟨i, rfl⟩
        exact Submodule.mem_orthogonal_singleton_iff_inner_right.mpr (J_range x (b i))
      have h0 := Submodule.mem_orthogonal_singleton_iff_inner_right.mp (hsub hmem)
      exact hx (inner_self_eq_zero.mp h0)
  have hcard : Fintype.card (Fin 4) = finrank ℝ E4 := by simp
  have hb := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.isUnit_det
    (basisOfLinearIndependentOfCardEqFinrank hli hcard)
  rw [coe_basisOfLinearIndependentOfCardEqFinrank] at hb
  exact hb.ne_zero

theorem form_ne_zero (x : S3) : form (x : E4) (J x) ≠ 0 := by
  intro h
  have := form_basis_ne_zero x (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  rw [h] at this
  exact this rfl

theorem finrank_E3 : finrank ℝ E3 = 3 := Fact.out

def oFun (x : S3) : Orientation ℝ E3 (Fin (finrank ℝ E3)) :=
  Orientation.reindex ℝ E3 (finCongr finrank_E3).symm
    (rayOfNeZero ℝ (form (x : E4) (J x)) (form_ne_zero x))

theorem reindex_oFun (x : S3) :
    Orientation.reindex ℝ E3 (finCongr finrank_E3) (oFun x) =
      rayOfNeZero ℝ (form (x : E4) (J x)) (form_ne_zero x) :=
  (Orientation.reindex ℝ E3 (finCongr finrank_E3)).apply_symm_apply _

theorem pos_of_orientation_eq (x : S3) (b : Basis (Fin (finrank ℝ E3)) ℝ E3)
    (h : b.orientation = oFun x) :
    0 < form (x : E4) (J x) (b.reindex (finCongr finrank_E3)) := by
  have h1 : (b.reindex (finCongr finrank_E3)).orientation =
      rayOfNeZero ℝ (form (x : E4) (J x)) (form_ne_zero x) := by
    rw [Basis.orientation_reindex, h, reindex_oFun]
  exact (orientation_eq_ray_iff _ _ _).1 h1

theorem orientation_eq_of_pos (x : S3) (b : Basis (Fin 3) ℝ E3)
    (h : 0 < form (x : E4) (J x) b) :
    b.orientation = Orientation.reindex ℝ E3 (finCongr finrank_E3) (oFun x) := by
  rw [reindex_oFun]
  exact (orientation_eq_ray_iff _ _ _).2 h


def G (x : S3) (w : E3) : E4 := ((extChartAt (𝓡 3) x).symm w : S3)

theorem G_contDiff (x : S3) : ContDiff ℝ ∞ (G x) := by
  let U : (ℝ ∙ ((-x : S3) : E4))ᗮ ≃ₗᵢ[ℝ] E3 :=
      (OrthonormalBasis.fromOrthogonalSpanSingleton 3 (ne_zero_of_mem_unit_sphere (-x))).repr
  exact ((contDiff_stereoInvFunAux.comp (ℝ ∙ ((-x : S3) : E4))ᗮ.subtypeL.contDiff).comp
    U.symm.contDiff)

theorem mdiff_val (x : S3) : MDifferentiableAt (𝓡 3) 𝓘(ℝ, E4) (Subtype.val : S3 → E4) x :=
  (contMDiff_coe_sphere (m := 1) x).mdifferentiableAt one_ne_zero

theorem J_eq (x : S3) : J x = fderiv ℝ (G x) (extChartAt (𝓡 3) x x) := by
  unfold J
  rw [(mdiff_val x).mfderiv]
  rw [show Set.range (𝓡 3) = Set.univ from ModelWithCorners.range_eq_univ _, fderivWithin_univ]
  rfl

def chartD (x y : S3) : E3 →L[ℝ] E3 := mfderiv (𝓡 3) 𝓘(ℝ, E3) (extChartAt (𝓡 3) x) y

theorem J_chain (x y : S3) (hy : y ∈ (chartAt E3 x).source) :
    J y = (fderiv ℝ (G x) (extChartAt (𝓡 3) x y)).comp (chartD x y) := by
  have h1 : MDifferentiableAt (𝓡 3) 𝓘(ℝ, E3) (extChartAt (𝓡 3) x) y :=
    mdifferentiableAt_extChartAt hy
  have h2 : MDifferentiableAt 𝓘(ℝ, E3) 𝓘(ℝ, E4) (G x) (extChartAt (𝓡 3) x y) :=
    ((G_contDiff x).differentiable (by norm_num)).differentiableAt.mdifferentiableAt
  have h3 := mfderiv_comp y h2 h1
  rw [mfderiv_eq_fderiv] at h3
  refine Eq.trans ?_ h3
  unfold J
  apply Filter.EventuallyEq.mfderiv_eq
  have hs : (extChartAt (𝓡 3) x).source ∈ nhds y := by
    apply extChartAt_source_mem_nhds'
    rwa [extChartAt_source]
  filter_upwards [hs] with z hz
  simp only [Function.comp, G]
  rw [(extChartAt (𝓡 3) x).left_inv hz]

def eta (x : S3) (w : E3) : E3 [⋀^Fin 3]→ₗ[ℝ] ℝ := form (G x w) (fderiv ℝ (G x) w)

theorem G_chart (x y : S3) (hy : y ∈ (chartAt E3 x).source) :
    G x (extChartAt (𝓡 3) x y) = (y : E4) := by
  unfold G
  rw [(extChartAt (𝓡 3) x).left_inv (by rwa [extChartAt_source])]

theorem form_J_eq (x : S3) : form (x : E4) (J x) = eta x (extChartAt (𝓡 3) x x) := by
  unfold eta
  rw [← J_eq, G_chart x x (mem_chart_source E3 x)]

theorem form_J_chain (x y : S3) (hy : y ∈ (chartAt E3 x).source) (v : Fin 3 → E3) :
    form (y : E4) (J y) v = eta x (extChartAt (𝓡 3) x y) (fun i ↦ chartD x y (v i)) := by
  rw [eta, form_apply, form_apply, J_chain x y hy, G_chart x y hy]
  rfl

theorem continuous_eta (x : S3) (v : Fin 3 → E3) : Continuous (fun w ↦ eta x w v) := by
  simp only [eta, form_apply]
  apply continuous_D4_comp
  intro j
  refine Fin.cases ?_ (fun i ↦ ?_) j
  · simpa using (G_contDiff x).continuous
  · simp only [Fin.cons_succ]
    exact ((G_contDiff x).continuous_fderiv (by norm_num)).clm_apply continuous_const

theorem key_eventually' (x : S3) : ∀ᶠ y in nhds x, ∀ b b' : Basis (Fin (finrank ℝ E3)) ℝ E3,
    b.orientation = oFun x → b'.orientation = oFun y →
      0 < b.det fun i ↦ chartD x y (b' i) := by
  set e3 : Basis (Fin 3) ℝ E3 := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis with he3
  set g : E3 → ℝ := fun w ↦ eta x w e3 with hg
  have hgc : Continuous g := continuous_eta x e3
  set c : ℝ := g (extChartAt (𝓡 3) x x) with hc
  have hc0 : c ≠ 0 := by
    rw [hc, hg]
    simp only
    rw [← form_J_eq]
    exact form_basis_ne_zero x e3
  have hcont : ContinuousAt (fun y : S3 ↦ g (extChartAt (𝓡 3) x y) * c) x :=
    ((hgc.continuousAt).comp (continuousAt_extChartAt x)).mul continuousAt_const
  have hev : ∀ᶠ y in nhds x, 0 < g (extChartAt (𝓡 3) x y) * c :=
    hcont.eventually_mem (Ioi_mem_nhds (mul_self_pos.2 hc0))
  have hsrc : ∀ᶠ y in nhds x, y ∈ (chartAt E3 x).source :=
    (chartAt E3 x).open_source.mem_nhds (mem_chart_source E3 x)
  filter_upwards [hev, hsrc] with y hy hys b b' hb hb'
  have h1 := pos_of_orientation_eq x b hb
  have h2 := pos_of_orientation_eq y b' hb'
  set β := b.reindex (finCongr finrank_E3) with hβ
  set β' := b'.reindex (finCongr finrank_E3) with hβ'
  rw [form_J_chain x y hys, form_eq_mul _ β, form_eq_mul _ e3] at h2
  rw [form_J_eq, form_eq_mul _ e3] at h1
  have h3 : β.det (fun i ↦ chartD x y (β' i)) = b.det fun i ↦ chartD x y (b' i) := by
    rw [hβ, Basis.det_reindex]
    congr 1
    ext i
    simp [hβ']
  rw [h3] at h2
  change 0 < eta x (extChartAt (𝓡 3) x y) e3 * eta x (extChartAt (𝓡 3) x x) e3 at hy
  generalize eta x (extChartAt (𝓡 3) x y) e3 = gy at hy h2
  generalize eta x (extChartAt (𝓡 3) x x) e3 = a at hy h1
  generalize e3.det β = u at h1 h2
  generalize (b.det fun i => (chartD x y) (b' i)) = d at h2 ⊢
  have h5 : 0 < gy * u := by
    by_contra hneg
    have hneg' : gy * u ≤ 0 := not_lt.1 hneg
    nlinarith [mul_pos hy h1, sq_nonneg a]
  exact (pos_iff_pos_of_mul_pos h2).1 h5


def orientation : ManifoldOrientation (𝓡 3) S3 where
  toFun := oFun
  eventually_det_pos := key_eventually'


theorem hasDerivAt_expI (t : ℝ) : HasDerivAt (fun t : ℝ ↦ Complex.exp (t * Complex.I))
    (Complex.exp (t * Complex.I) * Complex.I) t := by
  have h1 : HasDerivAt (fun t : ℝ ↦ (t : ℂ) * Complex.I) Complex.I t := by
    simpa using ((hasDerivAt_id t).ofReal_comp).mul_const Complex.I
  exact h1.cexp

theorem re_expI : (⇑Complex.reCLM ∘ fun t : ℝ => Complex.exp (↑t * Complex.I)) = Real.cos := by
  funext s
  simp [Complex.exp_ofReal_mul_I_re]

theorem im_expI : (⇑Complex.imCLM ∘ fun t : ℝ => Complex.exp (↑t * Complex.I)) = Real.sin := by
  funext s
  simp [Complex.exp_ofReal_mul_I_im]

theorem hasDerivAt_cos (t : ℝ) : HasDerivAt Real.cos (-Real.sin t) t := by
  have h := (Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_expI t))
  have e2 : Complex.reCLM (Complex.exp (↑t * Complex.I) * Complex.I) = -Real.sin t := by
    simp [Complex.exp_ofReal_mul_I_im]
  rw [re_expI, e2] at h
  exact h

theorem hasDerivAt_sin (t : ℝ) : HasDerivAt Real.sin (Real.cos t) t := by
  have h := (Complex.imCLM.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_expI t))
  have e2 : Complex.imCLM (Complex.exp (↑t * Complex.I) * Complex.I) = Real.cos t := by
    simp [Complex.exp_ofReal_mul_I_re]
  rw [im_expI, e2] at h
  exact h

theorem contDiff_expI : ContDiff ℝ ∞ (fun t : ℝ ↦ Complex.exp (t * Complex.I)) :=
  Complex.contDiff_exp.comp (Complex.ofRealCLM.contDiff.mul contDiff_const)

theorem contDiff_cos : ContDiff ℝ ∞ Real.cos := by
  have h := Complex.reCLM.contDiff.comp contDiff_expI
  rw [re_expI] at h
  exact h

theorem contDiff_sin : ContDiff ℝ ∞ Real.sin := by
  have h := Complex.imCLM.contDiff.comp contDiff_expI
  rw [im_expI] at h
  exact h


def Nf (p : ℝ × ℝ × ℝ) : E4 :=
  !₂[Real.cos (p.2.1 / 2), Real.sin (p.2.1 / 2), p.2.2 / 4, p.1 / 4]

theorem Nf_ne_zero (p : ℝ × ℝ × ℝ) : Nf p ≠ 0 := by
  intro h
  have h0 : Nf p 0 = 0 := by rw [h]; rfl
  have h1 : Nf p 1 = 0 := by rw [h]; rfl
  have h0' : Real.cos (p.2.1 / 2) = 0 := h0
  have h1' : Real.sin (p.2.1 / 2) = 0 := h1
  have := Real.sin_sq_add_cos_sq (p.2.1 / 2)
  rw [h0', h1'] at this
  norm_num at this

def Ff (p : ℝ × ℝ × ℝ) : E4 := ‖Nf p‖⁻¹ • Nf p

theorem normalize_mem (v : E4) (hv : v ≠ 0) : ‖v‖⁻¹ • v ∈ sphere (0 : E4) 1 := by
  rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
    inv_mul_cancel₀ (norm_ne_zero_iff.2 hv)]

theorem Ff_mem (p : ℝ × ℝ × ℝ) : Ff p ∈ sphere (0 : E4) 1 := normalize_mem _ (Nf_ne_zero p)

def Tf (p : ℝ × ℝ × ℝ) : S3 := ⟨Ff p, Ff_mem p⟩

theorem Nf_contDiff : ContDiff ℝ ∞ Nf := by
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · show ContDiff ℝ ∞ (fun p : ℝ × ℝ × ℝ ↦ Real.cos (p.2.1 / 2))
    exact contDiff_cos.comp (by fun_prop)
  · show ContDiff ℝ ∞ (fun p : ℝ × ℝ × ℝ ↦ Real.sin (p.2.1 / 2))
    exact contDiff_sin.comp (by fun_prop)
  · show ContDiff ℝ ∞ (fun p : ℝ × ℝ × ℝ ↦ p.2.2 / 4)
    fun_prop
  · show ContDiff ℝ ∞ (fun p : ℝ × ℝ × ℝ ↦ p.1 / 4)
    fun_prop

theorem Ff_contDiff : ContDiff ℝ ∞ Ff :=
  ((ContDiff.norm ℝ Nf_contDiff Nf_ne_zero).inv
    (fun p ↦ norm_ne_zero_iff.2 (Nf_ne_zero p))).smul Nf_contDiff

theorem Tf_contMDiff : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) ∞ Tf :=
  ContMDiff.codRestrict_sphere (n := 3) Ff_contDiff.contMDiff Ff_mem

theorem Ff_chain (p : ℝ × ℝ × ℝ) :
    fderiv ℝ Ff p =
      (J (Tf p)).comp (fderiv ℝ (fun q ↦ extChartAt (𝓡 3) (Tf p) (Tf q)) p) := by
  set x := Tf p with hx
  set h : ℝ × ℝ × ℝ → E3 := fun q ↦ extChartAt (𝓡 3) x (Tf q) with hh
  have hT : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) Tf p :=
    (Tf_contMDiff p).mdifferentiableAt (by simp)
  have hchart : MDifferentiableAt (𝓡 3) 𝓘(ℝ, E3) (extChartAt (𝓡 3) x) (Tf p) :=
    mdifferentiableAt_extChartAt (mem_chart_source E3 x)
  have hh' : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, E3) h p := hchart.comp p hT
  have hd : DifferentiableAt ℝ h p := hh'.differentiableAt
  have heq : Ff =ᶠ[nhds p] G x ∘ h := by
    have hopen : IsOpen (extChartAt (𝓡 3) x).source := isOpen_extChartAt_source x
    have hmem : Tf ⁻¹' (extChartAt (𝓡 3) x).source ∈ nhds p :=
      (Tf_contMDiff.continuous.continuousAt).preimage_mem_nhds
        (hopen.mem_nhds (mem_extChartAt_source x))
    filter_upwards [hmem] with q hq
    simp only [Function.comp, G, hh]
    rw [(extChartAt (𝓡 3) x).left_inv hq]
    rfl
  rw [heq.fderiv_eq,
    fderiv_comp p ((G_contDiff x).differentiable (by norm_num)).differentiableAt hd, J_eq]

theorem det4 (M : Matrix (Fin 4) (Fin 4) ℝ) : M.det =
    M 0 0 * (M 1 1 * M 2 2 * M 3 3 - M 1 1 * M 2 3 * M 3 2 - M 1 2 * M 2 1 * M 3 3
      + M 1 2 * M 2 3 * M 3 1 + M 1 3 * M 2 1 * M 3 2 - M 1 3 * M 2 2 * M 3 1)
    - M 0 1 * (M 1 0 * M 2 2 * M 3 3 - M 1 0 * M 2 3 * M 3 2 - M 1 2 * M 2 0 * M 3 3
      + M 1 2 * M 2 3 * M 3 0 + M 1 3 * M 2 0 * M 3 2 - M 1 3 * M 2 2 * M 3 0)
    + M 0 2 * (M 1 0 * M 2 1 * M 3 3 - M 1 0 * M 2 3 * M 3 1 - M 1 1 * M 2 0 * M 3 3
      + M 1 1 * M 2 3 * M 3 0 + M 1 3 * M 2 0 * M 3 1 - M 1 3 * M 2 1 * M 3 0)
    - M 0 3 * (M 1 0 * M 2 1 * M 3 2 - M 1 0 * M 2 2 * M 3 1 - M 1 1 * M 2 0 * M 3 2
      + M 1 1 * M 2 2 * M 3 0 + M 1 2 * M 2 0 * M 3 1 - M 1 2 * M 2 1 * M 3 0) := by
  rw [Matrix.det_succ_row_zero]
  simp [Fin.sum_univ_succ, Matrix.det_fin_three, Fin.succAbove]
  ring

def sb : Basis (Fin 3) ℝ (ℝ × ℝ × ℝ) :=
  Module.Basis.ofEquivFun (((LinearEquiv.refl ℝ ℝ).prodCongr
    (LinearEquiv.finTwoArrow ℝ ℝ).symm).trans (Fin.consLinearEquiv ℝ fun _ : Fin 3 => ℝ))

theorem sb_orientation : sb.orientation = Canon.Skein.StandardBall.orientation := rfl

theorem sb_zero : sb 0 = (1, 0, 0) := by
  simp [sb, Basis.coe_ofEquivFun, Fin.tail]

theorem sb_one : sb 1 = (0, 1, 0) := by
  simp [sb, Basis.coe_ofEquivFun, Fin.tail]

theorem sb_two : sb 2 = (0, 0, 1) := by
  simp [sb, Basis.coe_ofEquivFun, Fin.tail]

def πx : ℝ × ℝ × ℝ →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)

def πy : ℝ × ℝ × ℝ →L[ℝ] ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))

def πz : ℝ × ℝ × ℝ →L[ℝ] ℝ :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))

theorem hasFDerivAt_half_y (p : ℝ × ℝ × ℝ) :
    HasFDerivAt (fun q : ℝ × ℝ × ℝ ↦ q.2.1 / 2) ((2:ℝ)⁻¹ • πy) p := by
  have h := ((2:ℝ)⁻¹ • πy).hasFDerivAt (x := p)
  have e : ⇑((2:ℝ)⁻¹ • πy) = fun q : ℝ × ℝ × ℝ ↦ q.2.1 / 2 := by
    funext q
    simp [πy]
    ring
  rwa [e] at h

theorem Nf_hasFDerivAt0 (p : ℝ × ℝ × ℝ) :
    HasFDerivAt (fun q ↦ Nf q 0) (-Real.sin (p.2.1 / 2) • ((2:ℝ)⁻¹ • πy)) p := by
  have h := (hasDerivAt_cos (p.2.1 / 2)).comp_hasFDerivAt p (hasFDerivAt_half_y p)
  exact h

theorem Nf_hasFDerivAt1 (p : ℝ × ℝ × ℝ) :
    HasFDerivAt (fun q ↦ Nf q 1) (Real.cos (p.2.1 / 2) • ((2:ℝ)⁻¹ • πy)) p := by
  have h := (hasDerivAt_sin (p.2.1 / 2)).comp_hasFDerivAt p (hasFDerivAt_half_y p)
  exact h

theorem Nf_hasFDerivAt2 (p : ℝ × ℝ × ℝ) :
    HasFDerivAt (fun q ↦ Nf q 2) ((4:ℝ)⁻¹ • πz) p := by
  have h := ((4:ℝ)⁻¹ • πz).hasFDerivAt (x := p)
  have e : ⇑((4:ℝ)⁻¹ • πz) = fun q : ℝ × ℝ × ℝ ↦ Nf q 2 := by
    funext q
    simp [πz, Nf]
    ring
  rwa [e] at h

theorem Nf_hasFDerivAt3 (p : ℝ × ℝ × ℝ) :
    HasFDerivAt (fun q ↦ Nf q 3) ((4:ℝ)⁻¹ • πx) p := by
  have h := ((4:ℝ)⁻¹ • πx).hasFDerivAt (x := p)
  have e : ⇑((4:ℝ)⁻¹ • πx) = fun q : ℝ × ℝ × ℝ ↦ Nf q 3 := by
    funext q
    simp [πx, Nf]
    ring
  rwa [e] at h

theorem fderiv_Nf_apply (p v : ℝ × ℝ × ℝ) (i : Fin 4) :
    (fderiv ℝ Nf p v) i = fderiv ℝ (fun q ↦ Nf q i) p v := by
  have hN := (Nf_contDiff.differentiable (by norm_num) p).hasFDerivAt
  have h := ((PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 (Nf p) i).comp p hN).fderiv
  rw [show (fun q ↦ Nf q i) = (fun f : E4 ↦ f i) ∘ Nf from rfl, h]
  rfl

theorem D4_Ff (p : ℝ × ℝ × ℝ) :
    D4 ![Ff p, fderiv ℝ Ff p (sb 0), fderiv ℝ Ff p (sb 1), fderiv ℝ Ff p (sb 2)] =
      ‖Nf p‖⁻¹ ^ 4 / 32 := by
  have h0 := (Nf_hasFDerivAt0 p).fderiv
  have h1 := (Nf_hasFDerivAt1 p).fderiv
  have h2 := (Nf_hasFDerivAt2 p).fderiv
  have h3 := (Nf_hasFDerivAt3 p).fderiv
  have hN : DifferentiableAt ℝ Nf p := Nf_contDiff.differentiable (by norm_num) p
  have hc : DifferentiableAt ℝ (fun q ↦ ‖Nf q‖⁻¹) p :=
    ((ContDiff.norm ℝ Nf_contDiff Nf_ne_zero).inv
      (fun p ↦ norm_ne_zero_iff.2 (Nf_ne_zero p))).differentiable (by norm_num) p
  have hF : fderiv ℝ Ff p = ‖Nf p‖⁻¹ • fderiv ℝ Nf p +
      (fderiv ℝ (fun q ↦ ‖Nf q‖⁻¹) p).smulRight (Nf p) := fderiv_fun_smul hc hN
  have e0 : (Nf p) 0 = Real.cos (p.2.1 / 2) := rfl
  have e1 : (Nf p) 1 = Real.sin (p.2.1 / 2) := rfl
  have e2 : (Nf p) 2 = p.2.2 / 4 := rfl
  have e3 : (Nf p) 3 = p.1 / 4 := rfl
  have f0 : (Ff p) 0 = ‖Nf p‖⁻¹ * Real.cos (p.2.1 / 2) := rfl
  have f1 : (Ff p) 1 = ‖Nf p‖⁻¹ * Real.sin (p.2.1 / 2) := rfl
  have f2 : (Ff p) 2 = ‖Nf p‖⁻¹ * (p.2.2 / 4) := rfl
  have f3 : (Ff p) 3 = ‖Nf p‖⁻¹ * (p.1 / 4) := rfl
  have px : ∀ a b c : ℝ, πx (a, b, c) = a := fun _ _ _ ↦ rfl
  have py : ∀ a b c : ℝ, πy (a, b, c) = b := fun _ _ _ ↦ rfl
  have pz : ∀ a b c : ℝ, πz (a, b, c) = c := fun _ _ _ ↦ rfl
  rw [D4_apply, det4, hF]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    add_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    fderiv_Nf_apply, h0, h1, h2, h3, sb_zero, sb_one, sb_two, e0, e1, e2, e3, f0, f1, f2, f3,
    px, py, pz]
  have hcs := Real.cos_sq_add_sin_sq (p.2.1 / 2)
  generalize Real.cos (p.2.1 / 2) = C at hcs ⊢
  generalize Real.sin (p.2.1 / 2) = S at hcs ⊢
  generalize ‖Nf p‖⁻¹ = c
  generalize (fderiv ℝ (fun q => ‖Nf q‖⁻¹) p) (1, 0, 0) = c1
  generalize (fderiv ℝ (fun q => ‖Nf q‖⁻¹) p) (0, 1, 0) = c2
  generalize (fderiv ℝ (fun q => ‖Nf q‖⁻¹) p) (0, 0, 1) = c3
  linear_combination (c ^ 4 / 32) * hcs

theorem form_apply' (x : E4) (L : E3 →L[ℝ] E4) (v : Fin 3 → E3) :
    form x L v = D4 ![x, L (v 0), L (v 1), L (v 2)] := by
  rw [form_apply]
  congr 1
  funext j
  fin_cases j <;> rfl

theorem chart_condition (p : ℝ × ℝ × ℝ) :
    ∃ e : (ℝ × ℝ × ℝ) ≃L[ℝ] E3,
      (e : (ℝ × ℝ × ℝ) →L[ℝ] E3) = fderiv ℝ (fun y ↦ extChartAt (𝓡 3) (Tf p) (Tf y)) p ∧
      Orientation.map (Fin 3) e.toLinearEquiv Canon.Skein.StandardBall.orientation =
        Orientation.reindex ℝ E3 (finCongr (Fact.out : finrank ℝ E3 = 3))
          (orientation.toFun (Tf p)) := by
  set x := Tf p with hx
  set e₀ := fderiv ℝ (fun y ↦ extChartAt (𝓡 3) x (Tf y)) p with he₀
  have hpos : 0 < form (x : E4) (J x) (fun i ↦ e₀ (sb i)) := by
    rw [form_apply']
    have hch := Ff_chain p
    have hv : ∀ v, J x (e₀ v) = fderiv ℝ Ff p v := fun v ↦ by rw [hch]; rfl
    rw [hv, hv, hv]
    have hD := D4_Ff p
    have hxe : (x : E4) = Ff p := rfl
    rw [hxe, hD]
    have : 0 < ‖Nf p‖ := norm_pos_iff.2 (Nf_ne_zero p)
    positivity
  have hli : LinearIndependent ℝ (fun i ↦ e₀ (sb i)) := by
    by_contra h
    have h0 := (form (x : E4) (J x)).map_linearDependent _ h
    rw [h0] at hpos
    exact lt_irrefl _ hpos
  have hcard : Fintype.card (Fin 3) = finrank ℝ E3 := by simp
  set b3 : Basis (Fin 3) ℝ E3 := basisOfLinearIndependentOfCardEqFinrank hli hcard with hb3def
  have hb3 : ⇑b3 = fun i ↦ e₀ (sb i) := coe_basisOfLinearIndependentOfCardEqFinrank _ _
  set eL : (ℝ × ℝ × ℝ) ≃ₗ[ℝ] E3 := sb.equiv b3 (Equiv.refl _) with heL
  refine ⟨eL.toContinuousLinearEquiv, ?_, ?_⟩
  · apply ContinuousLinearMap.coe_injective
    apply sb.ext
    intro i
    simp [eL, hb3]
  · rw [← sb_orientation, ← Basis.orientation_map]
    have hmap : sb.map eL.toContinuousLinearEquiv.toLinearEquiv = b3 := by
      apply Basis.eq_of_apply_eq
      intro i
      simp [eL]
    rw [hmap]
    apply orientation_eq_of_pos
    rw [hb3]
    exact hpos

theorem normalize_inj (u v : E4) (hu : u ≠ 0) (hv : v ≠ 0)
    (h01 : u 0 ^ 2 + u 1 ^ 2 = 1) (h01' : v 0 ^ 2 + v 1 ^ 2 = 1)
    (h : ‖u‖⁻¹ • u = ‖v‖⁻¹ • v) : u = v := by
  have hs : 0 < ‖u‖⁻¹ := inv_pos.2 (norm_pos_iff.2 hu)
  have ht : 0 < ‖v‖⁻¹ := inv_pos.2 (norm_pos_iff.2 hv)
  have hc : ∀ i, ‖u‖⁻¹ * u i = ‖v‖⁻¹ * v i := fun i ↦ by
    have h' := congrArg (fun w : E4 ↦ w i) h
    simpa using h'
  generalize ‖u‖⁻¹ = s at hs hc
  generalize ‖v‖⁻¹ = t at ht hc
  have hst : s = t := by
    have h0 := hc 0
    have h1 := hc 1
    have e1 : s ^ 2 * (u 0 ^ 2 + u 1 ^ 2) = t ^ 2 * (v 0 ^ 2 + v 1 ^ 2) := by
      have e2 : (s * u 0) ^ 2 + (s * u 1) ^ 2 = (t * v 0) ^ 2 + (t * v 1) ^ 2 := by rw [h0, h1]
      linear_combination e2
    rw [h01, h01', mul_one, mul_one] at e1
    exact (sq_eq_sq₀ hs.le ht.le).1 e1
  ext i
  have hi := hc i
  rw [hst] at hi
  exact mul_left_cancel₀ ht.ne' hi

def Uset : Set (ℝ × ℝ × ℝ) := {p | -2 < p.2.1 ∧ p.2.1 < 2}

theorem isOpen_Uset : IsOpen Uset := by
  have h1 : IsOpen {p : ℝ × ℝ × ℝ | -2 < p.2.1} :=
    isOpen_lt continuous_const (continuous_fst.comp continuous_snd)
  have h2 : IsOpen {p : ℝ × ℝ × ℝ | p.2.1 < 2} :=
    isOpen_lt (continuous_fst.comp continuous_snd) continuous_const
  exact h1.inter h2

def Vset : Set (ℝ × ℝ × ℝ) := {p | -2 ≤ p.2.1 ∧ p.2.1 ≤ 2}

theorem Tf_injOn : Set.InjOn Tf Vset := by
  intro p hp p' hp' h
  have hF : Ff p = Ff p' := congrArg Subtype.val h
  have hN : Nf p = Nf p' := by
    apply normalize_inj _ _ (Nf_ne_zero p) (Nf_ne_zero p') _ _ hF
    · exact Real.cos_sq_add_sin_sq (p.2.1 / 2)
    · exact Real.cos_sq_add_sin_sq (p'.2.1 / 2)
  have h1 : Real.sin (p.2.1 / 2) = Real.sin (p'.2.1 / 2) := congrArg (fun w : E4 ↦ w 1) hN
  have h2 : p.2.2 / 4 = p'.2.2 / 4 := congrArg (fun w : E4 ↦ w 2) hN
  have h3 : p.1 / 4 = p'.1 / 4 := congrArg (fun w : E4 ↦ w 3) hN
  have hpi := Real.one_le_pi_div_two
  have hy : p.2.1 / 2 = p'.2.1 / 2 := by
    apply Real.injOn_sin _ _ h1
    · exact ⟨by linarith [hp.1], by linarith [hp.2]⟩
    · exact ⟨by linarith [hp'.1], by linarith [hp'.2]⟩
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · linarith
  · linarith
  · linarith

theorem Uset_subset : Uset ⊆ Vset := fun _ hp ↦ ⟨hp.1.le, hp.2.le⟩


def cubeChart : C(SkeinCube, S3) :=
  ⟨fun p => Tf p.1, Tf_contMDiff.continuous.comp continuous_subtype_val⟩

theorem cubeChart_mem_orientedCharts :
    cubeChart ∈ SkeinCube.orientedCharts orientation := by
  refine ⟨inferInstance, Uset, Tf, isOpen_Uset, ?_, Tf_contMDiff.contMDiffOn,
    Tf_injOn.mono Uset_subset, fun p _ ↦ chart_condition p, fun q => rfl⟩
  intro q
  have h1 : -1 ≤ (q.2.1 : ℝ) := q.2.1.2.1
  have h2 : (q.2.1 : ℝ) ≤ 1 := q.2.1.2.2
  constructor
  · show -2 < (q.2.1 : ℝ)
    linarith
  · show (q.2.1 : ℝ) < 2
    linarith

end ThreeSphere
