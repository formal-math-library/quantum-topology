import Canon.Other.Proofs.Lemmas.Manifold.SurfacePatch.Basic
import Canon.Other.Proofs.Lemmas.Skein.ClassicalBasis.Discs
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Plane coordinates along the edge of a disc

A curve of a diagram whose points form the edge of an embedded disc runs through none of its inner
points twice. Near an inner point through which a curve runs once there are plane coordinates in
which the curve is the real axis.
-/

noncomputable section

open Set Metric Filter Function Topology
open scoped Manifold ContDiff ComplexConjugate

namespace Canon.MarkedSurface

variable {S : MarkedSurface}

/-- An injective immersion of an open set of the plane has a smooth inverse. -/
lemma contMDiffAt_invFunOn {G : ℂ → S.carrier} {O : Set ℂ} (hO : IsOpen O)
    (hG : ∀ z ∈ O, ContMDiffAt 𝓘(ℝ, ℂ) (𝓡∂ 2) ∞ G z) (hinj : InjOn G O)
    (himm : ∀ z ∈ O, Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 2) G z)) {z : ℂ} (hz : z ∈ O) :
    ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ (invFunOn G O) (G z) := by
  set κ := extChartAt (𝓡∂ 2) (G z)
  have hκ : ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ κ (G z) := contMDiffAt_extChartAt
  have hc : ContDiffAt ℝ ∞ (κ ∘ G) z := contMDiffAt_iff_contDiffAt.1 (hκ.comp z (hG z hz))
  have hd : fderiv ℝ (κ ∘ G) z = mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 2) G z := by
    rw [((hG z hz).mdifferentiableAt (by simp)).mfderiv]
    simp [κ, writtenInExtChartAt, Function.comp_def, chartAt_self_eq]
  obtain ⟨K, hK, hev⟩ := exists_contDiffAt_leftInverse hc (hd ▸ himm z hz)
  refine (hK.contMDiffAt.comp (G z) hκ).congr_of_eventuallyEq ?_
  obtain ⟨W, hW, hWo, hzW⟩ := _root_.mem_nhds_iff.1 (inter_mem hev (hO.mem_nhds hz))
  have hopen := (isOpen_image_of_injOn hWo (fun y hy =>
      (hG y (hW hy).2).continuousAt.continuousWithinAt)
    (hinj.mono fun y hy => (hW hy).2)).1
  filter_upwards [hopen.mem_nhds ⟨z, hzW, rfl⟩] with x hx
  obtain ⟨y, hy, rfl⟩ := hx
  rw [hinj.leftInvOn_invFunOn (hW hy).2]
  exact (hW hy).1.symm

/-- A parametrisation of an open piece of a surface by the plane. -/
structure IsPlaneParam (g : ℂ → S.carrier) : Prop where
  contMDiff : ContMDiff 𝓘(ℝ, ℂ) (𝓡∂ 2) ∞ g
  injective : Injective g
  injective_mfderiv : ∀ z, Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 2) g z)

namespace IsPlaneParam

variable {g : ℂ → S.carrier}

lemma isOpen_image (h : IsPlaneParam g) {W : Set ℂ} (hW : IsOpen W) : IsOpen (g '' W) :=
  (isOpen_image_of_injOn hW h.contMDiff.continuous.continuousOn h.injective.injOn).1

lemma range_mem_nhds (h : IsPlaneParam g) (z : ℂ) : range g ∈ 𝓝 (g z) :=
  (image_univ ▸ h.isOpen_image isOpen_univ).mem_nhds (mem_range_self z)

lemma isInteriorPoint (h : IsPlaneParam g) (z : ℂ) : (𝓡∂ 2).IsInteriorPoint (g z) :=
  (isOpen_image_of_injOn isOpen_univ h.contMDiff.continuous.continuousOn h.injective.injOn).2
    (mem_image_of_mem g (mem_univ z))

end IsPlaneParam

variable {f : closedBall (0 : ℂ) 1 → S.carrier}

namespace CurveDiagram

variable {D : CurveDiagram S} {i : Fin D.numCurves}

/-- The unit circle as the edge of the closed disc. -/
def circleEdge (u : Circle) : closedBall (0 : ℂ) 1 := ⟨u, by simp [Circle.norm_coe]⟩

lemma isEmbedding_circleEdge : IsEmbedding circleEdge :=
  have hc : Continuous circleEdge := continuous_subtype_val.subtype_mk _
  (hc.isClosedEmbedding
    fun _ _ h => Circle.ext (congrArg (fun z : closedBall (0 : ℂ) 1 => (z : ℂ)) h)).isEmbedding

lemma range_circleEdge : range circleEdge = {z : closedBall (0 : ℂ) 1 | ‖(z : ℂ)‖ = 1} := by
  ext z
  refine ⟨?_, fun hz => ⟨⟨z, mem_sphere_zero_iff_norm.2 hz⟩, rfl⟩⟩
  rintro ⟨u, rfl⟩
  exact Circle.norm_coe u

/-- On a curve which is the edge of a disc, the images of intervals of parameters are
neighbourhoods in the curve. -/
lemma image_mem_nhdsWithin_component (hf : IsEmbedding f)
    (he : f '' {z | ‖(z : ℂ)‖ = 1} = D.component i) {s : ℝ} (hs : s ∈ innerDomain (D.isArc i))
    {J : Set ℝ} (hJ : J ∈ 𝓝 s) : D.curve i '' J ∈ 𝓝[D.component i] (D.curve i s) := by
  have hE : IsEmbedding (f ∘ circleEdge) := hf.comp isEmbedding_circleEdge
  have hrange : range (f ∘ circleEdge) = D.component i := by
    rw [range_comp, range_circleEdge, he]
  classical
  let φ : ℝ → Circle := fun t => invFun (f ∘ circleEdge) (D.curve i t)
  have hφ : ∀ t ∈ paramDomain (D.isArc i), (f ∘ circleEdge) (φ t) = D.curve i t := fun t ht =>
    invFun_eq (show D.curve i t ∈ range (f ∘ circleEdge) from hrange ▸ ⟨t, ht, rfl⟩)
  have hφc : ContinuousOn φ (paramDomain (D.isArc i)) := by
    rw [hE.isInducing.continuousOn_iff]
    exact (D.isTransverse.continuousOn i).congr hφ
  have hP : paramDomain (D.isArc i) ∈ 𝓝 s :=
    mem_of_superset ((isOpen_innerDomain _).mem_nhds hs) (innerDomain_subset _)
  obtain ⟨U, hU, hinj⟩ := exists_injOn_nhds i hs
  set ψ : ℝ → ℝ := fun t => Complex.arg ((φ t * (φ s)⁻¹ : Circle) : ℂ)
  have hψexp : ∀ t, Circle.exp (ψ t) * φ s = φ t := fun t => by
    show Circle.exp (Complex.arg ((φ t * (φ s)⁻¹ : Circle) : ℂ)) * φ s = φ t
    rw [Circle.exp_arg, inv_mul_cancel_right]
  have hψs : ψ s = 0 := by simp [ψ]
  have hψc : ∀ᶠ t in 𝓝 s, ContinuousAt ψ t := by
    have hq : ∀ᶠ t in 𝓝 s, ContinuousAt (fun t => ((φ t * (φ s)⁻¹ : Circle) : ℂ)) t := by
      filter_upwards [eventually_mem_nhds_iff.2 hP] with t ht
      have hct : ContinuousAt φ t := hφc.continuousAt ht
      exact ContinuousAt.comp (g := ((↑) : Circle → ℂ)) continuous_subtype_val.continuousAt
          (hct.mul_const _)
    have hpos : ∀ᶠ t in 𝓝 s, ((φ t * (φ s)⁻¹ : Circle) : ℂ) ∈ Complex.slitPlane :=
      hq.self_of_nhds.eventually_mem (Complex.isOpen_slitPlane.mem_nhds (by simp))
    filter_upwards [hq, hpos] with t h1 h2
    exact ContinuousAt.comp (g := Complex.arg) (Complex.continuousAt_arg h2) h1
  obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhds_iff.1
    (inter_mem (inter_mem hJ hU) (inter_mem hP hψc))
  have hI : Icc (s - δ / 2) (s + δ / 2) ⊆ ball s δ := fun t ht => by
    rw [mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [ht.1, ht.2]
  have hψI : ContinuousOn ψ (Icc (s - δ / 2) (s + δ / 2)) := fun t ht =>
    ((hsub (hI ht)).2.2).continuousWithinAt
  have hψi : InjOn ψ (Icc (s - δ / 2) (s + δ / 2)) := fun a ha b hb h => by
    refine hinj (hsub (hI ha)).1.2 (hsub (hI hb)).1.2 ?_
    rw [← hφ a (hsub (hI ha)).2.1, ← hφ b (hsub (hI hb)).2.1, ← hψexp a, ← hψexp b, h]
  have hN : ψ '' Icc (s - δ / 2) (s + δ / 2) ∈ 𝓝 (0 : ℝ) := by
    rw [← hψs]
    have hmem : s ∈ Icc (s - δ / 2) (s + δ / 2) := ⟨by linarith, by linarith⟩
    rcases hψI.strictMonoOn_of_injOn_Icc' (by linarith) hψi with hm | hm
    · refine mem_of_superset (Icc_mem_nhds (hm ⟨le_rfl, by linarith⟩ hmem (by linarith))
        (hm hmem ⟨by linarith, le_rfl⟩ (by linarith))) ?_
      exact intermediate_value_Icc (by linarith) hψI
    · refine mem_of_superset (Icc_mem_nhds (hm hmem ⟨by linarith, le_rfl⟩ (by linarith))
        (hm ⟨le_rfl, by linarith⟩ hmem (by linarith))) ?_
      exact intermediate_value_Icc' (by linarith) hψI
  have hopen : (fun r => Circle.exp r * φ s) '' (ψ '' Icc (s - δ / 2) (s + δ / 2)) ∈ 𝓝 (φ s) := by
    have h1 := ((Homeomorph.mulRight (φ s)).isOpenMap.comp
      Circle.isCoveringMap_exp.isLocalHomeomorph.isOpenMap).image_mem_nhds hN
    simpa using h1
  have hW := hE.isInducing.nhds_eq_comap (φ s) ▸ hopen
  obtain ⟨V, hV, hVsub⟩ := Filter.mem_comap.1 hW
  rw [hφ s (innerDomain_subset _ hs)] at hV
  refine mem_of_superset (inter_mem_nhdsWithin _ hV) ?_
  rintro y ⟨hy, hyV⟩
  obtain ⟨u, rfl⟩ := hrange.symm.subset hy
  obtain ⟨_, ⟨t, ht, rfl⟩, hu⟩ := hVsub (show u ∈ (f ∘ circleEdge) ⁻¹' V from hyV)
  refine ⟨t, (hsub (hI ht)).1.1, ?_⟩
  rw [← hu]
  dsimp only
  rw [hψexp, ← hφ t (hsub (hI ht)).2.1]

/-- A curve which is the edge of a disc passes through none of its inner points twice. -/
lemma exists_int_of_curve_eq (hf : IsEmbedding f)
    (he : f '' {z | ‖(z : ℂ)‖ = 1} = D.component i) {s t : ℝ}
    (hs : s ∈ innerDomain (D.isArc i)) (ht : t ∈ innerDomain (D.isArc i))
    (h : D.curve i s = D.curve i t) : ∃ k : ℤ, t = s + k := by
  by_contra hne
  set d := |(t - s) - round (t - s)|
  have hd : 0 < d := abs_pos.2 fun h0 => hne ⟨round (t - s), by linarith⟩
  have hV : D.curve i '' (ball t (d / 2) ∩ innerDomain (D.isArc i)) ∈
      𝓝[D.component i] (D.curve i s) := h ▸ image_mem_nhdsWithin_component hf he ht
    (inter_mem (ball_mem_nhds _ (half_pos hd)) ((isOpen_innerDomain _).mem_nhds ht))
  have hc : Tendsto (D.curve i) (𝓝 s) (𝓝[D.component i] (D.curve i s)) := by
    have hP : paramDomain (D.isArc i) ∈ 𝓝 s :=
      mem_of_superset ((isOpen_innerDomain _).mem_nhds hs) (innerDomain_subset _)
    exact tendsto_nhdsWithin_iff.2 ⟨((D.isTransverse.continuousOn i).continuousAt hP),
      mem_of_superset hP fun u hu => ⟨u, hu, rfl⟩⟩
  obtain ⟨U, hU, hinj⟩ := exists_injOn_nhds i hs
  have hA := inter_mem (inter_mem hU (hc hV))
    (inter_mem (ball_mem_nhds s (half_pos hd)) ((isOpen_innerDomain _).mem_nhds hs))
  refine (infinite_of_mem_nhds s hA).image (hinj.mono fun u hu => hu.1.1)
    (D.finite_crossingPoints.subset ?_)
  rintro _ ⟨a, ⟨⟨-, b, ⟨hb, hbi⟩, hab⟩, ha, hai⟩, rfl⟩
  refine ⟨i, i, a, hai, b, hbi, rfl, hab, fun ⟨_, k, hk⟩ => ?_⟩
  rw [mem_ball, Real.dist_eq] at ha hb
  have h1 : d ≤ |(t - s) - (k : ℝ)| := round_le (t - s) k
  have h2 : |(t - s) - (k : ℝ)| ≤ |a - s| + |b - t| := by
    rw [show t - s - (k : ℝ) = (a - s) - (b - t) by rw [hk]; ring]
    exact abs_sub _ _
  linarith

/-- Near an inner point through which a curve runs once there are plane coordinates in which the
curve is the real axis. -/
lemma exists_line_param (i : Fin D.numCurves) {s : ℝ} (hs : s ∈ innerDomain (D.isArc i))
    (honce : ∀ t ∈ paramDomain (D.isArc i), D.curve i t = D.curve i s → ∃ k : ℤ, t = s + k)
    {U : Set S.carrier} (hU : U ∈ 𝓝 (D.curve i s)) :
    ∃ g : ℂ → S.carrier, IsPlaneParam g ∧ g 0 = D.curve i s ∧ range g ⊆ U ∧
      ∀ z, g z ∈ D.component i ↔ z.im = 0 := by
  set x := D.curve i s with hx
  set e := extChartAt (𝓡∂ 2) x
  have hP : paramDomain (D.isArc i) ∈ 𝓝 s :=
    mem_of_superset ((isOpen_innerDomain _).mem_nhds hs) (innerDomain_subset _)
  set W₀ : Set ℝ := innerDomain (D.isArc i) ∩ D.curve i ⁻¹' e.source
  have hW₀ : IsOpen W₀ := ((D.isTransverse.continuousOn i).mono
    (innerDomain_subset _)).isOpen_inter_preimage (isOpen_innerDomain _)
        (isOpen_extChartAt_source x)
  have hsW₀ : s ∈ W₀ := ⟨hs, mem_extChartAt_source x⟩
  have hcs : ∀ t ∈ W₀, ContDiffAt ℝ ∞ (e ∘ D.curve i) t := fun t ht => by
    have hc := (D.isTransverse.contMDiffOn i).contMDiffAt
      (mem_of_superset ((isOpen_innerDomain _).mem_nhds ht.1) (innerDomain_subset _))
    refine contMDiffAt_iff_contDiffAt.1 (ContMDiffAt.comp t ?_ hc)
    exact contMDiffAt_extChartAt' (by simpa [e, extChartAt_source] using ht.2)
  set v := deriv (e ∘ D.curve i) s
  have hvd : HasDerivAt (e ∘ D.curve i) v s :=
    ((hcs s hsW₀).differentiableAt (by simp)).hasDerivAt
  have hv : v ≠ 0 := by
    rw [← curveVelocityWithin_eq (innerDomain_subset _ hs)
      ((D.isTransverse.continuousOn i) s (innerDomain_subset _ hs)) hvd.hasDerivWithinAt]
    exact D.isTransverse.2.2.1 i s (innerDomain_subset _ hs)
  set N : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-v 1, v 0]
  set G : ℂ → EuclideanSpace ℝ (Fin 2) := fun z => (e ∘ D.curve i) (s + z.re) + z.im • N
  set T : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    Complex.reCLM.smulRight v + Complex.imCLM.smulRight N
  have hGd : HasFDerivAt G T 0 := by
    have h1 : HasFDerivAt (fun z : ℂ => s + z.re) Complex.reCLM 0 :=
      Complex.reCLM.hasFDerivAt.const_add s
    have h2 : HasFDerivAt ((e ∘ D.curve i) ∘ fun z : ℂ => s + z.re) _ 0 :=
      HasFDerivAt.comp (0 : ℂ) (by simpa using hvd.hasFDerivAt) h1
    refine (h2.add (Complex.imCLM.hasFDerivAt.smul_const N)).congr_fderiv ?_
    ext z; simp [T]
  have hTi : Injective (T : ℂ →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) := by
    refine (injective_iff_map_eq_zero _).2 fun z hz => ?_
    have hn : v 0 ^ 2 + v 1 ^ 2 ≠ 0 := fun h => hv (by
      ext m; fin_cases m <;> simp <;> nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)])
    have h0 := congrArg (fun w => w 0) hz
    have h1 := congrArg (fun w => w 1) hz
    simp [T, N] at h0 h1
    apply Complex.ext
    · exact (mul_eq_zero.1 (show z.re * (v 0 ^ 2 + v 1 ^ 2) = 0 by
        linear_combination v 0 * h0 + v 1 * h1)).resolve_right hn
    · exact (mul_eq_zero.1 (show z.im * (v 0 ^ 2 + v 1 ^ 2) = 0 by
        linear_combination v 0 * h1 - v 1 * h0)).resolve_right hn
  set T' : ℂ ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (LinearEquiv.ofInjectiveOfFinrankEq (T : ℂ →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) hTi
      (by simp [Complex.finrank_real_complex])).toContinuousLinearEquiv
  have hTT : (T' : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 2)) = T := by ext z; rfl
  have hre : ∀ᶠ z in 𝓝 (0 : ℂ), s + z.re ∈ W₀ :=
    (show ContinuousAt (fun z : ℂ => s + z.re) 0 by fun_prop).eventually_mem
      (hW₀.mem_nhds (by simpa using hsW₀))
  have hGsm : ∀ z : ℂ, s + z.re ∈ W₀ → ContDiffAt ℝ ∞ G z := fun z hz => by
    refine ContDiffAt.add ?_ ((Complex.imCLM.contDiff.smul contDiff_const).contDiffAt)
    exact ContDiffAt.comp (g := e ∘ D.curve i) (f := fun w : ℂ => s + w.re) z (hcs _ hz)
      (contDiff_const.add Complex.reCLM.contDiff).contDiffAt
  have hG0 : ContDiffAt ℝ ∞ G 0 := hGsm 0 (by simpa using hsW₀)
  have hGx : G 0 = e x := by simp [G, x]
  have hint : _root_.interior e.target ∈ 𝓝 (G 0) := hGx ▸ isOpen_interior.mem_nhds
    ((𝓡∂ 2).isInteriorPoint_iff.1 (D.isTransverse.isInteriorPoint hs))
  set P := hG0.toOpenPartialHomeomorph G (hTT ▸ hGd) (by simp)
  have hfd : ∀ᶠ z in 𝓝 (0 : ℂ), Injective (fderiv ℝ G z) := by
    have h1 : ContinuousAt (fderiv ℝ G) 0 := (hG0.fderiv_right (m := 0) (by simp)).continuousAt
    filter_upwards [h1.eventually_mem (ContinuousLinearEquiv.isOpen.mem_nhds
      (show fderiv ℝ G 0 ∈ range ((↑) : (ℂ ≃L[ℝ] EuclideanSpace ℝ (Fin 2)) → _) from
        ⟨T', hTT.trans hGd.fderiv.symm⟩))] with z hz
    obtain ⟨L, hL⟩ := hz
    rw [← hL]
    exact L.injective
  have hev : ∀ᶠ z in 𝓝 (0 : ℂ), z ∈ P.source ∧ s + z.re ∈ W₀ ∧ G z ∈ _root_.interior e.target ∧
      Injective (fderiv ℝ G z) :=
    (P.open_source.eventually_mem (hG0.mem_toOpenPartialHomeomorph_source _ _)).and
      (hre.and ((hG0.continuousAt.eventually_mem hint).and hfd))
  obtain ⟨r₀, hr₀, hball⟩ := Metric.eventually_nhds_iff_ball.1 hev
  obtain ⟨r₁, hr₁, hr₁sub⟩ := Metric.isOpen_iff.1 (isOpen_innerDomain (D.isArc i)) s hs
  set η := min r₀ r₁
  have hη : 0 < η := lt_min hr₀ hr₁
  set K := D.curve i '' (Icc (0 : ℝ) 1 ∩ {t | ∀ k : ℤ, η ≤ |t + k - s|})
  have hK : IsClosed K := by
    refine ((isCompact_Icc.inter_right ?_).image_of_continuousOn
      ((D.isTransverse.continuousOn i).mono (inter_subset_left.trans
        (D.Icc_subset_paramDomain i)))).isClosed
    rw [show {t : ℝ | ∀ k : ℤ, η ≤ |t + k - s|} = ⋂ k : ℤ, {t | η ≤ |t + k - s|} by ext; simp]
    exact isClosed_iInter fun k => isClosed_le continuous_const (by fun_prop)
  have hxK : x ∉ K := by
    rintro ⟨t, ⟨ht, htk⟩, e'⟩
    obtain ⟨k, rfl⟩ := honce t (D.Icc_subset_paramDomain i ht) e'
    have := htk (-k)
    simp at this
    linarith
  have hgood : ∀ᶠ z in 𝓝 (0 : ℂ), e.symm (G z) ∈ U \ K := by
    have hc : ContinuousAt (fun z => e.symm (G z)) 0 :=
      ContinuousAt.comp (hGx ▸ continuousAt_extChartAt_symm x) hG0.continuousAt
    refine hc.eventually_mem ?_
    rw [hGx, extChartAt_to_inv]
    exact inter_mem hU (hK.isOpen_compl.mem_nhds hxK)
  obtain ⟨r₂, hr₂, hball₂⟩ := Metric.eventually_nhds_iff_ball.1 hgood
  set ε := min η r₂
  have hε : 0 < ε := lt_min hη hr₂
  set χ := OpenPartialHomeomorph.univBall (0 : ℂ) ε with hχ
  have hχs : ContDiff ℝ ∞ χ := OpenPartialHomeomorph.contDiff_univBall
  have hχm : ∀ z, χ z ∈ ball (0 : ℂ) ε := fun z => by
    rw [← OpenPartialHomeomorph.univBall_target (0 : ℂ) hε]
    exact χ.map_source (by simp [hχ])
  have hχr : ∀ z, ∃ c > (0 : ℝ), χ z = c • z := fun z => by
    refine ⟨ε * (√(1 + ‖z‖ ^ 2))⁻¹, by positivity, ?_⟩
    rw [hχ, OpenPartialHomeomorph.univBall, dif_pos hε]
    change ε • ((√(1 + ‖z‖ ^ 2))⁻¹ • z) + 0 = _
    rw [add_zero, smul_smul]
  have hχd : ∀ z, Injective (fderiv ℝ χ z) := fun z => by
    have hd : DifferentiableAt ℝ χ.symm (χ z) :=
      ((OpenPartialHomeomorph.contDiffOn_univBall_symm (n := ⊤)).contDiffAt
        (isOpen_ball.mem_nhds (hχm z))).differentiableAt (by simp)
    have h1 : (χ.symm ∘ χ) =ᶠ[𝓝 z] id :=
      .of_forall fun y => χ.left_inv (by simp [hχ])
    have h2 := h1.fderiv_eq (𝕜 := ℝ)
    rw [fderiv_comp z hd (hχs.differentiable (by simp) z), fderiv_id] at h2
    intro a b hab
    have := congrArg (fderiv ℝ χ.symm (χ z)) hab
    simpa [← ContinuousLinearMap.comp_apply, h2] using this
  have hb : ∀ z, χ z ∈ P.source ∧ s + (χ z).re ∈ W₀ ∧ G (χ z) ∈ _root_.interior e.target ∧
      Injective (fderiv ℝ G (χ z)) := fun z =>
    hball _ (ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _)) (hχm z))
  have hb₂ : ∀ z, e.symm (G (χ z)) ∈ U \ K := fun z =>
    hball₂ _ (ball_subset_ball (min_le_right _ _) (hχm z))
  have hGχ : ∀ z, ContDiffAt ℝ ∞ (G ∘ χ) z := fun z =>
    (hGsm _ (hb z).2.1).comp z hχs.contDiffAt
  set g : ℂ → S.carrier := fun z => e.symm (G (χ z))
  have hgs : ∀ z, ContMDiffAt 𝓘(ℝ, ℂ) (𝓡∂ 2) ∞ g z := fun z =>
    (((contMDiffOn_extChartAt_symm x).mono interior_subset).contMDiffAt
      (isOpen_interior.mem_nhds (hb z).2.2.1)).comp z (hGχ z).contMDiffAt
  have hgsrc : ∀ z, g z ∈ e.source := fun z => e.map_target (interior_subset (hb z).2.2.1)
  have heg : ∀ z, e (g z) = G (χ z) := fun z => e.right_inv (interior_subset (hb z).2.2.1)
  refine ⟨g, ⟨fun z => hgs z, fun a b h => ?_, fun z => ?_⟩, ?_, ?_, fun z => ?_⟩
  · exact χ.injOn (by simp [hχ]) (by simp [hχ]) (P.injOn (hb a).1 (hb b).1
      (show G (χ a) = G (χ b) by rw [← heg, ← heg, h]))
  · intro a b hab
    have hed : MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) e (g z) :=
      (contMDiffAt_extChartAt' (by simpa [e, extChartAt_source] using hgsrc z) :
        ContMDiffAt _ _ ∞ e (g z)).mdifferentiableAt (by simp)
    have h1 : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (e ∘ g) z =
        fderiv ℝ (G ∘ χ) z := by
      rw [mfderiv_eq_fderiv]; congr 1; exact funext heg
    rw [mfderiv_comp z hed ((hgs z).mdifferentiableAt (by simp))] at h1
    have h2 : fderiv ℝ (G ∘ χ) z a = fderiv ℝ (G ∘ χ) z b := by
      rw [← h1]
      exact congrArg (mfderiv (𝓡∂ 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) e (g z)) hab
    rw [fderiv_comp z ((hGsm _ (hb z).2.1).differentiableAt (by simp))
      (hχs.differentiable (by simp) z)] at h2
    exact hχd z ((hb z).2.2.2 h2)
  · show e.symm (G (χ 0)) = x
    rw [hχ, OpenPartialHomeomorph.univBall_apply_zero, hGx, extChartAt_to_inv]
  · exact range_subset_iff.2 fun z => (hb₂ z).1
  · obtain ⟨c, hc, hcz⟩ := hχr z
    have him : (χ z).im = c * z.im := by simp [hcz]
    constructor
    · rintro ⟨t', ht', htg⟩
      obtain ⟨t, ht, htc⟩ : ∃ t ∈ Icc (0 : ℝ) 1, D.curve i t = g z := by
        cases hA : D.isArc i
        · obtain ⟨u, hu, he'⟩ :=
            ((D.isTransverse.periodic hA).image_Icc one_pos 0).symm.subset ⟨t', rfl⟩
          exact ⟨u, by simpa using hu, he'.trans htg⟩
        · exact ⟨t', by simpa [hA, paramDomain] using ht', htg⟩
      obtain ⟨k, hk⟩ : ∃ k : ℤ, |t + k - s| < η := by
        by_contra! hall
        exact (hb₂ z).2 ⟨t, ⟨ht, hall⟩, htc⟩
      have hck : D.curve i (t + k) = D.curve i t := by
        cases hA : D.isArc i
        · simpa using (D.isTransverse.periodic hA).int_mul k t
        · have hm := hr₁sub (show t + k ∈ ball s r₁ by
            rw [mem_ball, Real.dist_eq]; exact hk.trans_le (min_le_right _ _))
          rw [hA] at hm
          have h1 : (k : ℝ) < ((1 : ℤ) : ℝ) := by push_cast; linarith [hm.2, ht.1]
          have h2 : (((-1) : ℤ) : ℝ) < k := by push_cast; linarith [hm.1, ht.2]
          rw [Int.cast_lt] at h1 h2
          obtain rfl : k = 0 := by omega
          simp
      have hab : ((t + k - s : ℝ) : ℂ) ∈ ball (0 : ℂ) r₀ := by
        rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]
        exact hk.trans_le (min_le_left _ _)
      have hG : G ((t + k - s : ℝ) : ℂ) = G (χ z) := by
        rw [← heg z, ← htc, ← hck]
        simp [G]
      have hzr : ((t + k - s : ℝ) : ℂ) = χ z := P.injOn (hball _ hab).1 (hb z).1 hG
      have := congrArg Complex.im hzr
      simp [him] at this
      exact this.resolve_left hc.ne'
    · intro hz
      have hG : G (χ z) = e (D.curve i (s + (χ z).re)) := by simp [G, him, hz]
      exact ⟨s + (χ z).re, innerDomain_subset _ (hb z).2.1.1, by
        show _ = e.symm (G (χ z)); rw [hG, e.left_inv (hb z).2.1.2]⟩

end CurveDiagram

end Canon.MarkedSurface

end
