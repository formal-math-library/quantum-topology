import Canon.Other.Proofs.Lemmas.Manifold.CompactSupportFlow
import Canon.Other.Proofs.Lemmas.Manifold.GradientLikeExistence
import Canon.Other.Proofs.Lemmas.Manifold.InverseFunction
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.CompactIsotopy
import Canon.Other.Proofs.Lemmas.Skein.RibbonGraph.Motion
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
# Shrinking the coupons of a ribbon graph

A vector field given along finitely many disjoint compact pieces of immersed parameter spaces
extends to a field with compact support in any open set containing their images. Its flow moves
the points of the pieces along the integral curves of the given fields. So the coupons of a ribbon
graph are shrunk about their centres by an isotopy of the manifold supported near them.
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology

namespace Canon.Skein

variable {n : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M] [T2Space M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- Near a point of an open set the identity extends to a smooth map of the space into the set. -/
lemma exists_contDiff_retraction {O : Set F} (hO : IsOpen O) {p : F} (hp : p ∈ O) :
    ∃ r : F → F, ContDiff ℝ ∞ r ∧ (∀ q, r q ∈ O) ∧ ∀ᶠ q in 𝓝 p, r q = q := by
  obtain ⟨R, hR, hRO⟩ := Metric.isOpen_iff.1 hO p hp
  let χ : ContDiffBump p := ⟨R / 4, R / 2, by positivity, by linarith⟩
  refine ⟨fun q => p + χ q • (q - p),
    contDiff_const.add (χ.contDiff.smul (contDiff_id.sub contDiff_const)), fun q => hRO ?_, ?_⟩
  · rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg χ.nonneg]
    rcases lt_or_ge (dist q p) (R / 2) with h | h
    · rw [dist_eq_norm] at h
      nlinarith [χ.le_one (x := q), χ.nonneg (x := q), norm_nonneg (q - p)]
    · rw [χ.zero_of_le_dist h, zero_mul]
      exact hR
  · exact χ.eventuallyEq_one.mono fun q hq => by simp [hq]

omit [T2Space M] in
/-- Near a point where a map is immersed, a field along the map is the restriction of a field. -/
lemma exists_localField {f : F → M} (hf : ContMDiff 𝓘(ℝ, F) (𝓡 n) ∞ f) {p : F}
    (himm : Injective (mfderiv 𝓘(ℝ, F) (𝓡 n) f p)) {X : F → F} (hX : ContDiff ℝ ∞ X) :
    ∃ (W : Set M) (V : (x : M) → TangentSpace (𝓡 n) x), IsOpen W ∧ f p ∈ W ∧
      ContMDiffOn (𝓡 n) (𝓡 n).tangent ∞ (fun x => (⟨x, V x⟩ : TangentBundle (𝓡 n) M)) W ∧
      ∀ᶠ q in 𝓝 p, V (f q) = mfderiv 𝓘(ℝ, F) (𝓡 n) f q (X q) := by
  classical
  set φ := chartAt (EuclideanSpace ℝ (Fin n)) (f p)
  have hφ : φ ∈ IsManifold.maximalAtlas (𝓡 n) ∞ M := IsManifold.chart_mem_maximalAtlas _
  set h : F → EuclideanSpace ℝ (Fin n) := φ ∘ f
  set D : Set F := f ⁻¹' φ.source
  have hD : IsOpen D := φ.open_source.preimage hf.continuous
  have hpD : p ∈ D := mem_chart_source _ _
  have hh : ContDiffOn ℝ ∞ h D :=
    contMDiffOn_iff_contDiffOn.1 ((contMDiffOn_of_mem_maximalAtlas hφ).comp hf.contMDiffOn
      fun q hq => hq)
  have hder : ∀ q ∈ D, ∀ w, fderiv ℝ h q w =
      mfderiv (𝓡 n) (𝓡 n) φ (f q) (mfderiv 𝓘(ℝ, F) (𝓡 n) f q w) := fun q hq w => by
    rw [← mfderiv_eq_fderiv, mfderiv_comp q
      ((contMDiffAt_of_mem_maximalAtlas hφ hq).mdifferentiableAt (by simp))
      (hf.mdifferentiable (by simp) q)]
    rfl
  have hmd : φ.MDifferentiable (𝓡 n) (𝓡 n) :=
    ⟨(contMDiffOn_of_mem_maximalAtlas hφ).mdifferentiableOn (by simp),
      (contMDiffOn_symm_of_mem_maximalAtlas hφ).mdifferentiableOn (by simp)⟩
  have hinj : Injective (fderiv ℝ h p) := fun v w e => by
    rw [hder p hpD, hder p hpD] at e
    exact himm ((hmd.mfderiv_injective hpD) e)
  obtain ⟨π, hπ⟩ := (fderiv ℝ h p).toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 hinj)
  set πc : EuclideanSpace ℝ (Fin n) →L[ℝ] F := LinearMap.toContinuousLinearMap π
  have hg : ContDiffAt ℝ ∞ (πc ∘ h) p :=
    πc.contDiff.contDiffAt.comp p (hh.contDiffAt (hD.mem_nhds hpD))
  have hgd : HasFDerivAt (πc ∘ h) ((ContinuousLinearEquiv.refl ℝ F : F →L[ℝ] F)) p := by
    have := πc.hasFDerivAt.comp p
      ((hh.contDiffAt (hD.mem_nhds hpD)).differentiableAt (by simp)).hasFDerivAt
    refine this.congr_fderiv (ContinuousLinearMap.ext fun w => ?_)
    exact LinearMap.congr_fun hπ w
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  set g := πc ∘ h
  have hgD : ContDiffOn ℝ ∞ g D := πc.contDiff.comp_contDiffOn hh
  obtain ⟨P₀, hP₀, hP₀o, hpP₀⟩ := _root_.eventually_nhds_iff.1
    (hg.hasStrictFDerivAt' hgd hn).eventually_left_inverse
  set B : Set F := {q ∈ D | IsUnit (fderiv ℝ g q)}
  have hB : IsOpen B :=
    ((hgD.continuousOn_fderiv_of_isOpen hD (by simp)).isOpen_inter_preimage hD Units.isOpen : _)
  have hpB : p ∈ B := ⟨hpD, by rw [hgd.fderiv]; exact isUnit_one⟩
  set P : Set F := P₀ ∩ B
  have hPo : IsOpen P := hP₀o.inter hB
  have hpP : p ∈ P := ⟨hpP₀, hpB⟩
  have hPinj : InjOn g P := fun q hq r hr e =>
    (hP₀ q hq.1).symm.trans ((congrArg _ e).trans (hP₀ r hr.1))
  set σ := invFunOn g P
  have hinvat : ∀ q ∈ P, map g (𝓝 q) = 𝓝 (g q) ∧ ContDiffAt ℝ ∞ σ (g q) := fun q hq =>
    (map_nhds_and_contMDiffAt_invFunOn (I := 𝓘(ℝ, F)) (J := 𝓘(ℝ, F)) hPo
      ((hgD.mono fun r hr => hr.2.1).contMDiffOn) hPinj hq (by
        rw [mfderiv_eq_fderiv]
        exact (ContinuousLinearMap.isUnit_iff_bijective (f := fderiv ℝ g q)).1
          hq.2.2)).imp id fun h => h.contDiffAt
  set w : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun y =>
    fderiv ℝ h (σ (πc y)) (X (σ (πc y))) with hwdef
  set O : Set (EuclideanSpace ℝ (Fin n)) := πc ⁻¹' (g '' P)
  have hgP : IsOpen (g '' P) := isOpen_iff_mem_nhds.2 <| by
    rintro _ ⟨q, hq, rfl⟩
    rw [← (hinvat q hq).1]
    exact image_mem_map (hPo.mem_nhds hq)
  have hO : IsOpen O ∧ h p ∈ O := ⟨hgP.preimage πc.continuous, mem_image_of_mem g hpP⟩
  have hwO : ∀ y ∈ O, ContDiffAt ℝ ∞ w y := by
    rintro y ⟨q, hq, hqy⟩
    have hσq : σ (πc y) = q := hqy ▸ hPinj.leftInvOn_invFunOn hq
    have h1 : ContDiffAt ℝ ∞ (fun q => fderiv ℝ h q (X q)) q :=
      ((hh.fderiv_of_isOpen hD (m := ∞) le_rfl).contDiffAt (hD.mem_nhds hq.2.1)).clm_apply
        hX.contDiffAt
    have hc : ContDiffAt ℝ ∞ (fun y => σ (πc y)) y :=
      (hqy ▸ (hinvat q hq).2).comp y πc.contDiff.contDiffAt
    exact ContDiffAt.comp (g := fun q => fderiv ℝ h q (X q)) (f := fun y => σ (πc y)) y
      (hσq.symm ▸ h1) hc
  obtain ⟨χ, hχ⟩ : ∃ χ : ContDiffBump (h p), tsupport χ ⊆ O := by
    obtain ⟨r, hr, hrO⟩ := Metric.isOpen_iff.1 hO.1 (h p) hO.2
    exact ⟨⟨r / 4, r / 2, by positivity, by linarith⟩, by
      rw [ContDiffBump.tsupport_eq]
      exact (Metric.closedBall_subset_ball (by linarith)).trans hrO⟩
  have hglob : ContDiff ℝ ∞ fun y => χ y • w y := by
    refine contDiff_iff_contDiffAt.2 fun y => ?_
    by_cases hy : y ∈ tsupport χ
    · exact χ.contDiff.contDiffAt.smul (hwO y (hχ hy))
    · refine (contDiffAt_const (c := (0 : EuclideanSpace ℝ (Fin n)))).congr_of_eventuallyEq ?_
      filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds hy] with z hz
      simp [image_eq_zero_of_notMem_tsupport hz]
  obtain ⟨V, hV, hVd⟩ := exists_chartField hφ hglob
  refine ⟨φ.source, V, φ.open_source, mem_chart_source _ _, hV, ?_⟩
  have hone : ∀ᶠ q in 𝓝 p, χ (h q) = 1 :=
    ((hh.continuousOn.continuousAt (hD.mem_nhds hpD)).tendsto.eventually χ.eventuallyEq_one)
  filter_upwards [hPo.mem_nhds hpP, hone, hD.mem_nhds hpD] with q hq h1 hqD
  refine hmd.mfderiv_injective hqD ?_
  rw [← hder q hqD]
  refine ((hVd (f q) hqD).1).trans ?_
  show χ (h q) • fderiv ℝ h (σ (πc (h q))) (X (σ (πc (h q)))) = _
  rw [h1, one_smul, show σ (πc (h q)) = q from hPinj.leftInvOn_invFunOn hq]

/-- Fields along disjoint compact pieces of open sets of parameters, immersed by maps smooth
there, extend to a field on the manifold with compact support inside any open set containing the
images. -/
theorem exists_field_along [SigmaCompactSpace M] {ι : Type*} [Finite ι] {f : ι → F → M}
    {O : ι → Set F} (hO : ∀ i, IsOpen (O i))
    (hf : ∀ i, ContMDiffOn 𝓘(ℝ, F) (𝓡 n) ∞ (f i) (O i))
    {K : ι → Set F} (hK : ∀ i, IsCompact (K i)) (hKO : ∀ i, K i ⊆ O i)
    (himm : ∀ i, ∀ p ∈ K i, Injective (mfderiv 𝓘(ℝ, F) (𝓡 n) (f i) p))
    (hinj : InjOn (fun p : ι × F => f p.1 p.2) {p | p.2 ∈ K p.1}) {X : ι → F → F}
    (hX : ∀ i, ContDiff ℝ ∞ (X i)) {U : Set M} (hU : IsOpen U) (hfU : ∀ i, f i '' K i ⊆ U) :
    ∃ (v : (x : M) → TangentSpace (𝓡 n) x) (C : Set M),
      ContMDiff (𝓡 n) (𝓡 n).tangent ∞ (fun x => (⟨x, v x⟩ : TangentBundle (𝓡 n) M)) ∧
      IsCompact C ∧ C ⊆ U ∧
      (∀ x ∉ C, v x = 0) ∧
      ∀ i, ∀ p ∈ K i, v (f i p) = mfderiv 𝓘(ℝ, F) (𝓡 n) (f i) p (X i p) := by
  classical
  have : LocallyCompactSpace M :=
    ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin n)) M
  set S : Set M := ⋃ i, f i '' K i
  have hfc : ∀ i, ContinuousOn (f i) (K i) := fun i => (hf i).continuousOn.mono (hKO i)
  have hS : IsCompact S := isCompact_iUnion fun i => (hK i).image_of_continuousOn (hfc i)
  obtain ⟨C, hC, hSC, hCU⟩ := exists_compact_between hS hU (iUnion_subset hfU)
  let t : (x : M) → Set (TangentSpace (𝓡 n) x) := fun x =>
    {v | (x ∉ C → v = 0) ∧ ∀ i, ∀ p ∈ K i, ∀ e : f i p = x,
      v = e ▸ mfderiv 𝓘(ℝ, F) (𝓡 n) (f i) p (X i p)}
  have ht : ∀ x, Convex ℝ (t x) := fun x u hu v hv a b _ _ hab =>
    ⟨fun hx => by rw [hu.1 hx, hv.1 hx]; simp,
      fun i p hp e => by rw [hu.2 i p hp e, hv.2 i p hp e, ← add_smul, hab, one_smul]⟩
  obtain ⟨v, hv⟩ := exists_contMDiffSection_forall_mem_convex_of_local (𝓡 n) (n := ⊤)
    (TangentSpace (𝓡 n) : M → Type _) t ht fun x₀ => by
    by_cases h₀ : x₀ ∈ S
    · obtain ⟨i, p, hp, rfl⟩ := mem_iUnion.1 h₀
      obtain ⟨r, hr, hrO, hrp⟩ := exists_contDiff_retraction (hO i) (hKO i hp)
      have hg : ContMDiff 𝓘(ℝ, F) (𝓡 n) ∞ fun q => f i (r q) :=
        (hf i).comp_contMDiff hr.contMDiff hrO
      have hgf : (fun q => f i (r q)) =ᶠ[𝓝 p] f i := hrp.mono fun q hq => congrArg (f i) hq
      obtain ⟨W, V, hW, hpW, hV, hev⟩ :=
        exists_localField hg (p := p) (by rw [hgf.mfderiv_eq]; exact himm i p hp) (hX i)
      replace hpW : f i p ∈ W := hgf.self_of_nhds (x := p) ▸ hpW
      have hev' : ∀ᶠ q in 𝓝 p, V (f i q) = mfderiv 𝓘(ℝ, F) (𝓡 n) (f i) q (X i q) := by
        filter_upwards [hev, hgf.eventuallyEq_nhds] with q h1 h2
        rw [h2.mfderiv_eq] at h1
        exact (congrArg V (show f i (r q) = f i q from h2.self_of_nhds)).symm ▸ h1
      obtain ⟨P, hPv, hP, hpP⟩ := _root_.eventually_nhds_iff.1 hev'
      set R : Set M := (⋃ j ∈ ({i}ᶜ : Set ι), f j '' K j) ∪ f i '' (K i \ P)
      have hR : IsClosed R := ((toFinite _).isClosed_biUnion fun j _ =>
        ((hK j).image_of_continuousOn (hfc j)).isClosed).union
          (((hK i).diff hP).image_of_continuousOn ((hfc i).mono sdiff_subset)).isClosed
      have hpR : f i p ∉ R := by
        rintro (h | ⟨q, ⟨hq, hqP⟩, e⟩)
        · obtain ⟨j, hj, q, hq, e⟩ := mem_iUnion₂.1 h
          exact hj (congrArg Prod.fst (hinj (x₁ := (j, q)) hq (x₂ := (i, p)) hp e))
        · have hqp : q = p := congrArg Prod.snd (hinj (x₁ := (i, q)) hq (x₂ := (i, p)) hp e)
          exact hqP (hqp.symm ▸ hpP)
      refine ⟨W ∩ Rᶜ ∩ interior C, ((hW.inter hR.isOpen_compl).inter isOpen_interior).mem_nhds
        ⟨⟨hpW, hpR⟩, hSC (mem_iUnion.2 ⟨i, p, hp, rfl⟩)⟩, V,
        hV.mono fun _ hy => hy.1.1, fun y hy => ⟨fun h => absurd (interior_subset hy.2) h, ?_⟩⟩
      rintro j q hq rfl
      have hji : j = i := by_contra fun h =>
        hy.1.2 (.inl (mem_iUnion₂.2 ⟨j, h, q, hq, rfl⟩))
      subst hji
      have hqP : q ∈ P := by_contra fun h => hy.1.2 (.inr ⟨q, ⟨hq, h⟩, rfl⟩)
      exact hPv q hqP
    · refine ⟨Sᶜ, hS.isClosed.isOpen_compl.mem_nhds h₀, fun _ => 0,
        (Bundle.contMDiff_zeroSection ℝ _).contMDiffOn, fun y hy => ⟨fun _ => rfl, ?_⟩⟩
      exact fun i q hq e => absurd (show y ∈ S from mem_iUnion.2 ⟨i, q, hq, e⟩) hy
  exact ⟨fun x => v x, C, v.contMDiff, hC, hCU, fun x => (hv x).1,
    fun i p hp => (hv (f i p)).2 i p hp rfl⟩

/-- An isotopy supported near disjoint compact convex pieces with nonempty interior moves their
points along the lines towards chosen points inside, by a given factor. -/
theorem exists_shrink_pieces [SigmaCompactSpace M] [BoundarylessManifold (𝓡 n) M]
    {ι : Type*} [Finite ι]
    {f : ι → F → M} (hf : ∀ i, ContMDiff 𝓘(ℝ, F) (𝓡 n) ∞ (f i)) {K : ι → Set F}
    (hK : ∀ i, IsCompact (K i)) (hconv : ∀ i, Convex ℝ (K i)) {c : ι → F}
    (hc : ∀ i, c i ∈ interior (K i))
    (himm : ∀ i, ∀ p ∈ K i, Injective (mfderiv 𝓘(ℝ, F) (𝓡 n) (f i) p))
    (hinj : InjOn (fun p : ι × F => f p.1 p.2) {p | p.2 ∈ K p.1})
    {U : Set M} (hU : IsOpen U) (hfU : ∀ i, f i '' K i ⊆ U) {μ : ℝ} (hμ : 0 < μ) (hμ1 : μ ≤ 1) :
    ∃ h, IsIsotopicToIdIn (𝓡 n) U h ∧
      ∀ i, ∀ p ∈ K i, h (f i p) = f i (c i + μ • (p - c i)) := by
  obtain ⟨v, C, hv, hC, hCU, hv0, hvd⟩ := exists_field_along (fun _ => isOpen_univ)
    (fun i => (hf i).contMDiffOn) hK (fun i => subset_univ (K i)) himm hinj
    (X := fun i p => c i - p) (fun i => contDiff_const.sub contDiff_id) hU hfU
  obtain ⟨Φ, hΦ0, hadd, hΦ, -⟩ := exists_flow_of_eq_zero hv hC hv0
  have hΦs := contMDiff_flow_of_eq_zero hv hΦ0 hΦ hC hv0
  set T : ℝ := -Real.log μ
  have hT : 0 ≤ T := neg_nonneg.2 (Real.log_nonpos hμ.le hμ1)
  have hv1 : ContMDiff (𝓡 n) (𝓡 n).tangent 1 (fun x => (⟨x, v x⟩ : TangentBundle (𝓡 n) M)) :=
    hv.of_le (by simp)
  have hsm : ∀ t, ContMDiff (𝓡 n) (𝓡 n) ∞ (Φ t) := fun t =>
    hΦs.comp (contMDiff_const.prodMk contMDiff_id)
  have hinv : ∀ t x, Φ (-t) (Φ t x) = x := fun t x => by rw [← hadd, neg_add_cancel, hΦ0]
  have hinv' : ∀ t x, Φ t (Φ (-t) x) = x := fun t x => by rw [← hadd, add_neg_cancel, hΦ0]
  let Ψ : ℝ → (M ≃ₘ⟮𝓡 n, 𝓡 n⟯ M) := fun t =>
    { toFun := Φ (T * t)
      invFun := Φ (-(T * t))
      left_inv := hinv _
      right_inv := hinv' _
      contMDiff_toFun := hsm _
      contMDiff_invFun := hsm _ }
  have hlin : ContMDiff (𝓘(ℝ).prod (𝓡 n)) 𝓘(ℝ) ∞ fun p : ℝ × M => T * p.1 :=
    (contDiff_const.mul contDiff_id).contMDiff.comp contMDiff_fst
  have hfix : ∀ x ∉ C, ∀ t, Φ t x = x := fun x hx t => by
    have hk : IsMIntegralCurve (fun _ : ℝ => x) v := isMIntegralCurve_const (hv0 x hx)
    exact congrFun (isMIntegralCurve_Ioo_eq_of_contMDiff_boundaryless (t₀ := (0 : ℝ)) hv1 (hΦ x) hk
      (hΦ0 x)) t
  refine ⟨Φ T, ⟨Ψ, hΦs.comp (hlin.prodMk contMDiff_snd),
    hΦs.comp ((hlin.neg).prodMk contMDiff_snd), fun x => ?_, ?_, C, hC, hCU,
    fun t x hx => hfix x hx _⟩, ?_⟩
  · show Φ (T * 0) x = x
    rw [mul_zero, hΦ0]
  · show Φ (T * 1) = Φ T
    rw [mul_one]
  intro i p hp
  set γ : F → ℝ → F := fun p t => c i + Real.exp (-t) • (p - c i)
  have hTμ : Real.exp (-T) = μ := by simp [T, Real.exp_log hμ]
  suffices hkey : ∀ q ∈ interior (K i), Φ T (f i q) = f i (γ q T) by
    have hcl : p ∈ closure (interior (K i)) := by
      rw [(hconv i).closure_interior_eq_closure_of_nonempty_interior ⟨_, hc i⟩]
      exact subset_closure hp
    have hγ : Continuous fun q => f i (γ q T) := (hf i).continuous.comp (by fun_prop)
    have h2 : Set.EqOn (fun q => Φ T (f i q)) (fun q => f i (γ q T)) (closure (interior (K i))) :=
      Set.EqOn.closure (fun q hq => hkey q hq) ((hsm T).continuous.comp (hf i).continuous) hγ
    simpa [γ, hTμ] using h2 hcl
  intro q hq
  have hγc : Continuous (γ q) := by fun_prop
  have hγmem : ∀ᶠ t in 𝓝 (0 : ℝ), γ q t ∈ interior (K i) := by
    refine hγc.continuousAt.eventually_mem (isOpen_interior.mem_nhds ?_)
    simpa [γ] using hq
  obtain ⟨δ, hδ, hδmem⟩ := Metric.eventually_nhds_iff.1 hγmem
  have hmem : ∀ t ∈ Ioo (-δ) (T + 1), γ q t ∈ interior (K i) := fun t ht => by
    rcases lt_or_ge t 0 with hneg | hpos
    · exact hδmem (by rw [Real.dist_eq, sub_zero, abs_of_neg hneg]; linarith [ht.1])
    · have hle : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
      exact (hconv i).interior.add_smul_sub_mem (hc i) hq ⟨(Real.exp_pos _).le, hle⟩
  have hcurve : IsMIntegralCurveOn (f i ∘ γ q) v (Ioo (-δ) (T + 1)) := fun t ht => by
    have hd : HasDerivAt (γ q) (c i - γ q t) t := by
      have := (((hasDerivAt_id' t).neg.exp).smul_const (q - c i)).const_add (c i)
      refine this.congr_deriv ?_
      simp only [γ]
      module
    have h := (((hf i).mdifferentiableAt (by simp)).hasMFDerivAt.comp t
      hd.hasFDerivAt.hasMFDerivAt).hasMFDerivWithinAt (s := Ioo (-δ) (T + 1))
    refine h.congr_mfderiv (ContinuousLinearMap.ext fun (s : ℝ) => ?_)
    show mfderiv 𝓘(ℝ, F) (𝓡 n) (f i) (γ q t) (s • (c i - γ q t)) = s • v (f i (γ q t))
    rw [hvd i _ (interior_subset (hmem t ht))]
    exact map_smul _ _ _
  have := isMIntegralCurveOn_Ioo_eqOn_of_contMDiff_boundaryless (t₀ := (0 : ℝ))
    ⟨by linarith, by linarith⟩ hv1 ((hΦ (f i q)).isMIntegralCurveOn _) hcurve
    (by simp [hΦ0, γ]) (show T ∈ Ioo (-δ) (T + 1) from ⟨by linarith, by linarith⟩)
  exact this

variable {κ : Type*} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type*}

/-- The coupons of a ribbon graph are shrunk about their centres by an isotopy supported near
them. -/
theorem exists_shrink_coupons [SigmaCompactSpace M] [BoundarylessManifold (𝓡 n) M]
    (T : EmbeddedRibbonGraph κ Coupon (𝓡 n) M) {U : Set M} (hU : IsOpen U)
    (hT : ∀ c, T.coupon c '' Icc (0 : ℝ × ℝ) 1 ⊆ U) {μ : ℝ} (hμ : 0 < μ) (hμ1 : μ ≤ 1) :
    ∃ h, IsIsotopicToIdIn (𝓡 n) U h ∧ ∀ c, ∀ p ∈ Icc (0 : ℝ × ℝ) 1,
      h (T.coupon c p) = T.coupon c ((1 / 2, 1 / 2) + μ • (p - (1 / 2, 1 / 2))) := by
  refine exists_shrink_pieces (f := T.coupon) T.smooth_coupon (K := fun _ => Icc 0 1)
    (fun _ => isCompact_Icc) (fun _ => Icc_prod_eq (0 : ℝ × ℝ) 1 ▸
      (convex_Icc _ _).prod (convex_Icc _ _)) (fun _ => ?_)
    T.immersed_coupon T.injOn_coupon hU hT hμ hμ1
  refine mem_interior_iff_mem_nhds.2 ?_
  rw [Icc_prod_eq]
  exact prod_mem_nhds (Icc_mem_nhds (by norm_num) (by norm_num))
    (Icc_mem_nhds (by norm_num) (by norm_num))

end Canon.Skein
