import Canon.Other.Proofs.Lemmas.Skein.Diagram.Bands
import Canon.Other.Proofs.Lemmas.Skein.DiagramIsotopy
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ApproximatesLinearOn
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Isotopy extension for disjoint curves of a surface

A smooth family of disjoint simple closed curves on an oriented surface without boundary is
carried along by homeomorphisms of the surface that are the identity outside a compact set. For a
nearby parameter the homeomorphism is supported in bands around the curves, where it adds to the
coordinates a small displacement that is cut off across the band.
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Set Function Module Filter

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F]
  [ChartedSpace H F] [IsManifold I ∞ F]

omit [IsManifold I ∞ F] in
/-- A map of the plane into a surface has a smooth inverse near a point where its differential
is injective. -/
theorem exists_smooth_inverse_near (hE : finrank ℝ E = 2) {e : ℝ × ℝ → F}
    (he : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ e) {p : ℝ × ℝ}
    (hp : Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) I e p)) :
    ∃ g : F → ℝ × ℝ, ContMDiffAt I 𝓘(ℝ, ℝ × ℝ) ∞ g (e p) ∧ g (e p) = p ∧
      ∀ᶠ y in 𝓝 (e p), e (g y) = y := by
  set φ := extChartAt I (e p)
  have hf : ContDiffAt ℝ ∞ (φ ∘ e) p :=
    ((contMDiffAt_extChartAt (n := ∞) (x := e p)).comp p (he p)).contDiffAt
  have hd : mfderiv 𝓘(ℝ, ℝ × ℝ) I e p = fderiv ℝ (φ ∘ e) p := by
    rw [((he p).mdifferentiableAt (by simp)).mfderiv]
    simp [writtenInExtChartAt, φ]
    rfl
  rw [hd] at hp
  let L : (ℝ × ℝ) ≃L[ℝ] E := (LinearEquiv.ofBijective (fderiv ℝ (φ ∘ e) p).toLinearMap
    ⟨hp, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := (fderiv ℝ (φ ∘ e) p).toLinearMap)
      (by rw [finrank_prod, finrank_self, hE])).1 hp⟩).toContinuousLinearEquiv
  have hL : HasFDerivAt (φ ∘ e) (L : (ℝ × ℝ) →L[ℝ] E) p :=
    (hf.differentiableAt (by simp)).hasFDerivAt
  set P := hf.toOpenPartialHomeomorph (φ ∘ e) hL (by simp)
  have hPs := hf.to_localInverse hL (by simp)
  have hgp : P.symm (φ (e p)) = p := hf.localInverse_apply_image hL (by simp)
  have hg : ContMDiffAt I 𝓘(ℝ, ℝ × ℝ) ∞ (P.symm ∘ φ) (e p) :=
    ContMDiffAt.comp (e p) hPs.contMDiffAt contMDiffAt_extChartAt
  refine ⟨P.symm ∘ φ, hg, hgp, ?_⟩
  have h1 : ∀ᶠ y in 𝓝 (e p), φ y ∈ P.target :=
    (contMDiffAt_extChartAt (n := ∞)).continuousAt
      (P.open_target.mem_nhds (hf.image_mem_toOpenPartialHomeomorph_target hL (by simp)))
  have h2 : ∀ᶠ y in 𝓝 (e p), e (P.symm (φ y)) ∈ φ.source :=
    (he.continuous.continuousAt.comp hg.continuousAt).tendsto.eventually_mem
      (by rw [comp_apply, comp_apply, hgp]; exact extChartAt_source_mem_nhds (e p))
  filter_upwards [extChartAt_source_mem_nhds (I := I) (e p), h1, h2] with y hy hy1 hy2
  exact φ.injOn hy2 hy (P.right_inv hy1)

omit [FiniteDimensional ℝ E] [IsManifold I ∞ F] in
/-- Two points of a band with the same image whose first coordinates differ by less than one are
equal. -/
lemma IsSmoothBand.eq_of_abs_sub_lt {e : ℝ × ℝ → F} {δ : ℝ} (h : IsSmoothBand I e δ)
    {p q : ℝ × ℝ} (hp : |p.2| ≤ δ) (hq : |q.2| ≤ δ) (hpq : e p = e q) (hd : |q.1 - p.1| < 1) :
    p = q := by
  obtain ⟨h2, k, hk⟩ := h.injective p.1 q.1 p.2 q.2 hp hq hpq
  refine Prod.ext ?_ h2
  rw [hk, add_sub_cancel_left, ← Int.cast_abs] at hd
  have : |k| < 1 := by exact_mod_cast hd
  rw [hk, Int.abs_lt_one_iff.1 this, Int.cast_zero, add_zero]

omit [IsManifold I ∞ F] in
/-- A family of curves that starts in the middle of a band has smooth coordinates in the band. -/
theorem IsSmoothBand.exists_lift (hE : finrank ℝ E = 2) {e : ℝ × ℝ → F} {δ : ℝ}
    (h : IsSmoothBand I e δ) {Φ : ℝ × ℝ → F} (hΦ : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ Φ)
    (hper : ∀ u t, Φ (u, t + 1) = Φ (u, t)) {u₀ : ℝ} (hmid : ∀ t, Φ (u₀, t) = e (t, 0)) :
    ∃ (U : Set ℝ) (l : ℝ × ℝ → ℝ × ℝ), IsOpen U ∧ u₀ ∈ U ∧ ContDiffOn ℝ ∞ l (U ×ˢ univ) ∧
      (∀ u ∈ U, ∀ t, |(l (u, t)).2| < δ ∧ e (l (u, t)) = Φ (u, t) ∧
        l (u, t + 1) = l (u, t) + (1, 0)) ∧ ∀ t, l (u₀, t) = (t, 0) := by
  classical
  have hδ := h.width_pos
  let Good : ℝ × ℝ → ℝ × ℝ → Prop := fun z q => |q.2| < δ ∧ |q.1 - z.2| < 1 / 2 ∧ e q = Φ z
  have huniq : ∀ z q q', Good z q → Good z q' → q = q' := fun z q q' hq hq' =>
    h.eq_of_abs_sub_lt hq.1.le hq'.1.le (hq.2.2.trans hq'.2.2.symm)
      (by
          have a := abs_lt.1 hq.2.1
          have b := abs_lt.1 hq'.2.1
          rw [abs_lt]
          constructor <;> linarith)
  have hgood : ∀ z q, Good z q → ∃ g : ℝ × ℝ → ℝ × ℝ, ContDiffAt ℝ ∞ g z ∧
      ∀ᶠ z' in 𝓝 z, Good z' (g z') := by
    rintro z q ⟨h2, h1, he⟩
    obtain ⟨g, hg, hgp, hev⟩ := exists_smooth_inverse_near hE h.smooth (h.immersion q.1 q.2 h2.le)
    rw [show ((q.1, q.2) : ℝ × ℝ) = q from rfl, he] at hg hgp hev
    refine ⟨g ∘ Φ, (hg.comp z (hΦ z)).contDiffAt, ?_⟩
    have hc : ContinuousAt (g ∘ Φ) z := hg.continuousAt.comp hΦ.continuous.continuousAt
    have ha : ∀ᶠ z' in 𝓝 z, |(g (Φ z')).2| < δ :=
      (hc.snd.abs).eventually_lt continuousAt_const (by show |(g (Φ z)).2| < δ; rw [hgp]; exact h2)
    have hb : ∀ᶠ z' in 𝓝 z, |(g (Φ z')).1 - z'.2| < 1 / 2 :=
      ((hc.fst.sub continuousAt_snd).abs).eventually_lt continuousAt_const
        (by show |(g (Φ z)).1 - z.2| < 1 / 2; rw [hgp]; exact h1)
    filter_upwards [ha, hb, hΦ.continuous.continuousAt.tendsto.eventually hev] with z' a b c
    exact ⟨a, b, c⟩
  have hshift : ∀ u t q, Good (u, t) q → ∀ k : ℤ, Good (u, t + k) (q + ((k : ℝ), 0)) := by
    rintro u t q ⟨h2, h1, he⟩ k
    refine ⟨by simpa using h2, by simpa using h1, ?_⟩
    have e1 : Periodic (fun t => Φ (u, t)) 1 := hper u
    have a := (e1.int_mul k) t
    have b := (h.periodic q.2).int_mul k q.1
    simp only [mul_one] at a b
    rw [a, show q + ((k : ℝ), (0 : ℝ)) = (q.1 + k, q.2) from Prod.ext rfl (add_zero _), b]
    exact he
  have hstart : ∀ t, Good (u₀, t) (t, 0) := fun t =>
    ⟨by simpa using hδ, by simp, (hmid t).symm⟩
  have hex : ∀ᶠ u in 𝓝 u₀, ∀ t ∈ Icc (0 : ℝ) 1, ∃ q, Good (u, t) q := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun t _ => ?_
    obtain ⟨g, -, hg⟩ := hgood _ _ (hstart t)
    exact hg.mono fun z hz => ⟨g z, hz⟩
  obtain ⟨U, hU, hUo, hu₀⟩ := eventually_nhds_iff.1 hex
  have hUall : ∀ u ∈ U, ∀ t, ∃ q, Good (u, t) q := by
    intro u hu t
    obtain ⟨q, hq⟩ := hU u hu (Int.fract t) ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩
    refine ⟨q + ((⌊t⌋ : ℝ), 0), ?_⟩
    have := hshift u _ q hq ⌊t⌋
    rwa [Int.fract_add_floor] at this
  let l : ℝ × ℝ → ℝ × ℝ := fun z => if hz : ∃ q, Good z q then hz.choose else 0
  have hl : ∀ z q, Good z q → l z = q := fun z q hq => by
    have hz : ∃ q, Good z q := ⟨q, hq⟩
    simp only [l, dif_pos hz]
    exact huniq z _ _ hz.choose_spec hq
  refine ⟨U, l, hUo, hu₀, fun z hz => ?_, fun u hu t => ?_, fun t => hl _ _ (hstart t)⟩
  · obtain ⟨q, hq⟩ := hUall z.1 hz.1 z.2
    obtain ⟨g, hg, hev⟩ := hgood _ _ hq
    exact (hg.congr_of_eventuallyEq (hev.mono fun z' hz' => hl z' _ hz')).contDiffWithinAt
  · obtain ⟨q, hq⟩ := hUall u hu t
    have h1 := hshift u t q hq 1
    rw [Int.cast_one] at h1
    rw [hl _ _ hq, hl _ _ h1]
    exact ⟨hq.1, hq.2.2, rfl⟩

variable [T2Space F]

omit [IsManifold I ∞ F] in
/-- The middle of a band is carried to a nearby curve of a family by a homeomorphism of the
surface supported in the band. -/
theorem IsSmoothBand.eventually_exists_homeomorph (hE : finrank ℝ E = 2) {e : ℝ × ℝ → F} {δ : ℝ}
    (h : IsSmoothBand I e δ) {Φ : ℝ × ℝ → F} (hΦ : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ Φ)
    (hper : ∀ u t, Φ (u, t + 1) = Φ (u, t)) {u₀ : ℝ} (hmid : ∀ t, Φ (u₀, t) = e (t, 0)) :
    ∀ᶠ u in 𝓝 u₀, (∀ t, ∃ p, |p.2| ≤ δ ∧ e p = Φ (u, t)) ∧ ∃ f : F ≃ₜ F,
      (∀ t, f (Φ (u₀, t)) = Φ (u, t)) ∧ ∀ y, (∀ p, |p.2| ≤ δ → e p ≠ y) → f y = y := by
  obtain ⟨U, l, hU, hu₀, hl, hprop, hl₀⟩ := h.exists_lift hE hΦ hper hmid
  have hδ := h.width_pos
  let χ : ContDiffBump (0 : ℝ) := ⟨δ / 4, δ / 2, by positivity, by linarith⟩
  let D : ℝ × ℝ × ℝ → ℝ × ℝ := fun z => χ z.2.2 • (l (z.1, z.2.1) - (z.2.1, 0))
  have hopen : IsOpen (U ×ˢ (univ : Set (ℝ × ℝ))) := hU.prod isOpen_univ
  have hD : ContDiffOn ℝ ∞ D (U ×ˢ univ) :=
    (χ.contDiff.comp (contDiff_snd.comp contDiff_snd)).contDiffOn.smul
      ((hl.comp ((contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)).contDiffOn)
        fun z hz => ⟨hz.1, trivial⟩).sub
        ((contDiff_fst.comp contDiff_snd).prodMk contDiff_const).contDiffOn)
  have hzero : ∀ u x, δ / 2 ≤ |(x : ℝ × ℝ).2| → D (u, x) = 0 := fun u x hx => by
    show χ x.2 • _ = _
    rw [χ.zero_of_le_dist (by rwa [Real.dist_eq, sub_zero]), zero_smul]
  have hDper : ∀ u ∈ U, ∀ x : ℝ × ℝ, D (u, x + (1, 0)) = D (u, x) := fun u hu x => by
    show χ (x + ((1 : ℝ), 0)).2 • _ = χ x.2 • _
    simp only [Prod.fst_add, Prod.snd_add, add_zero, (hprop u hu x.1).2.2]
    congr 1
    ext <;> simp
  have hd : ∀ u ∈ U, ∀ x, HasFDerivAt (fun y => D (u, y))
      ((fderiv ℝ D (u, x)).comp (ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ))) x := fun u hu x =>
    ((hD.differentiableOn (by simp)).differentiableAt
      (hopen.mem_nhds ⟨hu, trivial⟩)).hasFDerivAt.comp x
      ((hasFDerivAt_const u x).prodMk (hasFDerivAt_id x))
  have hev : ∀ᶠ u in 𝓝 u₀, ∀ x ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-δ) δ,
      ‖(fderiv ℝ D (u, x)).comp (ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ))‖ < 1 / 2 := by
    refine (isCompact_Icc.prod isCompact_Icc).eventually_forall_of_forall_eventually fun x _ => ?_
    have h0 : (fderiv ℝ D (u₀, x)).comp (ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ)) = 0 := by
      rw [← (hd u₀ hu₀ x).fderiv]
      simp [D, hl₀]
    have hc : ContinuousAt (fun z : ℝ × ℝ × ℝ =>
        ‖(fderiv ℝ D z).comp (ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ))‖) (u₀, x) :=
      ((((hD.continuousOn_fderiv_of_isOpen hopen (by simp)).continuousAt
        (hopen.mem_nhds ⟨hu₀, trivial⟩))).clm_comp continuousAt_const).norm
    exact hc.eventually_lt continuousAt_const
      (by show ‖_‖ < (1 / 2 : ℝ); rw [h0, norm_zero]; norm_num)
  filter_upwards [hev, hU.mem_nhds hu₀] with u hsmall hu
  refine ⟨fun t => ⟨l (u, t), (hprop u hu t).1.le, (hprop u hu t).2.1⟩, ?_⟩
  have hDint : ∀ (k : ℤ) x, D (u, x + ((k : ℝ), 0)) = D (u, x) := fun k x => by
    have := (show Periodic (fun x => D (u, x)) ((1 : ℝ), (0 : ℝ)) from hDper u hu).zsmul k x
    simpa using this
  have hbound : ∀ x, ‖fderiv ℝ (fun y => D (u, y)) x‖₊ ≤ 1 / 2 := by
    intro x
    rw [← NNReal.coe_le_coe, coe_nnnorm]
    push_cast
    by_cases hx : |x.2| ≤ δ
    · have hx' := hsmall (x + (((-⌊x.1⌋ : ℤ) : ℝ), 0)) ⟨by
        rw [Prod.fst_add, Int.cast_neg, ← sub_eq_add_neg]
        exact ⟨Int.fract_nonneg x.1, (Int.fract_lt_one x.1).le⟩,
        by simpa using abs_le.1 hx⟩
      rw [← (hd u hu _).fderiv, ← fderiv_comp_add_right,
        show (fun y => D (u, y + (((-⌊x.1⌋ : ℤ) : ℝ), 0))) = fun y => D (u, y) from
          funext (hDint _)] at hx'
      exact hx'.le
    · have : (fun y => D (u, y)) =ᶠ[𝓝 x] fun _ => 0 := by
        filter_upwards [(continuous_snd.abs.tendsto x).eventually_const_lt
          (show δ / 2 < |x.2| by linarith [not_le.1 hx])] with y hy
        exact hzero u y hy.le
      rw [this.fderiv_eq, fderiv_fun_const]
      simp
  have hLip : LipschitzWith (1 / 2) fun y => D (u, y) :=
    lipschitzWith_of_nnnorm_fderiv_le (fun x => (hd u hu x).differentiableAt) hbound
  have happ : ApproximatesLinearOn (fun x => x + D (u, x))
      ((ContinuousLinearEquiv.refl ℝ (ℝ × ℝ)) : (ℝ × ℝ) →L[ℝ] ℝ × ℝ) univ (1 / 2) :=
    fun x _ y _ => by
      simpa [add_sub_add_comm, dist_eq_norm] using hLip.dist_le_mul x y
  let T : ℝ × ℝ ≃ₜ ℝ × ℝ := happ.toHomeomorph _ (.inr (by
    rw [ContinuousLinearEquiv.refl_symm, ContinuousLinearEquiv.coe_refl,
      ContinuousLinearMap.nnnorm_id]
    norm_num))
  have hT : ∀ x, T x = x + D (u, x) := fun _ => rfl
  have hfix : ∀ x, δ / 2 ≤ |x.2| → T x = x := fun x hx => by rw [hT, hzero u x hx, add_zero]
  have hfix' : ∀ x, δ / 2 ≤ |x.2| → T.symm x = x := fun x hx =>
    T.symm_apply_eq.2 (hfix x hx).symm
  have hstrip : ∀ p, |p.2| ≤ δ → |(T p).2| ≤ δ ∧ |(T.symm p).2| ≤ δ := fun p hp => by
    refine ⟨le_of_not_gt fun hlt => ?_, le_of_not_gt fun hlt => ?_⟩
    · rw [T.injective (hfix (T p) (by linarith))] at hlt
      linarith
    · rw [T.symm.injective (hfix' (T.symm p) (by linarith))] at hlt
      linarith
  have hk : ∀ (k : ℤ) q, T (q + ((k : ℝ), 0)) = T q + ((k : ℝ), 0) := fun k q => by
    rw [hT, hT, hDint, add_right_comm]
  obtain ⟨f, hf, hout⟩ := h.exists_homeomorph_band hE T.continuous T.symm.continuous hstrip
    (fun p _ => ⟨T.symm_apply_apply p, T.apply_symm_apply p⟩)
    (fun p k => ⟨hk k p, T.symm_apply_eq.2 (by rw [hk, T.apply_symm_apply])⟩)
    fun p hp => ⟨hfix p (by linarith), hfix' p (by linarith)⟩
  refine ⟨f, fun t => ?_, hout⟩
  rw [hmid, hf (t, 0) (by simpa using hδ.le), hT, ← (hprop u hu t).2.1]
  congr 1
  show (t, (0 : ℝ)) + χ 0 • (l (u, t) - (t, 0)) = _
  rw [χ.one_of_mem_closedBall (Metric.mem_closedBall_self χ.rIn_pos.le), one_smul,
    add_sub_cancel]

variable [I.Boundaryless]

/-- A smooth family of disjoint simple closed curves on an oriented surface is carried along by
homeomorphisms that are the identity outside compact sets. -/
theorem exists_homeomorph_of_curveFamily (hE : finrank ℝ E = 2) (o : ManifoldOrientation I F)
    {n : ℕ} {Φ : Fin n → ℝ → SimpleClosedCurve I F}
    (hs : ∀ i, ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) I ∞ fun p : ℝ × ℝ => Φ i p.1 p.2)
    (hd : ∀ s, Pairwise fun i j => Disjoint (Φ i s).range (Φ j s).range) (u : ℝ) :
    ∃ f : F ≃ₜ F, (∃ K, IsCompact K ∧ ∀ y ∉ K, f y = y) ∧ ∀ i t, f (Φ i 0 t) = Φ i u t := by
  classical
  let R : ℝ → ℝ → Prop := fun a b =>
    ∃ f : F ≃ₜ F, (∃ K, IsCompact K ∧ ∀ y ∉ K, f y = y) ∧ ∀ i t, f (Φ i a t) = Φ i b t
  have hsymm : ∀ {a b}, R a b → R b a := fun ⟨f, ⟨K, hK, hf⟩, h⟩ =>
    ⟨f.symm, ⟨K, hK, fun y hy => f.symm_apply_eq.2 (hf y hy).symm⟩,
      fun i t => f.symm_apply_eq.2 (h i t).symm⟩
  have htrans : ∀ {a b c}, R a b → R b c → R a c :=
    fun ⟨f, ⟨K, hK, hf⟩, h⟩ ⟨g, ⟨K', hK', hg⟩, h'⟩ =>
      ⟨f.trans g, ⟨K ∪ K', hK.union hK', fun y hy => by
        rw [Homeomorph.trans_apply, hf y fun e => hy (.inl e), hg y fun e => hy (.inr e)]⟩,
        fun i t => by rw [Homeomorph.trans_apply, h, h']⟩
  have hnear : ∀ a, ∀ᶠ b in 𝓝 a, R a b := by
    intro a
    obtain ⟨e, δ, hδ, he, hdis, hmid⟩ := exists_curveBands hE o (fun i => Φ i a) (hd a)
    have hloc := fun i => (he i).eventually_exists_homeomorph hE
      (Φ := fun p : ℝ × ℝ => Φ i p.1 p.2)
      ((hs i).comp (contDiff_fst.contMDiff.prodMk contDiff_snd.contMDiff))
      (fun b t => (Φ i b).periodic t) (u₀ := a) fun t => (hmid i t).symm
    filter_upwards [eventually_all.2 hloc] with b hb
    choose hin g hg hgout using hb
    suffices key : ∀ S : Finset (Fin n), ∃ f : F ≃ₜ F,
        (∀ y, (∀ i ∈ S, ∀ p, |p.2| ≤ δ → e i p ≠ y) → f y = y) ∧
        ∀ i ∈ S, ∀ t, f (Φ i a t) = Φ i b t by
      obtain ⟨f, hf, hfm⟩ := key Finset.univ
      refine ⟨f, ⟨⋃ i, e i '' (Icc 0 1 ×ˢ Icc (-δ) δ),
        isCompact_iUnion fun i => (isCompact_Icc.prod isCompact_Icc).image (he i).smooth.continuous,
        fun y hy => hf y fun i _ p hp e' => hy (mem_iUnion.2
          ⟨i, (Int.fract p.1, p.2), ⟨⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩,
            abs_le.1 hp⟩, ?_⟩)⟩, fun i t => hfm i (Finset.mem_univ i) t⟩
      have := ((he i).periodic p.2).sub_int_mul_eq ⌊p.1⌋ (x := p.1)
      rw [mul_one] at this
      exact this.trans e'
    intro S
    induction S using Finset.induction_on with
    | empty => exact ⟨Homeomorph.refl F, fun y _ => rfl, by simp⟩
    | insert j S hj ih =>
      obtain ⟨f, hf, hfm⟩ := ih
      have hne : ∀ i ∈ S, ∀ p q, |p.2| ≤ δ → |q.2| ≤ δ → e i p ≠ e j q := fun i hi p q hp hq e' =>
        hj (hdis i j p.1 q.1 p.2 q.2 hp hq e' ▸ hi)
      refine ⟨f.trans (g j), fun y hy => ?_, fun i hi t => ?_⟩
      · rw [Homeomorph.trans_apply, hf y fun i hi => hy i (Finset.mem_insert_of_mem hi)]
        exact hgout j y (hy j (Finset.mem_insert_self j S))
      · rw [Homeomorph.trans_apply]
        rcases Finset.mem_insert.1 hi with rfl | hi
        · rw [hf _ fun k hk p hp => by
            rw [← hmid i t]
            exact hne k hk p (t, 0) hp (by simpa using hδ.le)]
          exact hg i t
        · rw [hfm i hi t]
          obtain ⟨p, hp, hpe⟩ := hin i t
          exact hgout j _ fun q hq e' => hne i hi p q hp hq (hpe.trans e'.symm)
  have hopen : ∀ c, IsOpen {b | R c b} := fun c => isOpen_iff_mem_nhds.2 fun b hb =>
    (hnear b).mono fun b' hb' => htrans hb hb'
  have hclopen : IsClopen {b | R 0 b} := ⟨isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun b hb =>
    (hnear b).mono fun b' hb' hc => hb (htrans hc (hsymm hb'))), hopen 0⟩
  have := hclopen.eq_univ ⟨0, (hnear 0).self_of_nhds⟩
  exact (Set.eq_univ_iff_forall.1 this u :)

/-- An isotopy of simple diagrams on an oriented surface is realised by a homeomorphism of the
surface carrying every component onto one of the other diagram. -/
theorem SimpleDiagram.IsIsotopic.exists_homeomorph (hE : finrank ℝ E = 2)
    (o : ManifoldOrientation I F) {D D' : SimpleDiagram I F} (h : D.IsIsotopic D') :
    ∃ (f : F ≃ₜ F) (σ : Fin D.numComponents ≃ Fin D'.numComponents),
      (∀ i, f '' (D.component i).range = (D'.component (σ i)).range) ∧
      ∃ Φ : Fin D.numComponents → ℝ → SimpleClosedCurve I F,
        (∀ i, ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) I ∞ fun p : ℝ × ℝ => Φ i p.1 p.2) ∧
        (∀ s, Pairwise fun i j => Disjoint (Φ i s).range (Φ j s).range) ∧
        (∀ i, (Φ i 0).toFun = (D.component i).toFun) ∧
        ∀ i, (Φ i 1).range = (D'.component (σ i)).range := by
  obtain ⟨Φ, hΦ, hd, h0, h1⟩ := h
  obtain ⟨σ, hσ⟩ := SimpleClosedCurve.exists_equiv_of_iUnion_range_eq (hd 1) D'.disjoint h1
  obtain ⟨f, -, hf⟩ := exists_homeomorph_of_curveFamily hE o hΦ hd 1
  refine ⟨f, σ, fun i => ?_, Φ, hΦ, hd, h0, hσ⟩
  rw [SimpleClosedCurve.range, ← h0, ← range_comp, ← hσ]
  exact congrArg range (funext (hf i))

omit [FiniteDimensional ℝ E] [IsManifold I ∞ F] [T2Space F] [I.Boundaryless] in
/-- A homeomorphism carries curves that cobound an annulus to curves that do. -/
lemma SimpleClosedCurve.CoboundAnnulus.of_image (f : F ≃ₜ F) {γ δ γ' δ' : SimpleClosedCurve I F}
    (hγ : f '' γ.range = γ'.range) (hδ : f '' δ.range = δ'.range) (h : γ.CoboundAnnulus δ) :
    γ'.CoboundAnnulus δ' := by
  obtain ⟨g, hg, h0, h1⟩ := h
  exact ⟨f ∘ g, f.isEmbedding.comp hg, by rw [image_comp, h0, hγ], by rw [image_comp, h1, hδ]⟩

end Canon

end
