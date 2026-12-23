/-
Tests for band sums of framed knots.
-/
import Canon.Published2.BandSum
import Canon.Lemmas.Links2.FramedLinks.PlaneKnot
import Canon.Kirby.BandSum.Sanity

/-!
# Tests for `Published2.BandSum.IsFramedBandSum`

* The stadium around two circles of a plane, all with vertical fields, is a framed band sum.
* There is no framed band sum along a band to which the field of one of the knots is tangent.
* The two knots play the same part.
* In three-space the framing of the sum is determined, up to homotopy, by the band and the two
  framed knots.
-/

namespace Published2.BandSum.Sanity

open scoped Manifold ContDiff Topology
open Real Kirby Filter FramedLinks

noncomputable section

/-- The vertical field along a curve of three-space. -/
def up (c : ℝ → Space) : ℝ → TangentBundle 𝓘(ℝ, Space) Space := constField !₂[0, 0, 1] c

/-- The outward field of the unit circle. -/
def outward (c : ℝ → Space) (t : ℝ) : TangentBundle 𝓘(ℝ, Space) Space :=
  ⟨c t, !₂[cos t, sin t, 0]⟩

/-- A framed band sum is symmetric in the two knots, the band being run through backwards. -/
theorem isFramedBandSum_reflect {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] {b : ℝ × ℝ → M} {K₁ K₂ K : Knot.Link I M 1}
    {ν₁ ν₂ ν : ℝ → TangentBundle I M} (h : IsFramedBandSum b K₁ ν₁ K₂ ν₂ K ν) :
    IsFramedBandSum (fun p => b (1 - p.1, p.2)) K₂ ν₂ K₁ ν₁ K ν := by
  refine ⟨isBandSum_reflect_iff.2 h.isBandSum, h.isNormalFraming_right, h.isNormalFraming_left,
    h.isNormalFraming, fun x hx t => ?_, h.eq_right, h.eq_left⟩
  have e : tangentMap 𝓘(ℝ, ℝ × ℝ) I (fun p => b (1 - p.1, p.2)) x = tangentMap 𝓘(ℝ, ℝ × ℝ) I b
      (tangentMap 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (fun p => (1 - p.1, p.2)) x) :=
    tangentMap_comp_at x ((h.isBandSum.1.1 _).mdifferentiableAt (by simp))
      (hasFDerivAt_reflect x.proj).differentiableAt.mdifferentiableAt
  rw [e]
  obtain ⟨h1, h2, h3⟩ := h.tangentMap_ne (tangentMap 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ)
    (fun p : ℝ × ℝ => ((1 - p.1, p.2) : ℝ × ℝ)) x) (reflect_mem_unitSquare hx) t
  exact ⟨h2, h1, h3⟩

variable {K₁ K₂ K : Knot.Link 𝓘(ℝ, Space) Space 1} {b : ℝ × ℝ → Space}

/-- **A band sum in a plane.** -/
theorem isFramedBandSum_up (h : IsBandSum b K₁ K₂ K) (hb : ∀ p, b p 2 = 0)
    (h₁ : ∀ t, K₁ 0 t 2 = 0) (h₂ : ∀ t, K₂ 0 t 2 = 0) (h₀ : ∀ t, K 0 t 2 = 0) :
    IsFramedBandSum b K₁ (up (K₁ 0)) K₂ (up (K₂ 0)) K (up (K 0)) := by
  have key : ∀ (x : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)) (c : ℝ → Space) (t : ℝ),
      tangentMap 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Space) b x ≠ up c t := fun x c t hx => by
    have h := tangentMap_apply_two (contMDiff_iff_contDiff.1 h.1.1) hb x
    rw [hx] at h
    exact one_ne_zero h
  have heq : ∀ {x y : Space}, x = y → (⟨x, !₂[0, 0, 1]⟩ : TangentBundle 𝓘(ℝ, Space) Space) =
      ⟨y, !₂[0, 0, 1]⟩ := fun h => by rw [h]
  exact ⟨h, isNormalFraming_constField h₁ one_ne_zero, isNormalFraming_constField h₂ one_ne_zero,
    isNormalFraming_constField h₀ one_ne_zero, fun x _ t => ⟨key x _ t, key x _ t, key x _ t⟩,
    fun s t hst => heq hst, fun s t hst => heq hst⟩

/-- **Example.** The stadium around two unit circles of a plane, with vertical fields. -/
theorem isFramedBandSum_stadium :
    IsFramedBandSum (CircleBand.band (π / 3)) ((Knot.unlink 2).component 0)
      (up ((Knot.unlink 2).component 0 0)) ((Knot.unlink 2).component 1)
      (up ((Knot.unlink 2).component 1 0)) CircleBand.knot (up (CircleBand.knot 0)) :=
  isFramedBandSum_up
    (isBandSum_stadium _ _ _ _ (fun s t => CircleBand.band_eq (π / 3) (s, t))
      CircleBand.unlink_zero_apply CircleBand.unlink_one_apply fun _ => rfl)
    (fun p => by rw [CircleBand.band_eq]; rfl)
    (fun t => by rw [CircleBand.unlink_zero_apply]; rfl)
    (fun t => by rw [CircleBand.unlink_one_apply]; rfl) fun _ => rfl

/-- **Non-example.** If the first circle has its outward field, which points along the band where it
leaves the circle, the circle has no framed band sum along this band. -/
theorem not_isFramedBandSum_outward {ν₂ ν : ℝ → TangentBundle 𝓘(ℝ, Space) Space} :
    ¬ IsFramedBandSum (CircleBand.band (π / 3)) ((Knot.unlink 2).component 0)
      (outward ((Knot.unlink 2).component 0 0)) K₂ ν₂ K ν := fun h => by
  have e : ∀ s : ℝ, CircleBand.band (π / 3) (s, 1 / 2) = !₂[1, 0, 0] + s • !₂[1, 0, 0] := fun s => by
    rw [CircleBand.band_eq]
    ext i
    fin_cases i <;> simp
    ring
  have hd : fderiv ℝ (CircleBand.band (π / 3)) (0, 1 / 2) (1, 0) = !₂[1, 0, 0] := by
    have h1 := ((CircleBand.contDiff_band (π / 3)).differentiable (by simp)
      (0, 1 / 2)).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
        ((hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) (1 / 2 : ℝ)))
    refine h1.unique ?_
    have h2 := ((hasDerivAt_id (0 : ℝ)).smul_const (!₂[1, 0, 0] : Space)).const_add !₂[1, 0, 0]
    rw [one_smul] at h2
    exact h2.congr_of_eventuallyEq (Eventually.of_forall fun s => e s)
  refine (h.tangentMap_ne ⟨(0, 1 / 2), (1, 0)⟩ ⟨⟨le_rfl, by norm_num⟩, ⟨zero_le_one, by norm_num⟩⟩
    0).1 (Bundle.TotalSpace.ext ?_ ?_)
  · refine (e 0).trans ?_
    rw [zero_smul, add_zero]
    change (!₂[1, 0, 0] : Space) = (Knot.unlink 2).component 0 0 0
    rw [CircleBand.unlink_zero_apply, cos_zero, sin_zero]
  · simp only [tangentMap, mfderiv_eq_fderiv]
    refine heq_of_eq (hd.trans ?_)
    change _ = (!₂[cos 0, sin 0, 0] : Space)
    simp

/-! ### The framing of a band sum is unique up to homotopy -/

/-- A curve that runs inside an embedded closed square is tangent to it. -/
theorem deriv_mem_range {c : ℝ → Space} (hb : ContDiff ℝ ∞ b) (hinj : Set.InjOn b (Set.Icc 0 1))
    {p : ℝ × ℝ} (hp : p ∈ Set.Icc (0 : ℝ × ℝ) 1) (hd : Function.Injective (fderiv ℝ b p)) {s : ℝ}
    (hc : DifferentiableAt ℝ c s) (hps : b p = c s) (h : ∀ᶠ r in 𝓝 s, c r ∈ b '' Set.Icc 0 1) :
    deriv c s ∈ Set.range (fderiv ℝ b p) := by
  set g : ℝ → ℝ × ℝ := fun r => Function.invFunOn b (Set.Icc 0 1) (c r) with hg
  have hgm : ∀ᶠ r in 𝓝 s, g r ∈ Set.Icc (0 : ℝ × ℝ) 1 := h.mono fun r => Function.invFunOn_mem
  have hbg : b ∘ g =ᶠ[𝓝 s] c := h.mono fun r => Function.invFunOn_eq
  have hgs : g s = p := hinj hgm.self_of_nhds hp (hbg.self_of_nhds.trans hps.symm)
  have hcont : ContinuousAt g s := by
    rw [ContinuousAt, hgs]
    refine isCompact_Icc.tendsto_nhds_of_unique_mapClusterPt hgm fun y hy hcl => hinj hy hp ?_
    have h1 : MapClusterPt (b y) (𝓝 s) (b ∘ g) :=
      hcl.tendsto_comp (hb.continuous.tendsto y)
    have h2 : Tendsto (b ∘ g) (𝓝 s) (𝓝 (b p)) := by
      rw [hps]
      exact hc.continuousAt.tendsto.congr' hbg.symm
    exact eq_of_nhds_neBot (ClusterPt.mono h1 h2)
  obtain ⟨L, hL⟩ := (fderiv ℝ b p).toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 hd)
  have hder := HasFDerivAt.of_comp_of_leftInverse (f'symm := LinearMap.toContinuousLinearMap L)
    hcont (hgs ▸ (hb.differentiable (by simp) p).hasFDerivAt) hc.hasFDerivAt hbg
    fun x => LinearMap.congr_fun hL x
  have hcomp := ((hb.differentiable (by simp) (g s)).hasFDerivAt.comp_hasDerivAt s
    hder.hasDerivAt).congr_of_eventuallyEq hbg.symm
  rw [hcomp.deriv, hgs]
  exact Set.mem_range_self _
/-- A normal vector of the band at the point `b p`. -/
def unitNormal (b : ℝ × ℝ → Space) (p : ℝ × ℝ) : Space :=
  WithLp.toLp 2 (crossProduct (fderiv ℝ b p (1, 0)).ofLp (fderiv ℝ b p (0, 1)).ofLp)

theorem inner_unitNormal (p : ℝ × ℝ) (v : Space) : inner ℝ (unitNormal b p) v =
    Matrix.det ![v.ofLp, (fderiv ℝ b p (1, 0)).ofLp, (fderiv ℝ b p (0, 1)).ofLp] := by
  rw [← triple_product_eq_det]
  simp [unitNormal, PiLp.inner_apply, dotProduct]

theorem inner_unitNormal_fderiv (p x : ℝ × ℝ) :
    inner ℝ (unitNormal b p) (fderiv ℝ b p x) = 0 := by
  have hx : x = x.1 • ((1, 0) : ℝ × ℝ) + x.2 • ((0, 1) : ℝ × ℝ) := by simp
  have h1 : inner ℝ (unitNormal b p) (fderiv ℝ b p (1, 0)) = 0 := by
    rw [inner_unitNormal, ← triple_product_eq_det, dot_self_cross]
  have h2 : inner ℝ (unitNormal b p) (fderiv ℝ b p (0, 1)) = 0 := by
    rw [inner_unitNormal, ← triple_product_eq_det, dot_cross_self]
  rw [hx, map_add, map_smul, map_smul, inner_add_right, inner_smul_right, inner_smul_right, h1, h2]
  simp

theorem inner_unitNormal_ne_zero {p : ℝ × ℝ} (hd : Function.Injective (fderiv ℝ b p)) {v : Space}
    (hv : v ∉ Set.range (fderiv ℝ b p)) : inner ℝ (unitNormal b p) v ≠ 0 := by
  rw [inner_unitNormal]
  have h2 : LinearIndependent ℝ ![fderiv ℝ b p (1, 0), fderiv ℝ b p (0, 1)] := by
    rw [LinearIndependent.pair_iff]
    intro x y hxy
    rw [← map_smul, ← map_smul, ← map_add] at hxy
    have := hd (hxy.trans (map_zero _).symm)
    simpa [Prod.ext_iff] using this
  have h3 : LinearIndependent ℝ ![v, fderiv ℝ b p (1, 0), fderiv ℝ b p (0, 1)] := by
    refine linearIndependent_finCons.2 ⟨h2, fun h => hv ?_⟩
    obtain ⟨x, y, hxy⟩ := Submodule.mem_span_pair.1 (by simpa using h)
    exact ⟨y • (1, 0) + x • (0, 1), by rw [map_add, map_smul, map_smul, add_comm, hxy]⟩
  have h4 := h3.map' (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).toLinearMap (LinearEquiv.ker _)
  have h5 : LinearIndependent ℝ (Matrix.row
      ![v.ofLp, (fderiv ℝ b p (1, 0)).ofLp, (fderiv ℝ b p (0, 1)).ofLp]) := by
    have e : Matrix.row ![v.ofLp, (fderiv ℝ b p (1, 0)).ofLp, (fderiv ℝ b p (0, 1)).ofLp] =
        WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ) ∘ ![v, fderiv ℝ b p (1, 0), fderiv ℝ b p (0, 1)] := by
      ext i : 1
      fin_cases i <;> rfl
    rw [e]
    exact h4
  exact ((Matrix.isUnit_iff_isUnit_det _).1
    (Matrix.linearIndependent_rows_iff_isUnit.1 h5)).ne_zero
variable {ν₁ ν₂ ν ν' : ℝ → TangentBundle 𝓘(ℝ, Space) Space}

theorem vec_notMem_range (h : IsFramedBandSum b K₁ ν₁ K₂ ν₂ K ν) {p : ℝ × ℝ}
    (hp : p ∈ Set.Icc (0 : ℝ × ℝ) 1) {s : ℝ} (hs : b p = K 0 s) :
    vectors ν s ∉ Set.range (fderiv ℝ b p) := by
  rintro ⟨x, hx⟩
  refine (h.tangentMap_ne ⟨p, x⟩ hp s).2.2 ?_
  refine Bundle.TotalSpace.ext (hs.trans ((h.isNormalFraming 0).2.2.1 s).symm) ?_
  simp only [tangentMap, mfderiv_eq_fderiv]
  exact heq_of_eq hx
theorem isClosed_carriers (K₁ K₂ : Knot.Link 𝓘(ℝ, Space) Space 1) :
    IsClosed (K₁.carrier ∪ K₂.carrier) := by
  have h : ∀ K : Knot.Link 𝓘(ℝ, Space) Space 1, IsClosed K.carrier := fun K => by
    rw [carrier_knot]
    exact (Function.Periodic.compact_of_continuous (K.periodic 0) (by positivity)
      (K.contDiff 0).continuous).isClosed
  exact (h K₁).union (h K₂)

/-- Two framings of a band sum agree off the band. -/
theorem vec_eq (h : IsFramedBandSum b K₁ ν₁ K₂ ν₂ K ν) (h' : IsFramedBandSum b K₁ ν₁ K₂ ν₂ K ν')
    {t : ℝ} (ht : K 0 t ∈ K₁.carrier ∪ K₂.carrier) : vectors ν t = vectors ν' t := by
  refine congrArg (fun x : TangentBundle 𝓘(ℝ, Space) Space => (x.2 : Space)) ?_
  rcases ht with ht | ht
  · obtain ⟨r, hr⟩ := (carrier_knot K₁).subset ht
    exact (h.eq_left t r hr.symm).trans (h'.eq_left t r hr.symm).symm
  · obtain ⟨r, hr⟩ := (carrier_knot K₂).subset ht
    exact (h.eq_right t r hr.symm).trans (h'.eq_right t r hr.symm).symm

/-- The vectors of two framings of a band sum lie on the same side of the band. -/
theorem mul_inner_pos (h : IsFramedBandSum b K₁ ν₁ K₂ ν₂ K ν)
    (h' : IsFramedBandSum b K₁ ν₁ K₂ ν₂ K ν') {p : ℝ × ℝ} (hp : p ∈ Set.Icc (0 : ℝ × ℝ) 1) {s : ℝ}
    (hs : b p = K 0 s) :
    0 < inner ℝ (unitNormal b p) (vectors ν s) * inner ℝ (unitNormal b p) (vectors ν' s) := by
  have hb : ContDiff ℝ ∞ b := contMDiff_iff_contDiff.1 h.isBandSum.1.1
  have hd : ∀ q ∈ Set.Icc (0 : ℝ × ℝ) 1, Function.Injective (fderiv ℝ b q) := fun q hq => by
    have := h.isBandSum.1.2.2.1 q hq
    rwa [mfderiv_eq_fderiv] at this
  set S : (ℝ × ℝ) × ℝ → ℝ := fun x =>
    inner ℝ (unitNormal b x.1) (vectors ν x.2) * inner ℝ (unitNormal b x.1) (vectors ν' x.2) with hS
  have hS0 : ∀ q ∈ Set.Icc (0 : ℝ × ℝ) 1, ∀ t, b q = K 0 t → S (q, t) ≠ 0 := fun q hq t hqt =>
    mul_ne_zero (inner_unitNormal_ne_zero (hd q hq) (vec_notMem_range h hq hqt))
      (inner_unitNormal_ne_zero (hd q hq) (vec_notMem_range h' hq hqt))
  have hSc : Continuous S := by
    have h1 : Continuous (unitNormal b) := by
      have h0 := hb.continuous_fderiv (by simp)
      have h10 : Continuous fun q => (fderiv ℝ b q (1, 0)).ofLp := by fun_prop
      have h01 : Continuous fun q => (fderiv ℝ b q (0, 1)).ofLp := by fun_prop
      refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
      fin_cases i <;> simp only [cross_apply] <;> fun_prop
    have h2 := ((isNormalFraming_iff_vectors.1 h.isNormalFraming).2).1.continuous
    have h3 := ((isNormalFraming_iff_vectors.1 h'.isNormalFraming).2).1.continuous
    fun_prop
  have hclosed : ∀ T : Set ((ℝ × ℝ) × ℝ), IsClosed T →
      IsClosed {t | ∃ q ∈ Set.Icc (0 : ℝ × ℝ) 1, b q = K 0 t ∧ (q, t) ∈ T} := fun T hT => by
    have h1 : IsClosed {x : Set.Icc (0 : ℝ × ℝ) 1 × ℝ | b x.1 = K 0 x.2 ∧ (x.1.1, x.2) ∈ T} :=
      (isClosed_eq (by have := hb.continuous; fun_prop)
        (by have := (K.contDiff 0).continuous; fun_prop)).inter (hT.preimage (by fun_prop))
    convert isClosedMap_snd_of_compactSpace _ h1 using 1
    ext t
    constructor
    · rintro ⟨q, hq, hqt⟩
      exact ⟨(⟨q, hq⟩, t), hqt, rfl⟩
    · rintro ⟨⟨q, t'⟩, hqt, rfl⟩
      exact ⟨q.1, q.2, hqt⟩
  set V := {t | ∃ q ∈ Set.Icc (0 : ℝ × ℝ) 1, b q = K 0 t ∧ (q, t) ∈ {x | S x ≤ 0}} with hV
  set W := {t | ∃ q ∈ Set.Icc (0 : ℝ × ℝ) 1, b q = K 0 t ∧ (q, t) ∈ {x | 0 ≤ S x}} with hW
  have hVc : IsClosed V := hclosed _ (isClosed_le hSc continuous_const)
  have hWc : IsClosed W := hclosed _ (isClosed_le continuous_const hSc)
  have hAc : IsClosed (K 0 ⁻¹' (K₁.carrier ∪ K₂.carrier)) :=
    (isClosed_carriers K₁ K₂).preimage (K.contDiff 0).continuous
  have hVA : Disjoint V (K 0 ⁻¹' (K₁.carrier ∪ K₂.carrier) ∪ W) := by
    rw [Set.disjoint_left]
    rintro t ⟨q, hq, hqt, hle⟩ (ht | ⟨r, hr, hrt, hge⟩)
    · refine hS0 q hq t hqt (le_antisymm hle ?_)
      simp only [hS, vec_eq h h' ht]
      exact mul_self_nonneg _
    · obtain rfl := h.isBandSum.1.2.1 hq hr (hqt.trans hrt.symm)
      exact hS0 q hq t hqt (le_antisymm hle hge)
  have hcov : ∀ t, t ∉ K 0 ⁻¹' (K₁.carrier ∪ K₂.carrier) ∪ W → t ∈ V := fun t ht => by
    rcases h.isBandSum.2.2.1 (knot_mem_carrier K t) with (h1 | ⟨q, hq, hqt⟩) | h1
    · exact absurd (Or.inl (Or.inl h1)) ht
    · exact ⟨q, hq, hqt, show S (q, t) ≤ 0 from le_of_not_ge fun h0 => ht (Or.inr ⟨q, hq, hqt, h0⟩)⟩
    · exact absurd (Or.inl (Or.inr h1)) ht
  have hVo : IsOpen V := by
    have e : V = (K 0 ⁻¹' (K₁.carrier ∪ K₂.carrier) ∪ W)ᶜ :=
      Set.Subset.antisymm hVA.subset_compl_right fun t ht => hcov t ht
    rw [e]
    exact (hAc.union hWc).isOpen_compl
  have hVe : V = ∅ := by
    rcases isClopen_iff.1 ⟨hVc, hVo⟩ with h0 | h0
    · exact h0
    · obtain ⟨t, ht⟩ := (carrier_knot K).subset (h.isBandSum.corner_mem (Or.inl rfl) (Or.inl rfl))
      refine absurd (Or.inl (Or.inl ?_)) (Set.disjoint_left.1 hVA (h0 ▸ Set.mem_univ t))
      rw [ht]
      exact (h.isBandSum.1.2.2.2.1 _ ⟨le_rfl, zero_le_one⟩).2 rfl
  exact lt_of_not_ge fun h0 => Set.notMem_empty s (hVe ▸ ⟨p, hp, hs, h0⟩)
/-- **The framing of a band sum is determined up to homotopy**: if two fields frame the same band
sum of the same framed knots of three-space, the segment between them consists of framings. -/
theorem isNormalFraming_segment (h : IsFramedBandSum b K₁ ν₁ K₂ ν₂ K ν)
    (h' : IsFramedBandSum b K₁ ν₁ K₂ ν₂ K ν') {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    IsNormalFraming K fun _ t => ⟨K 0 t, (1 - u) • vectors ν t + u • vectors ν' t⟩ := by
  obtain ⟨hs, hp, hi⟩ := (isNormalFraming_iff_vectors.1 h.isNormalFraming).2
  obtain ⟨hs', hp', hi'⟩ := (isNormalFraming_iff_vectors.1 h'.isNormalFraming).2
  have hb : ContDiff ℝ ∞ b := contMDiff_iff_contDiff.1 h.isBandSum.1.1
  refine isNormalFraming_iff_vectors.2 ⟨fun _ => rfl, (hs.const_smul (1 - u)).add (hs'.const_smul u),
    fun t => ?_, fun t => ?_⟩
  · simp only [vectors] at hp hp' ⊢
    rw [hp t, hp' t]
  · change LinearIndependent ℝ ![deriv (K 0) t, (1 - u) • vectors ν t + u • vectors ν' t]
    by_cases ht : K 0 t ∈ K₁.carrier ∪ K₂.carrier
    · rw [vec_eq h h' ht, ← add_smul, sub_add_cancel, one_smul]
      exact hi' t
    · have hband : ∀ r, K 0 r ∉ K₁.carrier ∪ K₂.carrier → K 0 r ∈ b '' Set.Icc 0 1 := fun r hr => by
        rcases h.isBandSum.2.2.1 (knot_mem_carrier K r) with (h1 | h1) | h1
        · exact absurd (Or.inl h1) hr
        · exact h1
        · exact absurd (Or.inr h1) hr
      obtain ⟨p, hpm, hpt⟩ := hband t ht
      have hd : Function.Injective (fderiv ℝ b p) := by
        have := h.isBandSum.1.2.2.1 p hpm
        rwa [mfderiv_eq_fderiv] at this
      have hnear : ∀ᶠ r in 𝓝 t, K 0 r ∈ b '' Set.Icc 0 1 := by
        filter_upwards [((isClosed_carriers K₁ K₂).preimage
          (K.contDiff 0).continuous).isOpen_compl.mem_nhds ht] with r hr using hband r hr
      obtain ⟨x, hx⟩ := deriv_mem_range hb h.isBandSum.1.2.1 hpm hd
        ((K.contDiff 0).differentiable (by simp) t) hpt hnear
      have hpos := mul_inner_pos h h' hpm hpt
      have hw : inner ℝ (unitNormal b p) ((1 - u) • vectors ν t + u • vectors ν' t) ≠ 0 := by
        rw [inner_add_right, inner_smul_right, inner_smul_right]
        set x := inner ℝ (unitNormal b p) (vectors ν t)
        set y := inner ℝ (unitNormal b p) (vectors ν' t)
        intro h0
        have h1 : (1 - u) * (x * x) + u * (x * y) = 0 := by linear_combination x * h0
        have hx0 : 0 < x * x := mul_self_pos.2 (left_ne_zero_of_mul hpos.ne')
        rcases hu.1.eq_or_lt with rfl | hu0
        · linarith
        · linarith [mul_pos hu0 hpos, mul_nonneg (sub_nonneg.2 hu.2) hx0.le]
      rw [LinearIndependent.pair_iff]
      intro y z hyz
      have hz : z = 0 := by
        have := congrArg (inner ℝ (unitNormal b p)) hyz
        rw [inner_add_right, inner_smul_right, inner_smul_right, ← hx, inner_unitNormal_fderiv,
          mul_zero, zero_add, inner_zero_right] at this
        exact (mul_eq_zero.1 this).resolve_right hw
      subst hz
      rw [zero_smul, add_zero] at hyz
      exact ⟨(smul_eq_zero.1 hyz).resolve_right (K.deriv_ne_zero 0 t), rfl⟩

end

end Published2.BandSum.Sanity
