import Canon.Other.Proofs.Lemmas.Knot.Virtual.ShadowSides
import Canon.Other.Proofs.Lemmas.Manifold.EndDiscs.Band
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.BandSign
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.Parallels
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.CurveIsotopy

/-!
# The four quarters at a crossing of two curves

Each curve of an oriented surface has a band whose upper side is entered by the curves crossing it
positively. Near a crossing the two bands cut four connected quarters free of the curves.

## Main results

* `Canon.exists_sideBand`: the band;
* `Canon.exists_quadrants`: the quarters.
-/

noncomputable section

open Set Function Filter Topology Metric Module
open scoped Manifold ContDiff

namespace Canon

open SurfaceLink (sideSign sideSign_ne_zero)

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] [T2Space F]
  [IsManifold (𝓡 2) ∞ F]

/-- A curve has a band whose upper side is the one where the curves that cross it positively
go. -/
theorem exists_sideBand (o : ManifoldOrientation (𝓡 2) F) (γ : SimpleClosedCurve (𝓡 2) F) :
    ∃ f : ℝ × ℝ → F, IsAnnularBand (𝓡 2) f ∧ (∀ t, f (t, 0) = γ t) ∧
      ∀ δ : SimpleClosedCurve (𝓡 2) F, γ.IsTransverse δ → ∀ t u, γ t = δ u →
        ∀ᶠ h in 𝓝[≠] (0 : ℝ), δ (u + h) ∈ range f ∧ bandHeight f (δ (u + h)) ≠ 0 ∧
          (0 < bandHeight f (δ (u + h)) ↔ (0 < h ↔ IsPositiveFrame (o.orient (γ t))
            (![γ.velocity t, δ.velocity u] ∘ Fin.cast finrank_euclideanSpace_fin))) := by
  obtain ⟨e, he, hcore⟩ := exists_annularBand o γ
  obtain ⟨E, hE⟩ := he.exists_sign o
  have hpar : he.parallel 0 = γ := SimpleClosedCurve.ext_toFun (funext hcore)
  have hσ := sideSign_ne_zero E
  have hf : IsAnnularBand (𝓡 2) fun q => e (q.1, sideSign E * q.2) :=
    he.comp_height (contDiff_const.mul contDiff_id) (mul_right_injective₀ hσ)
      fun s => by simpa using hσ
  set f := fun q : ℝ × ℝ => e (q.1, sideSign E * q.2) with hf'
  have hheight : ∀ q : ℝ × ℝ, bandHeight f (e q) = sideSign E * q.2 := fun q => by
    have : e q = f (q.1, sideSign E * q.2) := by
      cases E <;> simp [hf', sideSign]
    rw [this, hf.bandHeight_apply]
  refine ⟨f, hf, fun t => by simp [hf', hcore], fun δ htr t u htu => ?_⟩
  have hu : δ u ∈ range e := ⟨(t, 0), by rw [hcore, htu]⟩
  have h0 : bandHeight e (δ u) = 0 := by rw [← htu, ← hcore, he.bandHeight_apply]
  have hd := (he.isTransverse_parallel_iff δ 0).1 (hpar.symm ▸ htr) u hu h0
  have hE' := hE δ 0 t u (by rw [hcore, htu]) hd
  rw [hpar] at hE'
  set y := fun v => bandHeight e (δ v) with hy
  have hD := ((he.contDiffAt_height_comp δ hu).differentiableAt (by simp)).hasDerivAt
  have hs := hasDerivAt_iff_tendsto_slope_zero.1 hD
  have hin : ∀ᶠ h in 𝓝[≠] (0 : ℝ), δ (u + h) ∈ range e :=
    nhdsWithin_le_nhds <| (δ.contMDiff_toFun.continuous.comp (continuous_const.add
      continuous_id)).continuousAt.eventually (he.isOpen_range.mem_nhds (by simpa using hu))
  filter_upwards [hin, (hs.const_mul (deriv y u)).eventually (lt_mem_nhds (mul_self_pos.2 hd)),
    self_mem_nhdsWithin] with h ⟨q, hq⟩ hpos hne
  refine ⟨⟨(q.1, sideSign E * q.2), by cases E <;> simpa [hf', sideSign] using hq⟩, ?_⟩
  simp only [hy, h0, sub_zero, smul_eq_mul, ← hq, he.bandHeight_apply] at hpos
  rw [← hq, hheight, hE']
  refine ⟨mul_ne_zero hσ fun e' => ?_, ?_⟩
  · rw [e'] at hpos
    simp at hpos
  replace hne : h ≠ 0 := hne
  have key : 0 < deriv y u * h * q.2 := by
    have := mul_pos hpos (sq_pos_of_ne_zero hne)
    field_simp at this
    linarith
  have hq2 : 0 < q.2 ↔ (0 < h ↔ 0 < deriv y u) := by
    rcases mul_pos_iff.1 key with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · rcases mul_pos_iff.1 ha with ⟨hc, hd⟩ | ⟨hc, hd⟩ <;> simp [hb, hc, hd, hc.not_gt, hd.not_gt]
    · rcases mul_neg_iff.1 ha with ⟨hc, hd⟩ | ⟨hc, hd⟩ <;>
        simp [hb.not_gt, hc, hd, hc.not_gt, hd.not_gt]
  have hq2' : q.2 ≠ 0 := right_ne_zero_of_mul key.ne'
  cases E
  · simp only [sideSign, Bool.false_eq_true, if_false, iff_false, neg_one_mul, neg_pos]
    rw [← not_iff_not, not_lt, le_iff_lt_or_eq, or_iff_left hq2'.symm, hq2]
    tauto
  · simpa [sideSign] using hq2

/-- Two curves that cross cut four connected quarters free of them near the crossing, each beside
one half of each curve: `L` is whether it is above the first band and `R` whether it is above
the second. -/
theorem exists_quadrants {γ δ : SimpleClosedCurve (𝓡 2) F} {t u : ℝ} (htu : γ t = δ u)
    (hind : LinearIndependent ℝ ![γ.velocity t, δ.velocity u]) {f r : ℝ × ℝ → F}
    (hf : IsAnnularBand (𝓡 2) f) (hfc : ∀ s, f (s, 0) = γ s)
    (hr : IsAnnularBand (𝓡 2) r) (hrc : ∀ s, r (s, 0) = δ s) (pos : Bool)
    (hfs : ∀ᶠ h in 𝓝[≠] (0 : ℝ),
      (0 < bandHeight f (δ (u + h)) ↔ (0 < h ↔ pos = true)))
    (hrs : ∀ᶠ h in 𝓝[≠] (0 : ℝ),
      (0 < bandHeight r (γ (t + h)) ↔ (0 < h ↔ pos = true)))
    {V : Set F} (hV : IsOpen V) (htV : γ t ∈ V) :
    ∃ Q : Bool → Bool → Set F,
      (∀ L R, IsPreconnected (Q L R) ∧ Q L R ⊆ V \ (γ.range ∪ δ.range)) ∧
      ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ L R,
        (∀ᶠ s in 𝓝[>] (0 : ℝ), f (t + sideSign (R == pos) * h, sideSign L * s) ∈ Q L R) ∧
        ∀ᶠ s in 𝓝[>] (0 : ℝ), r (u + sideSign (L == pos) * h, sideSign R * s) ∈ Q L R := by
  have hshift : ∀ (c : SimpleClosedCurve (𝓡 2) F) (s : ℝ),
      ContMDiff 𝓘(ℝ) (𝓡 2) ∞ (fun a => c (s + a)) ∧
      (curveVelocity (𝓡 2) (fun a => c (s + a)) 0 : EuclideanSpace ℝ (Fin 2)) = c.velocity s :=
    fun c s => by
    have hsh : ContDiff ℝ ∞ fun a : ℝ => s + a := contDiff_const.add contDiff_id
    refine ⟨c.contMDiff_toFun.comp hsh.contMDiff, ?_⟩
    have hd : HasDerivAt (fun a : ℝ => s + a) 1 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_add s
    have h1 := ((c.contMDiff_toFun.mdifferentiableAt (by simp) (x := s + 0)).hasMFDerivAt.comp 0
      hd.hasFDerivAt.hasMFDerivAt).mfderiv
    refine (congrArg (fun T : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) => T 1) h1).trans ?_
    show mfderiv 𝓘(ℝ) (𝓡 2) c.toFun (s + 0) ((1 : ℝ) • (1 : ℝ)) = _
    rw [add_zero, one_smul]
    rfl
  obtain ⟨Φ, ⟨P, h0P, hP⟩, hγΦ, hδΦ⟩ := exists_crossChart isOpen_univ (mem_univ 0)
    (hshift γ t).1.contMDiffOn (hshift δ u).1.contMDiffOn (by simp [htu])
    (by rw [(hshift γ t).2, (hshift δ u).2]; exact hind)
  set S := P.source with hSdef
  have hΦc : ContinuousOn Φ S := P.toOpenPartialHomeomorph.continuousOn.congr fun v hv => hP hv
  have hΦi : InjOn Φ S := fun v hv w hw e =>
    P.toOpenPartialHomeomorph.injOn hv hw ((hP hv).symm.trans (e.trans (hP hw)))
  have hΦo : ∀ U ⊆ S, IsOpen U → IsOpen (Φ '' U) := fun U hU hUo => by
    rw [(hP.mono hU).image_eq]
    exact P.toOpenPartialHomeomorph.isOpen_image_of_subset_source hUo hU
  have hp0 : planePoint (0 : ℝ) 0 = 0 := by ext i; fin_cases i <;> simp [planePoint]
  have hΦ0 : Φ 0 = γ t := by simpa [hp0] using hγΦ.self_of_nhds
  -- near the crossing each curve is its axis
  have key : ∀ (c : SimpleClosedCurve (𝓡 2) F) (s : ℝ), c s = γ t →
      ∀ ρ > (0 : ℝ), ∀ᶠ v in 𝓝 (0 : EuclideanSpace ℝ (Fin 2)),
        Φ v ∈ c.range → ∃ a, |a| < ρ ∧ Φ v = c (s + a) := by
    intro c s hs ρ hρ
    rcases lt_or_ge 1 (2 * ρ) with h1 | h1
    · refine Eventually.of_forall fun v ⟨w, hw⟩ => ?_
      obtain ⟨a, ha, e⟩ := c.periodic.exists_mem_Ico one_pos w (s - 1 / 2)
      exact ⟨a - s, abs_lt.2 ⟨by linarith [ha.1], by linarith [ha.2]⟩,
        by rw [add_sub_cancel, ← e, ← hw]⟩
    have hC := (isCompact_Icc (a := s + ρ) (b := s + 1 - ρ)).image c.contMDiff_toFun.continuous
    have hnot : Φ 0 ∉ c.toFun '' Icc (s + ρ) (s + 1 - ρ) := by
      rintro ⟨w, hw, e⟩
      obtain ⟨m, hm⟩ := c.injective_mod s w (by rw [hs, ← hΦ0, e])
      obtain ⟨hm0, hm1⟩ : (0 : ℝ) < m ∧ (m : ℝ) < 1 :=
        ⟨by linarith [hw.1], by linarith [hw.2]⟩
      norm_cast at hm0 hm1
      omega
    filter_upwards [(hΦc.continuousAt (P.open_source.mem_nhds h0P)).eventually
      (hC.isClosed.isOpen_compl.mem_nhds hnot)] with v hv ⟨w, hw⟩
    obtain ⟨a, ha, e⟩ := c.periodic.exists_mem_Ico one_pos w (s - ρ)
    refine ⟨a - s, abs_lt.2 ⟨?_, ?_⟩, by rw [add_sub_cancel, ← e, ← hw]⟩
    · rcases ha.1.eq_or_lt with rfl | h
      · exact absurd ⟨s + 1 - ρ, ⟨by linarith, le_rfl⟩, by
          rw [show s + 1 - ρ = s - ρ + 1 by ring, c.periodic]; exact e.symm.trans hw⟩ hv
      · linarith
    · by_contra hle
      exact hv ⟨a, ⟨by linarith, by linarith [ha.2]⟩, e.symm.trans hw⟩
  have hax : ∀ᶠ a in 𝓝 (0 : ℝ), planePoint a 0 ∈ S ∧ planePoint 0 a ∈ S := by
    have hc1 : Continuous fun a : ℝ => planePoint a 0 := by unfold planePoint; fun_prop
    have hc2 : Continuous fun a : ℝ => planePoint 0 a := by unfold planePoint; fun_prop
    exact ((hc1.tendsto' 0 0 hp0).eventually (P.open_source.mem_nhds h0P)).and
      ((hc2.tendsto' 0 0 hp0).eventually (P.open_source.mem_nhds h0P))
  obtain ⟨ρ₀, hρ₀, haxes⟩ := Metric.eventually_nhds_iff.1 ((hγΦ.and hδΦ).and hax)
  obtain ⟨ρ₁, hρ₁, hball'⟩ := Metric.eventually_nhds_iff_ball.1 <|
    (((key γ t rfl ρ₀ hρ₀).and (key δ u htu.symm ρ₀ hρ₀)).and
      (P.open_source.mem_nhds h0P : ∀ᶠ v in 𝓝 0, v ∈ S)).and
      ((hΦc.continuousAt (P.open_source.mem_nhds h0P)).eventually <| (hV.inter
        (hf.isOpen_range.inter hr.isOpen_range)).mem_nhds <| by
          rw [hΦ0]
          exact ⟨htV, ⟨(t, 0), hfc t⟩, ⟨(u, 0), (hrc u).trans htu.symm⟩⟩)
  set ρ := min ρ₁ ρ₀
  have hρ : 0 < ρ := lt_min hρ₁ hρ₀
  set B := ball (0 : EuclideanSpace ℝ (Fin 2)) ρ
  have hball := fun v (hv : v ∈ B) => hball' v (ball_subset_ball (min_le_left _ _) hv)
  have haxis : ∀ v ∈ B, (v 1 = 0 → Φ v ∈ γ.range) ∧ (v 0 = 0 → Φ v ∈ δ.range) := fun v hv => by
    have hk : ∀ k, dist (v k) 0 < ρ₀ := fun k => by
      rw [dist_zero_right]
      exact (PiLp.norm_apply_le v k).trans_lt
        ((mem_ball_zero_iff.1 hv).trans_le (min_le_right _ _))
    constructor <;> intro h0
    · refine ⟨t + v 0, ?_⟩
      rw [show v = planePoint (v 0) 0 from by ext i; fin_cases i <;> simp [planePoint, h0]]
      simpa [planePoint] using (haxes (y := v 0) (hk 0)).1.1.symm
    · refine ⟨u + v 1, ?_⟩
      rw [show v = planePoint 0 (v 1) from by ext i; fin_cases i <;> simp [planePoint, h0]]
      simpa [planePoint] using (haxes (y := v 1) (hk 1)).1.2.symm
  have hγB : ∀ v ∈ B, Φ v ∈ γ.range → v 1 = 0 := fun v hv hmem => by
    obtain ⟨a, ha, e⟩ := (hball v hv).1.1.1 hmem
    obtain ⟨⟨h1, -⟩, h2, -⟩ := haxes (y := a) (by simpa [Real.dist_eq] using ha)
    rw [← h1] at e
    rw [hΦi (hball v hv).1.2 h2 e]
    simp [planePoint]
  have hδB : ∀ v ∈ B, Φ v ∈ δ.range → v 0 = 0 := fun v hv hmem => by
    obtain ⟨a, ha, e⟩ := (hball v hv).1.1.2 hmem
    obtain ⟨⟨-, h1⟩, -, h2⟩ := haxes (y := a) (by simpa [Real.dist_eq] using ha)
    rw [← h1] at e
    rw [hΦi (hball v hv).1.2 h2 e]
    simp [planePoint]
  -- the heights keep their signs on the halves of the disc
  have hsign : ∀ (k : Fin 2) (c : ℝ × ℝ → F) (d : SimpleClosedCurve (𝓡 2) F),
      IsAnnularBand (𝓡 2) c → (∀ w, c (w, 0) = d w) → range c ⊇ Φ '' B →
      (∀ v ∈ B, Φ v ∈ d.range → v k = 0) → ∀ v ∈ B, ∀ w ∈ B, 0 < v k * w k →
        (0 < bandHeight c (Φ v) ↔ 0 < bandHeight c (Φ w)) := by
    intro k c d hc hcore hcr hd v hv w hw hvw
    let H : Set (EuclideanSpace ℝ (Fin 2)) := B ∩ {z | 0 < v k * z k}
    have hH : IsPreconnected H :=
      ((convex_ball _ _).inter (convex_halfSpace_gt
        ((v k) • (PiLp.proj 2 (fun _ : Fin 2 => ℝ) k : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)
          |>.toLinearMap.isLinear) 0)).isPreconnected
    have hcont : ContinuousOn (fun z => bandHeight c (Φ z)) H := fun z hz => by
      obtain ⟨q, hq⟩ := hcr (mem_image_of_mem Φ hz.1)
      exact ((hq ▸ (hc.contMDiffAt_bandHeight q).continuousAt).comp
        (hΦc.continuousAt (P.open_source.mem_nhds (hball z hz.1).1.2))).continuousWithinAt
    have hne : ∀ z ∈ H, bandHeight c (Φ z) ≠ 0 := fun z hz e => by
      obtain ⟨q, hq⟩ := hcr (mem_image_of_mem Φ hz.1)
      rw [← hq, hc.bandHeight_apply] at e
      have := hd z hz.1 ⟨q.1, by rw [← hcore, ← e]; exact hq⟩
      simpa [this] using hz.2
    have hvH : v ∈ H := ⟨hv, mul_self_pos.2 (left_ne_zero_of_mul hvw.ne')⟩
    constructor <;> intro h <;> by_contra hle <;> rw [not_lt] at hle
    · obtain ⟨z, hz, e⟩ := hH.intermediate_value₂ (a := w) (b := v) ⟨hw, hvw⟩ hvH hcont
        continuousOn_const hle h.le
      exact hne z hz e
    · obtain ⟨z, hz, e⟩ := hH.intermediate_value₂ (a := v) (b := w) hvH ⟨hw, hvw⟩ hcont
        continuousOn_const hle h.le
      exact hne z hz e
  let quad : Bool → Bool → Set (EuclideanSpace ℝ (Fin 2)) := fun σ τ =>
    B ∩ ({v | 0 < sideSign σ * v 0} ∩ {v | 0 < sideSign τ * v 1})
  refine ⟨fun L R => Φ '' quad (R == pos) (L == pos), fun L R => ⟨?_, ?_⟩, ?_⟩
  · refine IsPreconnected.image ?_ Φ (hΦc.mono fun v hv => (hball v hv.1).1.2)
    refine ((convex_ball _ _).inter (Convex.inter ?_ ?_)).isPreconnected <;>
      exact convex_halfSpace_gt (LinearMap.isLinear ((sideSign _) •
        (PiLp.proj 2 (fun _ : Fin 2 => ℝ) _ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).toLinearMap)) 0
  · rintro _ ⟨v, hv, rfl⟩
    refine ⟨(hball v hv.1).2.1, ?_⟩
    rintro (h | h)
    · simpa [hγB v hv.1 h] using hv.2.2
    · simpa [hδB v hv.1 h] using hv.2.1
  have hpm : ∀ {G : ℝ → Prop}, (∀ᶠ h in 𝓝[≠] (0 : ℝ), G h) →
      ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ σ, G (sideSign σ * h) := fun {G} hG => by
    refine eventually_all.2 fun σ => ?_
    refine Tendsto.eventually (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩) hG
    · exact ((continuous_const.mul continuous_id).tendsto' (0 : ℝ) 0 (mul_zero _)).mono_left
        nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with h hh
      cases σ <;> simp [sideSign, ne_of_gt (show 0 < h from hh)]
  filter_upwards [hpm hfs, hpm hrs, Ioo_mem_nhdsGT hρ] with h hδh hγh hh L R
  have hsh : ∀ σ, |sideSign σ * h| < ρ := fun σ => by
    cases σ <;> simp [sideSign, abs_of_pos hh.1, hh.2]
  have hmemB : ∀ σ, planePoint (sideSign σ * h) 0 ∈ B ∧ planePoint 0 (sideSign σ * h) ∈ B :=
    fun σ => by
    simp [B, EuclideanSpace.norm_eq, planePoint, Fin.sum_univ_two, Real.sqrt_sq_eq_abs]
    exact (abs_mul _ _).symm.trans_lt (hsh σ)
  have haxv : ∀ σ, Φ (planePoint (sideSign σ * h) 0) = γ (t + sideSign σ * h) ∧
      Φ (planePoint 0 (sideSign σ * h)) = δ (u + sideSign σ * h) := fun σ =>
    (haxes (y := sideSign σ * h)
      (by simpa [Real.dist_eq] using (hsh σ).trans_le (min_le_right _ _))).1
  have hrange : range f ⊇ Φ '' B ∧ range r ⊇ Φ '' B :=
    ⟨image_subset_iff.2 fun v hv => (hball v hv).2.2.1,
      image_subset_iff.2 fun v hv => (hball v hv).2.2.2⟩
  -- the signs of the heights in the quarters
  have hfsign : ∀ v ∈ B, ∀ τ, 0 < sideSign τ * v 1 →
      (0 < bandHeight f (Φ v) ↔ (τ == pos) = true) := fun v hv τ hτ => by
    rw [hsign 1 f γ hf hfc hrange.1 hγB v hv _ (hmemB τ).2 (by
      simp only [planePoint]; cases τ <;> simp [sideSign] at hτ ⊢ <;> nlinarith [hh.1]),
      (haxv τ).2, hδh τ]
    cases τ <;> cases pos <;> simp [sideSign, hh.1, hh.1.le]
  have hrsign : ∀ v ∈ B, ∀ σ, 0 < sideSign σ * v 0 →
      (0 < bandHeight r (Φ v) ↔ (σ == pos) = true) := fun v hv σ hσ => by
    rw [hsign 0 r δ hr hrc hrange.2 hδB v hv _ (hmemB σ).1 (by
      simp only [planePoint]; cases σ <;> simp [sideSign] at hσ ⊢ <;> nlinarith [hh.1]),
      (haxv σ).1, hγh σ]
    cases σ <;> cases pos <;> simp [sideSign, hh.1, hh.1.le]
  have hnear : ∀ (c : ℝ × ℝ → F), IsAnnularBand (𝓡 2) c → ∀ (k : Fin 2) (σ b : Bool) (w : ℝ)
      (v₀ : EuclideanSpace ℝ (Fin 2)), v₀ ∈ B → 0 < sideSign σ * v₀ k → c (w, 0) = Φ v₀ →
      ∀ᶠ s in 𝓝[>] (0 : ℝ), ∃ v ∈ B, 0 < sideSign σ * v k ∧ c (w, sideSign b * s) = Φ v ∧
        (0 < bandHeight c (Φ v) ↔ b = true) ∧ bandHeight c (Φ v) ≠ 0 := by
    intro c hc k σ b w v₀ hv₀ hpos e
    have hU : IsOpen (B ∩ {v | 0 < sideSign σ * v k}) :=
      isOpen_ball.inter (isOpen_lt continuous_const
        (continuous_const.mul (PiLp.continuous_apply 2 _ k)))
    have ht : Tendsto (fun s => c (w, sideSign b * s)) (𝓝 0) (𝓝 (Φ v₀)) := by
      rw [← e]
      exact (hc.contMDiff.continuous.comp (continuous_const.prodMk
        (continuous_const.mul continuous_id))).tendsto' 0 _ (by simp)
    filter_upwards [nhdsWithin_le_nhds (ht.eventually
      ((hΦo _ (fun v hv => (hball v hv.1).1.2) hU).mem_nhds ⟨v₀, ⟨hv₀, hpos⟩, rfl⟩)),
      self_mem_nhdsWithin] with s ⟨v, hv, hve⟩ (hs : 0 < s)
    refine ⟨v, hv.1, hv.2, hve.symm, ?_⟩
    rw [hve, hc.bandHeight_apply]
    cases b <;> simp [sideSign, hs, hs.le, hs.ne']
  constructor
  · filter_upwards [hnear f hf 0 (R == pos) L _ _ (hmemB (R == pos)).1
      (by simp [planePoint]; cases R <;> cases pos <;> simp [sideSign, hh.1])
      ((hfc _).trans (haxv _).1.symm)] with s ⟨v, hvB, hvk, hve, hvs, hvne⟩
    have hv1 : v 1 ≠ 0 := fun e => by
      obtain ⟨w, hw⟩ := (haxis v hvB).1 e
      exact hvne (by rw [← hw, ← hfc, hf.bandHeight_apply])
    refine ⟨v, ⟨hvB, hvk, ?_⟩, hve.symm⟩
    obtain ⟨τ, hτ⟩ : ∃ τ, 0 < sideSign τ * v 1 :=
      (lt_or_gt_of_ne hv1).elim (fun h1 => ⟨false, by simpa [sideSign] using h1⟩)
        fun h1 => ⟨true, by simpa [sideSign] using h1⟩
    obtain rfl : τ = (L == pos) := by
      have := (hfsign v hvB τ hτ).symm.trans hvs
      revert this
      cases τ <;> cases L <;> cases pos <;> decide
    exact hτ
  · filter_upwards [hnear r hr 1 (L == pos) R _ _ (hmemB (L == pos)).2
      (by simp [planePoint]; cases L <;> cases pos <;> simp [sideSign, hh.1])
      ((hrc _).trans (haxv _).2.symm)] with s ⟨v, hvB, hvk, hve, hvs, hvne⟩
    have hv0 : v 0 ≠ 0 := fun e => by
      obtain ⟨w, hw⟩ := (haxis v hvB).2 e
      exact hvne (by rw [← hw, ← hrc, hr.bandHeight_apply])
    refine ⟨v, ⟨hvB, ?_, hvk⟩, hve.symm⟩
    obtain ⟨τ, hτ⟩ : ∃ τ, 0 < sideSign τ * v 0 :=
      (lt_or_gt_of_ne hv0).elim (fun h1 => ⟨false, by simpa [sideSign] using h1⟩)
        fun h1 => ⟨true, by simpa [sideSign] using h1⟩
    obtain rfl : τ = (R == pos) := by
      have := (hrsign v hvB τ hτ).symm.trans hvs
      revert this
      cases τ <;> cases R <;> cases pos <;> decide
    exact hτ

end Canon
