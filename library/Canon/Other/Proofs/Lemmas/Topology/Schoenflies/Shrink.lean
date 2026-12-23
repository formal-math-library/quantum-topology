import Canon.Other.Proofs.Lemmas.Topology.Schoenflies.Side
import Canon.Other.Proofs.Lemmas.Topology.TwoFibres
import Mathlib.Topology.Maps.Proper.CompactlyGenerated

/-!
# The inside of a bicollared sphere can be shrunk

Seen from a point of the sphere by inversion, the collar gives a map with two non-trivial fibres,
so Brown's lemma applies to the bounded side.
-/

noncomputable section

open Set Metric Filter Topology

namespace Canon.Schoenflies

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- The inside of a bicollared sphere is made arbitrarily small by homeomorphisms supported near
it. -/
theorem exists_shrink_inside {c : sphere (0 : E) 1 × Ioo (-1 : ℝ) 1 → E} (hc : IsOpenEmbedding c)
    {g : E → ℝ} (hg : Continuous g) (hgc : ∀ p, g (c p) = ramp p.2) (hgabs : ∀ x, |g x| ≤ 1)
    (hgr : ∀ x, |g x| < 1 → x ∈ range c) (hbdd : Bornology.IsBounded {x | g x < 1})
    (q : sphere (0 : E) 1) {U : Set E} (hU : IsOpen U) (hAU : {x | g x = -1} ⊆ U) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ ψ : E ≃ₜ E, (∀ x ∉ U, ψ x = x) ∧
      ∀ x ∈ {x | g x = -1}, ∀ y ∈ {x | g x = -1}, dist (ψ x) (ψ y) < ε := by
  classical
  set p := c (q, ⟨0, by simp⟩) with hp_def
  have hq : ‖(q : E)‖ = 1 := mem_sphere_zero_iff_norm.1 q.2
  have hgp : g p = 0 := (hgc _).trans ramp_zero
  have : Nonempty (sphere (0 : E) 1 × Ioo (-1 : ℝ) 1) := ⟨(q, ⟨0, by simp⟩)⟩
  let e := hc.toOpenPartialHomeomorph c
  let u : E → E := fun x ↦ ((e.symm x).1 : E)
  have hu : ContinuousOn u (range c) := by
    have := e.continuousOn_symm
    rw [show e.target = range c by simp [e]] at this
    exact continuous_subtype_val.comp_continuousOn (continuous_fst.comp_continuousOn this)
  have huc : ∀ r, u (c r) = r.1 := fun r ↦ by
    simp only [u, e]
    rw [hc.toOpenPartialHomeomorph_left_inv]
  have hunorm : ∀ x, ‖u x‖ = 1 := fun x ↦ mem_sphere_zero_iff_norm.1 (e.symm x).1.2
  -- recover a point of the collar from its two coordinates
  have hmid : ∀ x, |g x| < 1 → x = c ((e.symm x).1, cutOff (g x / 2)) := fun x hx ↦ by
    obtain ⟨r, rfl⟩ := hgr x hx
    rw [hgc] at hx ⊢
    obtain ⟨h₁, h₂⟩ := ramp_of_lt hx
    rw [h₂, mul_div_cancel_left₀ _ two_ne_zero, cutOff_apply h₁.le]
    simp [e, hc.toOpenPartialHomeomorph_left_inv]
  set C := c '' (univ ×ˢ (cutOff '' Icc (-(1 / 2) : ℝ) (1 / 2))) with hC_def
  have hC : IsCompact C :=
    (isCompact_univ.prod (isCompact_Icc.image continuous_cutOff)).image hc.continuous
  have hCmid : ∀ x, |g x| < 1 → x ∈ C := fun x hx ↦ by
    obtain ⟨h₁, h₂⟩ := abs_lt.1 hx
    exact ⟨_, ⟨mem_univ _, mem_image_of_mem cutOff (mem_Icc.2 ⟨by linarith, by linarith⟩)⟩,
      (hmid x hx).symm⟩
  let num : E → ℝ → E := fun v s ↦ (1 + s) • v - (1 - s) • (q : E)
  have hnum : ∀ v s, ‖v‖ = 1 → |s| ≤ 1 → num v s = 0 → s = 0 ∧ v = (q : E) := by
    intro v s hv hs h
    rw [abs_le] at hs
    have h' : (1 + s) • v = (1 - s) • (q : E) := sub_eq_zero.1 h
    have := congrArg norm h'
    rw [norm_smul, norm_smul, hv, hq, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)] at this
    have hs0 : s = 0 := by linarith
    subst hs0
    simpa using h'
  let K : E → ℝ → E := fun v s ↦ (1 - s) • inv₁ (num v s)
  have hinvnegq : inv₁ (-(q : E)) = -(q : E) := by simp [inv₁, hq]
  have hK₁ : ∀ v, K v 1 = 0 := fun v ↦ by simp [K]
  have hK₂ : ∀ v, K v (-1) = -(q : E) := fun v ↦ by
    have : num v (-1) = (1 / 2 : ℝ)⁻¹ • -(q : E) := by simp [num]; norm_num
    simp only [K, this, inv₁_smul (by norm_num : (0 : ℝ) < 1 / 2), hinvnegq, smul_smul]
    norm_num
  let G : E → E := fun x ↦
    if x ∈ range c then K (u x) (g x) else if 0 < g x then 0 else -(q : E)
  have hG₁ : ∀ x, g x = 1 → G x = 0 := fun x hx ↦ by
    simp only [G, hx, hK₁]
    split <;> simp
  have hG₂ : ∀ x, g x = -1 → G x = -(q : E) := fun x hx ↦ by
    simp only [G, hx, hK₂]
    split <;> simp
  have hoff : ∀ x ∉ range c, g x = 1 ∨ g x = -1 := fun x hx ↦ by
    have : ¬ |g x| < 1 := fun h ↦ hx (hgr x h)
    exact eq_or_eq_neg_of_abs_eq (le_antisymm (hgabs x) (not_lt.1 this))
  have hcases : ∀ x, g x = 1 ∨ g x = -1 ∨ |g x| < 1 := fun x ↦ by
    rcases (hgabs x).lt_or_eq with h | h
    · exact Or.inr (Or.inr h)
    · exact (eq_or_eq_neg_of_abs_eq h).imp_right Or.inl
  have hGmid : ∀ x, |g x| < 1 → G x = K (u x) (g x) := fun x hx ↦ if_pos (hgr x hx)
  have hne_num : ∀ x, x ∈ range c → x ≠ p → num (u x) (g x) ≠ 0 := by
    intro x hx hxp h
    obtain ⟨h0, hv⟩ := hnum _ _ (hunorm x) (hgabs x) h
    refine hxp ?_
    rw [hmid x (by rw [h0]; norm_num), h0, hp_def]
    exact congrArg c (Prod.ext (Subtype.ext hv) (Subtype.ext (by simpa using coe_cutOff (t := 0) (by norm_num))))
  have hGc : ∀ x, x ≠ p → ContinuousAt G x := by
    intro x hxp
    by_cases hx : x ∈ range c
    · have hu' : ContinuousAt u x := hu.continuousAt (hc.isOpen_range.mem_nhds hx)
      have hn : ContinuousAt (fun x ↦ num (u x) (g x)) x := by
        simp only [num]
        exact ((continuousAt_const.add hg.continuousAt).smul hu').sub
          ((continuousAt_const.sub hg.continuousAt).smul continuousAt_const)
      exact ((continuousAt_const.sub hg.continuousAt).smul
        (ContinuousAt.comp (g := inv₁) (f := fun x ↦ num (u x) (g x))
          (continuousAt_inv₁ (hne_num x hx hxp)) hn)).congr
        (eventuallyEq_of_mem (hc.isOpen_range.mem_nhds hx) fun z hz ↦ (if_pos hz).symm)
    · have hxC : x ∉ C := fun h ↦ hx (image_subset_range _ _ h)
      refine (continuousAt_const (y := G x)).congr (Filter.EventuallyEq.symm ?_)
      rcases hoff x hx with h | h
      · filter_upwards [hC.isClosed.isOpen_compl.mem_nhds hxC, hg.continuousAt.eventually_mem
          (isOpen_Ioi.mem_nhds (show (0 : ℝ) < g x by rw [h]; norm_num))] with z hz hz'
        rw [hG₁ x h]
        refine hG₁ z (((hcases z).resolve_right ?_))
        rintro (e | e)
        · rw [e] at hz'; exact absurd hz' (by norm_num)
        · exact hz (hCmid z e)
      · filter_upwards [hC.isClosed.isOpen_compl.mem_nhds hxC, hg.continuousAt.eventually_mem
          (isOpen_Iio.mem_nhds (show g x < (0 : ℝ) by rw [h]; norm_num))] with z hz hz'
        rw [hG₂ x h]
        refine hG₂ z (((hcases z).resolve_left ?_).resolve_right fun e ↦ hz (hCmid z e))
        exact fun e ↦ by rw [e] at hz'; exact absurd hz' (by norm_num)
  -- the two special values are taken only on the two sides
  let r₁ : ℝ → ℝ := fun s ↦ (1 + s) / (1 - s)
  have hlift : ∀ x, |g x| < 1 → x ≠ p →
      (q : E) + inv₁ (G x) = r₁ (g x) • u x ∧ 0 < r₁ (g x) ∧ G x ≠ 0 := by
    intro x hx hxp
    obtain ⟨h₁, h₂⟩ := abs_lt.1 hx
    have hpos : (0 : ℝ) < 1 - g x := by linarith
    have hz := hne_num x (hgr x hx) hxp
    refine ⟨?_, div_pos (by linarith) hpos, ?_⟩
    · have := inv₁_smul (inv_pos.2 hpos) (inv₁ (num (u x) (g x)))
      rw [inv_inv, inv₁_inv₁] at this
      rw [hGmid x hx, this]
      simp only [num, r₁, smul_sub, smul_smul]
      rw [inv_mul_cancel₀ hpos.ne', one_smul, inv_mul_eq_div]
      abel
    · rw [hGmid x hx]
      exact smul_ne_zero hpos.ne' (mt inv₁_eq_zero.1 hz)
  have hG0 : ∀ x, x ≠ p → (G x = 0 ↔ g x = 1) := fun x hxp ↦ by
    refine ⟨fun h ↦ ?_, hG₁ x⟩
    rcases hcases x with e | e | e
    · exact e
    · rw [hG₂ x e, neg_eq_zero] at h
      rw [h, norm_zero] at hq
      exact absurd hq zero_ne_one
    · exact absurd h (hlift x e hxp).2.2
  have hGq : ∀ x, x ≠ p → (G x = -(q : E) ↔ g x = -1) := fun x hxp ↦ by
    refine ⟨fun h ↦ ?_, hG₂ x⟩
    rcases hcases x with e | e | e
    · rw [hG₁ x e, eq_comm, neg_eq_zero] at h
      rw [h, norm_zero] at hq
      exact absurd hq zero_ne_one
    · exact e
    · obtain ⟨he, hr, -⟩ := hlift x e hxp
      rw [h, hinvnegq, add_neg_cancel, eq_comm, smul_eq_zero] at he
      refine absurd (hunorm x) ?_
      rw [he.resolve_left hr.ne', norm_zero]
      exact zero_ne_one
  -- the inverse off the two values
  let ν : E → sphere (0 : E) 1 := fun y ↦ if hy : y = 0 then q else
    ⟨‖y‖⁻¹ • y, mem_sphere_zero_iff_norm.2 (norm_smul_inv_norm hy)⟩
  have hν : ∀ y, y ≠ 0 → (ν y : E) = ‖y‖⁻¹ • y := fun y hy ↦ by simp [ν, hy]
  have hνc : ∀ y, y ≠ 0 → ContinuousAt ν y := fun y hy ↦ by
    rw [Topology.IsInducing.subtypeVal.continuousAt_iff]
    refine ContinuousAt.congr ((continuous_norm.continuousAt.inv₀
      (norm_ne_zero_iff.2 hy)).smul continuousAt_id) ?_
    filter_upwards [isOpen_ne.mem_nhds hy] with z hz
    exact (hν z hz).symm
  let sOf : E → ℝ := fun w ↦ (‖(q : E) + inv₁ w‖ - 1) / (‖(q : E) + inv₁ w‖ + 1)
  let Gi : E → E := fun w ↦ c (ν ((q : E) + inv₁ w), cutOff (sOf w / 2))
  have hy₀ : ∀ w, w ≠ -(q : E) → (q : E) + inv₁ w ≠ 0 := fun w hw h ↦ hw (by
    rw [← inv₁_inv₁ w, eq_neg_of_add_eq_zero_right h, hinvnegq])
  have hsOf : ∀ w, w ≠ -(q : E) → |sOf w| < 1 := fun w hw ↦ by
    have : 0 < ‖(q : E) + inv₁ w‖ := norm_pos_iff.2 (hy₀ w hw)
    rw [abs_lt]
    simp only [sOf]
    constructor
    · rw [lt_div_iff₀ (by linarith)]
      linarith
    · rw [div_lt_one (by linarith)]
      linarith
  have hGi : ∀ w, w ≠ -(q : E) → g (Gi w) = sOf w ∧ u (Gi w) = ν ((q : E) + inv₁ w) :=
    fun w hw ↦ by
      refine ⟨?_, huc _⟩
      have hle : |sOf w / 2| ≤ 1 / 2 := by
        rw [abs_div, abs_of_pos (zero_lt_two' ℝ)]
        linarith [hsOf w hw]
      rw [show g (Gi w) = ramp (cutOff (sOf w / 2) : ℝ) from hgc _, coe_cutOff hle,
        ramp_of_abs_le hle]
      ring
  have hGiright : ∀ w, w ≠ -(q : E) → w ≠ 0 → Gi w ≠ p ∧ G (Gi w) = w := by
    intro w hwq hw
    obtain ⟨hs, hu₁⟩ := hGi w hwq
    have hy := hy₀ w hwq
    set R := ‖(q : E) + inv₁ w‖ with hR
    have hRpos : 0 < R := norm_pos_iff.2 hy
    refine ⟨fun h ↦ hw ?_, ?_⟩
    · rw [h] at hs hu₁
      rw [hgp] at hs
      have hR1 : R = 1 := by
        have := hs.symm
        simp only [sOf, div_eq_zero_iff] at this
        rcases this with e | e <;> linarith
      have : (q : E) = (q : E) + inv₁ w := by
        rw [hν _ hy, ← hR, hR1, inv_one, one_smul, hp_def, huc] at hu₁
        exact hu₁
      exact inv₁_eq_zero.1 (left_eq_add.1 this)
    · rw [hGmid _ (hs ▸ hsOf w hwq)]
      have hnum' : num (u (Gi w)) (g (Gi w)) = (2 / (R + 1)) • inv₁ w := by
        simp only [num, hs, hu₁, hν _ hy, ← hR, sOf, smul_smul]
        rw [show (1 + (R - 1) / (R + 1)) * R⁻¹ = 2 / (R + 1) by field_simp; ring,
          show 1 - (R - 1) / (R + 1) = 2 / (R + 1) by field_simp; ring, ← smul_sub,
          add_sub_cancel_left]
      have hm : (1 - sOf w) = 2 / (R + 1) := by simp only [sOf, ← hR]; field_simp; ring
      have h2 : (0 : ℝ) < 2 / (R + 1) := by positivity
      have := inv₁_smul (inv_pos.2 h2) (inv₁ w)
      rw [inv_inv, inv₁_inv₁] at this
      simp only [K]
      rw [hnum', hs, hm, this, smul_smul, mul_inv_cancel₀ h2.ne', one_smul]
  have hGileft : ∀ x, |g x| < 1 → x ≠ p → Gi (G x) = x := by
    intro x hx hxp
    obtain ⟨he, hr, -⟩ := hlift x hx hxp
    have hν' : ν ((q : E) + inv₁ (G x)) = (e.symm x).1 := by
      refine Subtype.ext ?_
      rw [he, hν _ (smul_ne_zero hr.ne' fun h ↦ by
        have := hunorm x
        rw [h, norm_zero] at this
        exact zero_ne_one this), norm_smul, hunorm, mul_one, Real.norm_eq_abs, abs_of_pos hr,
        smul_smul, inv_mul_cancel₀ hr.ne', one_smul]
    have hsOf' : sOf (G x) = g x := by
      obtain ⟨h₁, h₂⟩ := abs_lt.1 hx
      simp only [sOf, he, norm_smul, hunorm, mul_one, Real.norm_eq_abs, abs_of_pos hr, r₁]
      field_simp
      ring
    calc Gi (G x) = c ((e.symm x).1, cutOff (g x / 2)) := by simp only [Gi, hν', hsOf']
      _ = x := (hmid x hx).symm
  -- the map with two fibres
  let J : E → E := fun y ↦ p + inv₁ y
  have hJp : ∀ y, y ≠ 0 → J y ≠ p := fun y hy h ↦ hy (inv₁_eq_zero.1 (add_eq_left.1 h))
  have hJc : ∀ y, y ≠ 0 → ContinuousAt J y := fun y hy ↦
    continuousAt_const.add (continuousAt_inv₁ hy)
  let F : E → E := fun y ↦ if y = 0 then 0 else G (J y)
  let Finv : E → E := fun w ↦ inv₁ (Gi w - p)
  obtain ⟨M, hM⟩ := hbdd.subset_closedBall (0 : E)
  have hfar : ∀ y, y ≠ 0 → ‖y‖ < (|M| + ‖p‖ + 1)⁻¹ → g (J y) = 1 := by
    intro y hy hlt
    refine le_antisymm (abs_le.1 (hgabs _)).2 (not_lt.1 fun h ↦ ?_)
    have h₁ := mem_closedBall_zero_iff.1 (hM h)
    have h₂ : ‖y‖⁻¹ ≤ ‖J y‖ + ‖p‖ := by
      rw [← norm_inv₁, show inv₁ y = J y - p by simp [J]]
      exact norm_sub_le _ _
    have h₃ : |M| + ‖p‖ + 1 < ‖y‖⁻¹ :=
      (lt_inv_comm₀ (norm_pos_iff.2 hy) (by positivity)).1 hlt
    linarith [le_abs_self M]
  have hF : ∀ y, y ≠ 0 → F y = G (J y) := fun y hy ↦ if_neg hy
  have hFc : Continuous F := continuous_iff_continuousAt.2 fun y ↦ by
    rcases eq_or_ne y 0 with rfl | hy
    · refine (continuousAt_const (y := (0 : E))).congr (Filter.EventuallyEq.symm ?_)
      filter_upwards [ball_mem_nhds (0 : E) (inv_pos.2 (by positivity : 0 < |M| + ‖p‖ + 1))]
        with z hz
      rcases eq_or_ne z 0 with rfl | hz'
      · exact if_pos rfl
      · rw [hF z hz', hG₁ _ (hfar z hz' (mem_ball_zero_iff.1 hz))]
    · exact (ContinuousAt.comp (g := G) (f := J) (hGc _ (hJp y hy)) (hJc y hy)).congr
        (eventuallyEq_of_mem (isOpen_ne.mem_nhds hy) fun z hz ↦ (hF z hz).symm)
  have hproper : IsProperMap F := by
    refine isProperMap_iff_tendsto_cocompact.2 ⟨hFc, ?_⟩
    rw [← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
    have hev : ∀ᶠ y in Bornology.cobounded E, y ≠ 0 := by
      filter_upwards [tendsto_norm_cobounded_atTop.eventually (eventually_gt_atTop 0)] with y hy
      exact norm_pos_iff.1 hy
    have hJlim : Tendsto J (Bornology.cobounded E) (𝓝[≠] p) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, hev.mono fun y hy ↦ hJp y hy⟩
      have h₁ : Tendsto (fun y : E ↦ ‖inv₁ y‖) (Bornology.cobounded E) (𝓝 0) := by
        simp only [norm_inv₁]
        exact tendsto_norm_cobounded_atTop.inv_tendsto_atTop
      simpa using (tendsto_zero_iff_norm_tendsto_zero.2 h₁).const_add p
    have hGlim : Tendsto (fun x ↦ ‖G x‖) (𝓝[≠] p) atTop := by
      have hpr : ∀ᶠ x in 𝓝[≠] p, x ∈ range c ∧ x ≠ p := eventually_nhdsWithin_iff.2
        ((hc.isOpen_range.eventually_mem (show p ∈ range c from mem_range_self _)).mono
          fun x hx hne ↦ ⟨hx, hne⟩)
      have hn : ContinuousAt (fun x ↦ ‖num (u x) (g x)‖) p := by
        simp only [num]
        exact (((continuousAt_const.add hg.continuousAt).smul
          (hu.continuousAt (hc.isOpen_range.mem_nhds (mem_range_self _)))).sub
          ((continuousAt_const.sub hg.continuousAt).smul continuousAt_const)).norm
      have hn0 : ‖num (u p) (g p)‖ = 0 := by
        simp [num, hgp, show u p = (q : E) from huc _]
      have h₁ : Tendsto (fun x ↦ ‖num (u x) (g x)‖) (𝓝[≠] p) (𝓝[>] 0) :=
        tendsto_nhdsWithin_iff.2 ⟨hn0 ▸ hn.tendsto.mono_left nhdsWithin_le_nhds,
          hpr.mono fun x hx ↦ norm_pos_iff.2 (hne_num x hx.1 hx.2)⟩
      have h₂ : Tendsto (fun x ↦ |1 - g x|) (𝓝[≠] p) (𝓝 1) := by
        have := ((continuous_const (y := (1 : ℝ))).sub hg).abs.tendsto p
        rw [Pi.sub_apply, hgp, sub_zero, abs_one] at this
        exact this.mono_left nhdsWithin_le_nhds
      refine (h₂.pos_mul_atTop one_pos (tendsto_inv_nhdsGT_zero.comp h₁)).congr'
        (hpr.mono fun x hx ↦ ?_)
      simp only [Function.comp_apply, G, if_pos hx.1, K, norm_smul, norm_inv₁, Real.norm_eq_abs]
    exact (hGlim.comp hJlim).congr' (hev.mono fun y hy ↦ by simp [hF y hy])
  set A := {y : E | y ≠ 0 ∧ g (J y) = -1}
  set B := {y : E | y = 0 ∨ g (J y) = 1}
  have hq0 : -(q : E) ≠ 0 := neg_ne_zero.2 (ne_of_mem_sphere q.2 one_ne_zero)
  have htwo : IsTwoFibreMap F Finv A B (-(q : E)) 0 := by
    refine ⟨hFc, hproper.isClosedMap, hq0, fun y ↦ ?_, fun y ↦ ?_, ?_, fun y hyA hyB ↦ ?_,
      fun w hwq hw ↦ ?_⟩
    · rcases eq_or_ne y 0 with rfl | hy
      · simp [F, A, hq0.symm]
      · rw [hF y hy, hGq _ (hJp y hy)]
        exact ⟨fun h ↦ ⟨hy, h⟩, fun h ↦ h.2⟩
    · rcases eq_or_ne y 0 with rfl | hy
      · simp [F, B]
      · rw [hF y hy, hG0 _ (hJp y hy)]
        exact ⟨Or.inr, fun h ↦ h.resolve_left hy⟩
    · intro w hw
      simp only [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or] at hw
      have hy := hy₀ w hw.1
      have hadd : ContinuousAt (fun w : E ↦ (q : E) + inv₁ w) w :=
        continuousAt_const.add (continuousAt_inv₁ hw.2)
      have hs : ContinuousAt sOf w := (hadd.norm.sub continuousAt_const).div
        (hadd.norm.add continuousAt_const) (by positivity)
      have hGic : ContinuousAt Gi w := hc.continuous.continuousAt.comp
        ((ContinuousAt.comp (g := ν) (f := fun w ↦ (q : E) + inv₁ w) (hνc _ hy) hadd).prodMk
          (continuous_cutOff.continuousAt.comp (hs.div_const 2)))
      exact (ContinuousAt.comp (g := inv₁) (f := fun w ↦ Gi w - p)
        (continuousAt_inv₁ (sub_ne_zero.2 (hGiright w hw.1 hw.2).1))
        (hGic.sub continuousAt_const)).continuousWithinAt
    · have hy : y ≠ 0 := fun h ↦ hyB (Or.inl h)
      have hmidJ : |g (J y)| < 1 := by
        rcases hcases (J y) with e | e | e
        · exact absurd (Or.inr e) hyB
        · exact absurd ⟨hy, e⟩ hyA
        · exact e
      simp only [Finv, hF y hy, hGileft _ hmidJ (hJp y hy)]
      simp [J, inv₁_inv₁]
    · obtain ⟨h₁, h₂⟩ := hGiright w hwq hw
      rw [hF _ (mt inv₁_eq_zero.1 (sub_ne_zero.2 h₁))]
      simp only [J, inv₁_inv₁, add_sub_cancel, h₂]
  have hAc : IsCompact A := by
    have : A = F ⁻¹' {-(q : E)} := Set.ext fun y ↦ (htwo.mem_left y).symm
    exact this ▸ hproper.isCompact_preimage isCompact_singleton
  -- back to the original coordinates
  set U₁ := U ∩ {x | g x < -(1 / 2)}
  have hU₁ : IsOpen U₁ := hU.inter (isOpen_lt hg continuous_const)
  have hcl : ∀ x ∈ closure U₁, x ≠ p := by
    intro x hx h
    have : g x ≤ -(1 / 2) :=
      closure_minimal (fun z hz ↦ le_of_lt hz.2) (isClosed_le hg continuous_const) hx
    rw [h, hgp] at this
    norm_num at this
  have hU₁c : IsCompact (closure U₁) := (hbdd.subset fun x hx ↦
    lt_trans hx.2 (by norm_num : (-(1 / 2) : ℝ) < 1)).isCompact_closure
  set Kc := (fun x ↦ inv₁ (x - p)) '' closure U₁
  have hKc : IsCompact Kc := hU₁c.image_of_continuousOn fun x hx ↦
    (ContinuousAt.comp (g := inv₁) (f := fun x ↦ x - p) (continuousAt_inv₁
      (sub_ne_zero.2 (hcl x hx))) (by fun_prop)).continuousWithinAt
  have hKc0 : ∀ y ∈ Kc, y ≠ 0 := by
    rintro _ ⟨x, hx, rfl⟩
    exact mt inv₁_eq_zero.1 (sub_ne_zero.2 (hcl x hx))
  obtain ⟨δ, hδ, hunif⟩ := Metric.uniformContinuousOn_iff.1
    (hKc.uniformContinuousOn_of_continuous fun y hy ↦ (hJc y (hKc0 y hy)).continuousWithinAt) ε hε
  set U' := {y : E | y ≠ 0 ∧ J y ∈ U₁}
  have hU' : IsOpen U' := isOpen_iff_mem_nhds.2 fun y hy ↦
    Filter.inter_mem (isOpen_ne.mem_nhds hy.1) ((hJc y hy.1).preimage_mem_nhds (hU₁.mem_nhds hy.2))
  have hU'Kc : U' ⊆ Kc := fun y hy ↦ ⟨J y, subset_closure hy.2, by simp [J, inv₁_inv₁]⟩
  obtain ⟨ψ', hψ'off, hψ'A⟩ := htwo.exists_shrink hAc hU'
    (fun y hy ↦ ⟨hy.1, hAU hy.2, by
      show g (J y) < _
      rw [hy.2]; norm_num⟩) hδ
  let Ω : Set E := {y | y ≠ 0}
  let Ω' : Set E := {x | x ≠ p}
  let jh : Ω ≃ₜ Ω' :=
    { toFun := fun y ↦ ⟨J y, hJp y y.2⟩
      invFun := fun x ↦ ⟨inv₁ (x - p), mt inv₁_eq_zero.1 (sub_ne_zero.2 x.2)⟩
      left_inv := fun y ↦ Subtype.ext (by simp [J, inv₁_inv₁])
      right_inv := fun x ↦ Subtype.ext (by simp [J, inv₁_inv₁])
      continuous_toFun := Continuous.subtype_mk (continuous_iff_continuousAt.2 fun y : Ω ↦
        ContinuousAt.comp (g := J) (f := fun y : Ω ↦ (y : E)) (hJc y.1 y.2)
          continuousAt_subtype_val) _
      continuous_invFun := Continuous.subtype_mk (continuous_iff_continuousAt.2 fun x ↦
        ContinuousAt.comp (g := inv₁) (f := fun x : Ω' ↦ (x : E) - p)
          (continuousAt_inv₁ (sub_ne_zero.2 x.2))
          (continuousAt_subtype_val.sub continuousAt_const)) _ }
  let j : Ω → E := Subtype.val ∘ jh
  have hj : IsOpenEmbedding j :=
    (isOpen_ne.isOpenEmbedding_subtypeVal).comp jh.isOpenEmbedding
  have h0 : ψ' 0 = 0 := hψ'off 0 fun h ↦ h.1 rfl
  let r' : Ω ≃ₜ Ω := ψ'.subtype fun y ↦ by
    change y ≠ 0 ↔ ψ' y ≠ 0
    rw [not_iff_not]
    exact ⟨fun h ↦ h ▸ h0, fun h ↦ ψ'.injective (h.trans h0.symm)⟩
  have hK' : IsCompact {y : Ω | y.1 ∈ Kc} := by
    rw [Subtype.isCompact_iff]
    convert hKc
    ext y
    exact ⟨fun ⟨z, hz, hzy⟩ ↦ hzy ▸ hz, fun hy ↦ ⟨⟨y, hKc0 y hy⟩, hy, rfl⟩⟩
  obtain ⟨ψ, hψj, hψoff⟩ := exists_homeomorph_extend hj r' hK' fun y hy ↦
    Subtype.ext (hψ'off y fun h ↦ hy (hU'Kc h))
  refine ⟨ψ, fun x hx ↦ ?_, fun x hx y hy ↦ ?_⟩
  · by_cases hxj : x ∈ range j
    · obtain ⟨y, rfl⟩ := hxj
      rw [hψj]
      exact congrArg j (Subtype.ext (hψ'off y fun h ↦ hx h.2.1))
    · exact hψoff x fun h ↦ hxj (image_subset_range _ _ h)
  · have key : ∀ x, g x = -1 → ∃ y ∈ A, ψ x = J (ψ' y) ∧ ψ' y ∈ Kc := by
      intro x hx
      have hxp : x ≠ p := fun h ↦ by
        rw [h, hgp] at hx
        norm_num at hx
      have hy0 : inv₁ (x - p) ≠ 0 := mt inv₁_eq_zero.1 (sub_ne_zero.2 hxp)
      have hxj : j ⟨inv₁ (x - p), hy0⟩ = x := by simp [j, jh, J, inv₁_inv₁]
      have hyA : inv₁ (x - p) ∈ A := ⟨hy0, by simpa [J, inv₁_inv₁] using hx⟩
      refine ⟨_, hyA, ?_, hU'Kc (by_contra fun h ↦ h ?_)⟩
      · conv_lhs => rw [← hxj, hψj]
        rfl
      · rw [ψ'.injective (hψ'off _ h)]
        refine ⟨hy0, hAU ?_, ?_⟩
        · simpa [J, inv₁_inv₁] using hx
        · show g (J _) < _
          rw [hyA.2]
          norm_num
    obtain ⟨a, haA, ha, haK⟩ := key x hx
    obtain ⟨b, hbA, hb, hbK⟩ := key y hy
    rw [ha, hb]
    exact hunif _ haK _ hbK (hψ'A a haA b hbA)

end Canon.Schoenflies
