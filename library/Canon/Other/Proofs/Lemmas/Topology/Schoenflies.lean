import Canon.Other.Proofs.Lemmas.Topology.Schoenflies.Shrink

/-!
# The generalised Schoenflies theorem

Brown's theorem: in a finite dimensional normed space of dimension at least two a sphere with a
bicollar is the frontier of a closed ball, whose inside and outside are connected.
-/

noncomputable section

open Set Metric Filter Topology

namespace Canon

open Schoenflies

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- The generalised Schoenflies theorem of Brown: a bicollared sphere is the frontier of a closed
ball. The inside and the outside of the ball are preconnected, and the ball is the closure of its
inside. -/
theorem exists_ball_of_collar (hrank : 1 < Module.rank ℝ E)
    {c : sphere (0 : E) 1 × Ioo (-1 : ℝ) 1 → E} (hc : IsOpenEmbedding c) :
    ∃ B : Set E, IsCompact B ∧ frontier B = range (fun u ↦ c (u, ⟨0, by simp⟩)) ∧
      IsPreconnected (interior B) ∧ IsPreconnected Bᶜ ∧ closure (interior B) = B ∧
      ∃ φ : B ≃ₜ closedBall (0 : E) 1, ∀ x : B, ‖(φ x : E)‖ = 1 ↔ (x : E) ∈ frontier B := by
  classical
  obtain ⟨c', g, hc', hc'0, hg, hgc, hgabs, hgr, hbdd⟩ := exists_side hrank hc
  have hsphere := isConnected_sphere hrank (0 : E) zero_le_one
  obtain ⟨u₀, hu₀⟩ := hsphere.nonempty
  have : PreconnectedSpace (sphere (0 : E) 1) :=
    Subtype.preconnectedSpace hsphere.isPreconnected
  have : Nonempty (sphere (0 : E) 1 × Ioo (-1 : ℝ) 1) := ⟨(⟨u₀, hu₀⟩, ⟨0, by simp⟩)⟩
  let e := hc'.toOpenPartialHomeomorph c'
  let u : E → E := fun x ↦ ((e.symm x).1 : E)
  have hu : ContinuousOn u (range c') := by
    have := e.continuousOn_symm
    rw [show e.target = range c' by simp [e]] at this
    exact continuous_subtype_val.comp_continuousOn (continuous_fst.comp_continuousOn this)
  have huc : ∀ r, u (c' r) = r.1 := fun r ↦ by
    simp only [u, e]
    rw [hc'.toOpenPartialHomeomorph_left_inv]
  have hunorm : ∀ x, ‖u x‖ = 1 := fun x ↦ mem_sphere_zero_iff_norm.1 (e.symm x).1.2
  have hmid : ∀ x, |g x| < 1 → x = c' ((e.symm x).1, cutOff (g x / 2)) := fun x hx ↦ by
    obtain ⟨r, rfl⟩ := hgr x hx
    rw [hgc] at hx ⊢
    obtain ⟨h₁, h₂⟩ := ramp_of_lt hx
    rw [h₂, mul_div_cancel_left₀ _ two_ne_zero, cutOff_apply h₁.le]
    simp [e, hc'.toOpenPartialHomeomorph_left_inv]
  -- the points of the collar at height `s / 2`
  have hlevel : ∀ (v : sphere (0 : E) 1) (s : ℝ), |s| ≤ 1 →
      g (c' (v, cutOff (s / 2))) = s := fun v s hs ↦ by
    have hle : |s / 2| ≤ 1 / 2 := by rw [abs_div, abs_of_pos (zero_lt_two' ℝ)]; linarith
    rw [hgc]
    change ramp (cutOff (s / 2) : ℝ) = s
    rw [coe_cutOff hle, ramp_of_abs_le hle]
    ring
  set K := {x | g x ≤ 0}
  have hKc : IsCompact K := Metric.isCompact_of_isClosed_isBounded (isClosed_le hg continuous_const)
    (hbdd.subset fun x hx ↦ lt_of_le_of_lt (show g x ≤ 0 from hx) zero_lt_one)
  have hzero : range (fun v ↦ c (v, ⟨0, by simp⟩)) = {x | g x = 0} := by
    ext x
    constructor
    · rintro ⟨v, rfl⟩
      simp only [mem_ofPred_eq, ← hc'0, hgc]
      exact ramp_zero
    · intro hx
      refine ⟨(e.symm x).1, ?_⟩
      refine (hc'0 _).symm.trans ?_
      have h := hmid x (by rw [show g x = 0 from hx]; simp)
      rw [show g x = 0 from hx] at h
      have h0 : cutOff ((0 : ℝ) / 2) = ⟨0, by simp⟩ :=
        Subtype.ext (by rw [zero_div, coe_cutOff (by norm_num)])
      rw [h0] at h
      exact h.symm
  -- each point of the sphere is approached from both sides
  have happroach : ∀ x, g x = 0 → ∀ σ : ℝ, |σ| = 1 → x ∈ closure {y | 0 < σ * g y} := by
    intro x hx σ hσ
    have hcont : Continuous fun s : ℝ ↦ c' ((e.symm x).1, cutOff (σ * s / 2)) :=
      hc'.continuous.comp (continuous_const.prodMk
        (continuous_cutOff.comp ((continuous_const.mul continuous_id).div_const 2)))
    have h0 : c' ((e.symm x).1, cutOff (σ * 0 / 2)) = x := by
      have h := hmid x (by rw [hx]; simp)
      rw [hx] at h
      rw [mul_zero]
      exact h.symm
    have ht : Tendsto (fun s : ℝ ↦ c' ((e.symm x).1, cutOff (σ * s / 2))) (𝓝[>] 0) (𝓝 x) :=
      tendsto_nhdsWithin_of_tendsto_nhds (hcont.tendsto' 0 x h0)
    refine mem_closure_of_tendsto ht ?_
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with s hs
    rw [hlevel _ _ (by rw [abs_mul, hσ, one_mul, abs_of_pos hs.1]; exact hs.2.le),
      ← mul_assoc, ← sq, ← sq_abs, hσ, one_pow, one_mul]
    exact hs.1
  have hint : interior K = {x | g x < 0} := by
    refine Subset.antisymm (fun x hx ↦ ?_)
      (interior_maximal (fun x hx ↦ le_of_lt (show g x < 0 from hx)) (isOpen_lt hg continuous_const))
    refine lt_of_le_of_ne (show g x ≤ 0 from (interior_subset hx : x ∈ K)) fun h0 ↦ ?_
    obtain ⟨y, hyK, hy⟩ :=
      mem_closure_iff_nhds.1 (happroach x h0 1 abs_one) _ (isOpen_interior.mem_nhds hx)
    have h₁ : g y ≤ 0 := (interior_subset hyK : y ∈ K)
    rw [mem_ofPred_eq, one_mul] at hy
    linarith
  have hfr : frontier K = {x | g x = 0} := by
    rw [(isClosed_le hg continuous_const).frontier_eq, hint]
    ext x
    exact ⟨fun ⟨h₁, h₂⟩ ↦ le_antisymm h₁ (not_lt.1 h₂), fun h ↦ ⟨le_of_eq h, (not_lt.2 (ge_of_eq h))⟩⟩
  -- the two sides are connected, as each meets the collar in one piece
  have hside : ∀ (σ : ℝ), σ = 1 ∨ σ = -1 → IsPreconnected {x | 0 < σ * g x} := by
    intro σ hσ
    have hσabs : |σ| = 1 := by rcases hσ with rfl | rfl <;> norm_num
    refine isPreconnected_of_frontier (isOpen_lt continuous_const (continuous_const.mul hg))
      (ne_univ_iff_exists_notMem _ |>.2 ⟨c' (⟨u₀, hu₀⟩, cutOff ((0 : ℝ) / 2)), fun h ↦ by
        have h' : 0 < σ * g (c' (⟨u₀, hu₀⟩, cutOff ((0 : ℝ) / 2))) := h
        rw [hlevel _ 0 (by simp), mul_zero] at h'
        exact lt_irrefl _ h'⟩)
      (N := (fun p : sphere (0 : E) 1 × ℝ ↦ c' (p.1, cutOff (σ * p.2 / 2))) ''
        (univ ×ˢ Ioo (0 : ℝ) 1))
      ((isPreconnected_univ.prod isPreconnected_Ioo).image _ ?_) ?_ fun x hx ↦ ?_
    · exact (hc'.continuous.comp (continuous_fst.prodMk (continuous_cutOff.comp
        ((continuous_const.mul continuous_snd).div_const 2)))).continuousOn
    · rintro _ ⟨⟨v, s⟩, ⟨-, hs⟩, rfl⟩
      rw [mem_ofPred_eq, hlevel _ _ (by rw [abs_mul, hσabs, one_mul, abs_of_pos hs.1]; exact hs.2.le),
        ← mul_assoc, ← sq, ← sq_abs, hσabs]
      simpa using hs.1
    · have hx0 : g x = 0 := by
        have hopen : IsOpen {x | 0 < σ * g x} :=
          isOpen_lt continuous_const (continuous_const.mul hg)
        rw [hopen.frontier_eq] at hx
        have h₁ : 0 ≤ σ * g x := closure_minimal (fun z hz ↦ le_of_lt (show 0 < σ * g z from hz))
          (isClosed_le continuous_const (continuous_const.mul hg)) hx.1
        have h₂ : σ * g x ≤ 0 := not_lt.1 hx.2
        rcases hσ with rfl | rfl <;> linarith
      refine ⟨{z | |g z| < 1}, (isOpen_lt hg.abs continuous_const).mem_nhds (by simp [hx0]), ?_⟩
      rintro z ⟨hz₁, hz₂⟩
      refine ⟨((e.symm z).1, σ * g z), ⟨mem_univ _, hz₂, ?_⟩, ?_⟩
      · calc σ * g z ≤ |σ * g z| := le_abs_self _
          _ = |g z| := by rw [abs_mul, hσabs, one_mul]
          _ < 1 := hz₁
      · simp only
        rw [← mul_assoc, ← sq, ← sq_abs, hσabs, one_pow, one_mul]
        exact (hmid z hz₁).symm
  -- crush the inside
  set W := {x | g x < -(1 / 2)}
  obtain ⟨Q, hQc, hQs, hQW, hQA, hQinj⟩ := exists_crush
    (A := {x | g x = -1})
    (Metric.isCompact_of_isClosed_isBounded (isClosed_eq hg continuous_const)
      (hbdd.subset fun x hx ↦ by rw [mem_ofPred_eq, show g x = -1 from hx]; norm_num))
    (fun U hU hAU ε hε ↦ exists_shrink_inside hc' hg hgc hgabs hgr hbdd ⟨u₀, hu₀⟩ hU hAU hε)
    (W := W) (isOpen_lt hg continuous_const)
    (fun x hx ↦ by rw [mem_ofPred_eq, show g x = -1 from hx]; norm_num)
    (hbdd.subset fun x hx ↦ lt_trans (show g x < -(1 / 2) from hx)
      (by norm_num : (-(1 / 2) : ℝ) < 1))
  have hQmem : ∀ x, Q x ∈ K ↔ x ∈ K := by
    have hWK : W ⊆ K := fun x hx ↦
      le_of_lt (lt_trans (show g x < -(1 / 2) from hx) (by norm_num : (-(1 / 2) : ℝ) < 0))
    intro x
    by_cases hx : x ∈ W
    · refine iff_of_true ?_ (hWK hx)
      by_contra h
      rcases hQinj _ _ (hQW _ fun h' ↦ h (hWK h')) with h' | ⟨h', -⟩
      · exact h (h'.symm ▸ hWK hx)
      · exact h (by rw [mem_ofPred_eq, show g (Q x) = -1 from h']; norm_num)
    · rw [hQW x hx]
  let f : E → E := fun x ↦ (1 + g x) • u x
  have hfnorm : ∀ x, ‖f x‖ = 1 + g x := fun x ↦ by
    rw [norm_smul, hunorm, mul_one, Real.norm_eq_abs,
      abs_of_nonneg (by linarith [(abs_le.1 (hgabs x)).1])]
  let fK : K → closedBall (0 : E) 1 := fun x ↦
    ⟨f x, by rw [mem_closedBall_zero_iff, hfnorm]; linarith [show g x.1 ≤ 0 from x.2]⟩
  have hfc : Continuous fK := Continuous.subtype_mk (continuous_iff_continuousAt.2 fun x ↦ by
    by_cases hx : (x : E) ∈ range c'
    · exact ((continuousAt_const.add hg.continuousAt).smul
        (hu.continuousAt (hc'.isOpen_range.mem_nhds hx))).comp continuousAt_subtype_val
    · have hg1 : g x = -1 := by
        have : ¬|g x| < 1 := fun h ↦ hx (hgr x h)
        refine (eq_or_eq_neg_of_abs_eq (le_antisymm (hgabs x) (not_lt.1 this))).resolve_left ?_
        intro h
        linarith [show g x.1 ≤ 0 from x.2]
      have h0 : f x = 0 := by rw [← norm_eq_zero, hfnorm, hg1, add_neg_cancel]
      change Tendsto (fun y : K ↦ f y) (𝓝 x) (𝓝 (f x))
      rw [h0, tendsto_zero_iff_norm_tendsto_zero]
      simp only [hfnorm]
      have := ((continuous_const (y := (1 : ℝ))).add hg).tendsto (x : E)
      rw [Pi.add_apply, hg1, add_neg_cancel] at this
      exact this.comp continuousAt_subtype_val) _
  let QK : K → K := fun x ↦ ⟨Q x, (hQmem x).2 x.2⟩
  have hQKs : Function.Surjective QK := fun y ↦ by
    obtain ⟨x, hx⟩ := hQs y
    exact ⟨⟨x, (hQmem x).1 (hx ▸ y.2)⟩, Subtype.ext hx⟩
  have hQKc : Continuous QK := (hQc.comp continuous_subtype_val).subtype_mk _
  have : CompactSpace K := isCompact_iff_compactSpace.1 hKc
  have hfib : ∀ x y : K, QK x = QK y ↔ fK x = fK y := by
    intro x y
    constructor
    · intro h
      rcases hQinj x y (congrArg Subtype.val h) with h' | ⟨hx, hy⟩
      · rw [Subtype.ext h']
      · refine Subtype.ext ?_
        change f x = f y
        rw [show f x = 0 by rw [← norm_eq_zero, hfnorm, show g x = -1 from hx, add_neg_cancel],
          show f y = 0 by rw [← norm_eq_zero, hfnorm, show g y = -1 from hy, add_neg_cancel]]
    · intro h
      have h' : f x = f y := congrArg Subtype.val h
      have hgeq : g x = g y := by
        have := congrArg norm h'
        rw [hfnorm, hfnorm] at this
        linarith
      refine Subtype.ext ?_
      change Q x = Q y
      by_cases hx : g x = -1
      · exact hQA _ hx _ (show g y = -1 by rwa [← hgeq])
      · have hlt : |g x| < 1 := by
          rw [abs_lt]
          exact ⟨lt_of_le_of_ne (abs_le.1 (hgabs _)).1 (Ne.symm hx),
            lt_of_le_of_lt (show g x.1 ≤ 0 from x.2) zero_lt_one⟩
        have hne : (1 + g x : ℝ) ≠ 0 := fun h0 ↦ hx (by linarith)
        have hueq : u x = u y := smul_right_injective E hne (h'.trans (by simp [f, hgeq]))
        rw [hmid x hlt, hmid y (hgeq ▸ hlt), hgeq,
          show (e.symm (x : E)).1 = (e.symm (y : E)).1 from Subtype.ext hueq]
  have hfs : Function.Surjective fK := by
    intro v
    have hv := mem_closedBall_zero_iff.1 v.2
    by_cases hv0 : (v : E) = 0
    · have hl : g (c' (⟨u₀, hu₀⟩, cutOff ((-1 : ℝ) / 2))) = -1 := hlevel _ _ (by simp)
      refine ⟨⟨_, (show g _ ≤ 0 by rw [hl]; norm_num)⟩, Subtype.ext ?_⟩
      change f _ = (v : E)
      rw [hv0, ← norm_eq_zero, hfnorm, hl, add_neg_cancel]
    · let w : sphere (0 : E) 1 := ⟨‖(v : E)‖⁻¹ • (v : E),
        mem_sphere_zero_iff_norm.2 (norm_smul_inv_norm hv0)⟩
      have hl : g (c' (w, cutOff ((‖(v : E)‖ - 1) / 2))) = ‖(v : E)‖ - 1 :=
        hlevel _ _ (abs_le.2 ⟨by linarith [norm_nonneg (v : E)], by linarith⟩)
      refine ⟨⟨_, (show g _ ≤ 0 by rw [hl]; linarith)⟩, Subtype.ext ?_⟩
      change f _ = (v : E)
      simp only [f, hl, huc, add_sub_cancel, w, smul_smul,
        mul_inv_cancel₀ (norm_ne_zero_iff.2 hv0), one_smul]
  let φ : K → closedBall (0 : E) 1 := fK ∘ Function.surjInv hQKs
  have hφQ : φ ∘ QK = fK := funext fun x ↦
    (hfib _ _).1 (Function.surjInv_eq hQKs (QK x))
  have hφc : Continuous φ := by
    rw [(hQKc.isClosedMap.isQuotientMap hQKc hQKs).continuous_iff, hφQ]
    exact hfc
  have hφb : Function.Bijective φ := by
    refine ⟨fun a b h ↦ ?_, fun v ↦ ?_⟩
    · have := (hfib _ _).2 h
      rwa [Function.surjInv_eq hQKs, Function.surjInv_eq hQKs] at this
    · obtain ⟨x, hx⟩ := hfs v
      exact ⟨QK x, (congrFun hφQ x).trans hx⟩
  refine ⟨K, hKc, hfr.trans hzero.symm, ?_, ?_, ?_,
    (Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective φ hφb) hφc), fun x ↦ ?_⟩
  · rw [hint]
    convert hside (-1) (Or.inr rfl) using 1
    ext x
    simp
  · convert hside 1 (Or.inl rfl) using 1
    ext x
    simp [K]
  · rw [hint]
    refine Subset.antisymm (closure_minimal (fun x hx ↦ le_of_lt (show g x < 0 from hx))
      (isClosed_le hg continuous_const)) fun x hx ↦ ?_
    rcases (show g x ≤ 0 from hx).lt_or_eq with h | h
    · exact subset_closure h
    · simpa [neg_one_mul] using happroach x h (-1) (by norm_num)
  · rw [hfr]
    change ‖((fK (Function.surjInv hQKs x)) : E)‖ = 1 ↔ g x = 0
    obtain ⟨z, hz⟩ : ∃ z, z = Function.surjInv hQKs x := ⟨_, rfl⟩
    have hzx : Q z = x := by
      rw [hz]
      exact congrArg Subtype.val (Function.surjInv_eq hQKs x)
    rw [← hz]
    change ‖f z‖ = 1 ↔ _
    rw [hfnorm, add_eq_left]
    by_cases hzW : (z : E) ∈ W
    · refine iff_of_false (fun h ↦ ?_) fun h ↦ ?_
      · have : g z < -(1 / 2) := hzW
        linarith
      · have hxW : (x : E) ∉ W := fun h' ↦ by
          have : g x < -(1 / 2) := h'
          linarith
        rcases hQinj z x (hzx.trans (hQW x hxW).symm) with h' | ⟨-, h'⟩
        · exact hxW (h' ▸ hzW)
        · rw [show g (x : E) = -1 from h'] at h
          norm_num at h
    · rw [← hzx, hQW z hzW]

end Canon
