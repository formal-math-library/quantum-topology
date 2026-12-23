import Canon.Topology.Knot.Kontsevich.Morse

namespace ParametrizedKnot

open Set Filter Topology Real Function

/-- Helper lemma: the height `t(θ)` along a knot has a strict derivative at every `θ`. -/
theorem hasStrictDerivAt_height_smallChecks (f : ParametrizedKnot) (θ : ℝ) :
    HasStrictDerivAt f.height (deriv f.height θ) θ := by
  have hc : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f.height :=
    (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.comp f.contDiff'
  exact hc.contDiffAt.hasStrictDerivAt (by norm_num)

/-- Implicit function theorem for the height: through a noncritical point `θ₀` of the knot
(`t'(θ₀) ≠ 0`) passes a branch `θ(t)` of the height, continuous at `t(θ₀)`, with
`θ(t(θ₀)) = θ₀` and `t(θ(t)) = t` for `t` near `t(θ₀)`.
Catalogue: qt-def-pairing-kontsevich-integral. -/
theorem exists_heightBranch_nhds (f : ParametrizedKnot) {θ₀ : ℝ} (h : deriv f.height θ₀ ≠ 0) :
    ∃ g : ℝ → ℝ, ContinuousAt g (f.height θ₀) ∧ g (f.height θ₀) = θ₀ ∧
      ∀ᶠ s in 𝓝 (f.height θ₀), f.height (g s) = s := by
  have hs := f.hasStrictDerivAt_height_smallChecks θ₀
  exact ⟨_, (hs.to_localInverse h).hasDerivAt.continuousAt,
    (hs.eventually_left_inverse h).self_of_nhds, hs.eventually_right_inverse h⟩

/-- Two continuous branches of the height over a connected set `I` of noncritical levels (every
point of `K` on a level of `I` has `t'(θ) ≠ 0`) that meet on one level of `I` agree on all of `I`.
Catalogue: qt-def-pairing-kontsevich-integral. -/
theorem eqOn_of_heightBranch (f : ParametrizedKnot) {I : Set ℝ} (hI : IsPreconnected I)
    (hnc : ∀ s ∈ I, ∀ θ, f.height θ = s → deriv f.height θ ≠ 0) {g g' : ℝ → ℝ}
    (hg : ContinuousOn g I) (hg' : ContinuousOn g' I) (hgI : ∀ s ∈ I, f.height (g s) = s)
    (hg'I : ∀ s ∈ I, f.height (g' s) = s) {s₀ : ℝ} (hs₀ : s₀ ∈ I) (h₀ : g s₀ = g' s₀) :
    EqOn g g' I := by
  intro s hs
  refine (hI.induction₂' (fun x y => (g x = g' x ↔ g y = g' y)) (fun x hx => ?_)
    (fun x y z _ _ _ h1 h2 => h1.trans h2) hs₀ hs).1 h₀
  by_cases hx' : g x = g' x
  · have hd := f.hasStrictDerivAt_height_smallChecks (g x)
    have hL := hd.eventually_left_inverse (hnc x hx _ (hgI x hx))
    have t1 := (hg x hx).tendsto
    have t2 := (hg' x hx).tendsto
    rw [← hx'] at t2
    filter_upwards [t1.eventually hL, t2.eventually hL, self_mem_nhdsWithin] with y h1 h2 hy
    have e : g y = g' y := by rw [← h1, ← h2, hgI y hy, hg'I y hy]
    exact ⟨iff_of_true hx' e, iff_of_true e hx'⟩
  · have t := ((hg x hx).sub (hg' x hx)).tendsto.eventually_ne (sub_ne_zero.2 hx')
    filter_upwards [t] with y hy
    have e : g y ≠ g' y := sub_ne_zero.1 hy
    exact ⟨iff_of_false hx' e, iff_of_false e hx'⟩

/-- Over an open connected set `I` of noncritical levels (a connected component of the
noncritical levels of a Morse knot is one), a point `θ₀` of the knot on a level of `I` extends to
a branch `θ(t)` of the height, continuous on `I`, with `θ(t(θ₀)) = θ₀` and `t(θ(t)) = t` on `I`.
Catalogue: qt-def-pairing-kontsevich-integral. -/
theorem exists_heightBranch_of_isOpen (f : ParametrizedKnot) {I : Set ℝ} (hIo : IsOpen I)
    (hI : IsPreconnected I) (hnc : ∀ s ∈ I, ∀ θ, f.height θ = s → deriv f.height θ ≠ 0)
    {θ₀ : ℝ} (hθ₀ : f.height θ₀ ∈ I) :
    ∃ g : ℝ → ℝ, ContinuousOn g I ∧ g (f.height θ₀) = θ₀ ∧ ∀ s ∈ I, f.height (g s) = s := by
  have hcd : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f.height :=
    (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.comp f.contDiff'
  have hφc : Continuous f.height := hcd.continuous
  have hdc : Continuous (deriv f.height) := hcd.continuous_deriv (WithTop.coe_le_coe.2 le_top)
  have hper : ∀ θ, f.height (θ + 2 * π) = f.height θ := fun θ => by
    simp only [height, Circle.periodic_exp θ]
  have hθJ : θ₀ ∈ connectedComponentIn (f.height ⁻¹' I) θ₀ := mem_connectedComponentIn hθ₀
  set J := connectedComponentIn (f.height ⁻¹' I) θ₀ with hJdef
  have hJsub : J ⊆ f.height ⁻¹' I := connectedComponentIn_subset _ _
  have hJpre : IsPreconnected J := isPreconnected_connectedComponentIn
  have hJo : IsOpen J := (hIo.preimage hφc).connectedComponentIn
  have hJnc : ∀ θ ∈ J, deriv f.height θ ≠ 0 := fun θ hθ => hnc _ (hJsub hθ) θ rfl
  have hJcvx : Convex ℝ J := hJpre.ordConnected.convex
  have hsign : (∀ θ ∈ J, 0 < deriv f.height θ) ∨ (∀ θ ∈ J, deriv f.height θ < 0) := by
    by_contra hcon
    push Not at hcon
    obtain ⟨⟨a, ha, ha'⟩, ⟨b, hb, hb'⟩⟩ := hcon
    have hD := hJpre.image (deriv f.height) hdc.continuousOn
    obtain ⟨c, hc, hc0⟩ := hD.Icc_subset (mem_image_of_mem _ ha) (mem_image_of_mem _ hb)
      ⟨ha', hb'⟩
    exact hJnc c hc hc0
  have hinj : InjOn f.height J := by
    rcases hsign with h | h
    · exact (strictMonoOn_of_deriv_pos hJcvx hφc.continuousOn
        fun x hx => h x (interior_subset hx)).injOn
    · exact (strictAntiOn_of_deriv_neg hJcvx hφc.continuousOn
        fun x hx => h x (interior_subset hx)).injOn
  have hbdd : J ⊆ Icc (θ₀ - 2 * π) (θ₀ + 2 * π) := by
    intro θ hθ
    refine ⟨le_of_not_gt fun hlt => ?_, le_of_not_gt fun hlt => ?_⟩
    · have hm : θ₀ - 2 * π ∈ J :=
        hJpre.ordConnected.out hθ hθJ ⟨hlt.le, by linarith [pi_pos]⟩
      have he : f.height (θ₀ - 2 * π) = f.height θ₀ := by
        have := hper (θ₀ - 2 * π)
        rw [sub_add_cancel] at this
        exact this.symm
      have := hinj hm hθJ he
      linarith [pi_pos]
    · have hm : θ₀ + 2 * π ∈ J :=
        hJpre.ordConnected.out hθJ hθ ⟨by linarith [pi_pos], hlt.le⟩
      have := hinj hm hθJ (hper θ₀)
      linarith [pi_pos]
  have hcl : ∀ x ∈ closure J, f.height x ∈ I → x ∈ J := fun x hx hxI =>
    (hJpre.subset_closure (subset_insert x J) (insert_subset_iff.2 ⟨hx, subset_closure⟩)
      ).subset_connectedComponentIn (mem_insert_of_mem x hθJ)
      (insert_subset_iff.2 ⟨hxI, hJsub⟩) (mem_insert x J)
  have hcpt : IsCompact (closure J) :=
    isCompact_Icc.of_isClosed_subset isClosed_closure (closure_minimal hbdd isClosed_Icc)
  have hsurj : I ⊆ f.height '' J := by
    refine hI.subset_of_closure_inter_subset ?_ ⟨_, hθ₀, θ₀, hθJ, rfl⟩ ?_
    · refine isOpen_iff_mem_nhds.2 ?_
      rintro _ ⟨θ, hθ, rfl⟩
      rw [← (f.hasStrictDerivAt_height_smallChecks θ).map_nhds_eq (hJnc θ hθ)]
      exact image_mem_map (hJo.mem_nhds hθ)
    · rintro s ⟨hs, hsI⟩
      obtain ⟨x, hx, rfl⟩ :=
        closure_minimal (image_mono subset_closure) (hcpt.image hφc).isClosed hs
      exact ⟨x, hcl x hx hsI, rfl⟩
  refine ⟨invFunOn f.height J, fun s hs => ?_, hinj.leftInvOn_invFunOn hθJ,
    fun s hs => invFunOn_eq (hsurj hs)⟩
  have hmem := invFunOn_mem (hsurj hs)
  have heq := invFunOn_eq (hsurj hs)
  obtain ⟨L, hLc, hL0, hLr⟩ := f.exists_heightBranch_nhds (hJnc _ hmem)
  rw [heq] at hLc hL0 hLr
  have hT : Tendsto L (𝓝 s) (𝓝 (invFunOn f.height J s)) := by
    rw [← hL0]
    exact hLc.tendsto
  have hev : invFunOn f.height J =ᶠ[𝓝 s] L := by
    filter_upwards [hT.eventually (hJo.mem_nhds hmem), hLr, hIo.mem_nhds hs] with t ht1 ht2 ht3
    exact hinj (invFunOn_mem (hsurj ht3)) ht1 ((invFunOn_eq (hsurj ht3)).trans ht2.symm)
  exact (hLc.congr hev.symm).continuousWithinAt

/-- Helper lemma: a branch of the height shifted by a whole number of turns is a branch. -/
theorem height_add_int_mul_two_pi (f : ParametrizedKnot) (θ : ℝ) (m : ℤ) :
    f.height (θ + m * (2 * π)) = f.height θ := by
  simp only [height, (Circle.periodic_exp.int_mul m) θ]

/-- Over a connected set `I` of noncritical levels, two continuous branches of the height that
are distinct points of the knot on one level of `I` are distinct points of the knot on every level
of `I`.
Catalogue: qt-def-pairing-kontsevich-integral. -/
theorem apply_circleExp_ne_of_heightBranch (f : ParametrizedKnot) {I : Set ℝ}
    (hI : IsPreconnected I) (hnc : ∀ s ∈ I, ∀ θ, f.height θ = s → deriv f.height θ ≠ 0)
    {g g' : ℝ → ℝ} (hg : ContinuousOn g I) (hg' : ContinuousOn g' I)
    (hgI : ∀ s ∈ I, f.height (g s) = s) (hg'I : ∀ s ∈ I, f.height (g' s) = s) {s₀ : ℝ}
    (hs₀ : s₀ ∈ I) (hne : f (Circle.exp (g s₀)) ≠ f (Circle.exp (g' s₀))) :
    ∀ s ∈ I, f (Circle.exp (g s)) ≠ f (Circle.exp (g' s)) := by
  intro s hs e
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (f.injective' e)
  have hk : ContinuousOn (fun t => g' t + m * (2 * π)) I := hg'.add continuousOn_const
  have hkI : ∀ t ∈ I, f.height (g' t + m * (2 * π)) = t := fun t ht => by
    rw [height_add_int_mul_two_pi, hg'I t ht]
  have h0 := f.eqOn_of_heightBranch hI hnc hg hk hgI hkI hs hm hs₀
  exact hne (by rw [h0, (Circle.periodic_exp.int_mul m) (g' s₀)])

/-- A pairing at one level extends uniquely along continuous branches: over an open connected
set `I` of noncritical levels (a connected component of the noncritical levels of a Morse knot is
one), a pair `θ₀, θ₀'` of distinct points of the knot on a level `t₀ ∈ I` extends to a pair of
branches `(θ(t), θ'(t))` of the height, continuous on `I`, through `(θ₀, θ₀')` at `t₀`, that is
a pair of distinct points of the knot on every level of `I`; and every pair of continuous branches
through `(θ₀, θ₀')` at `t₀` is that pair on all of `I`.
Catalogue: qt-def-pairing-kontsevich-integral. -/
theorem existsUnique_pairBranch (f : ParametrizedKnot) {I : Set ℝ} (hIo : IsOpen I)
    (hI : IsPreconnected I) (hnc : ∀ s ∈ I, ∀ θ, f.height θ = s → deriv f.height θ ≠ 0)
    {θ₀ θ₀' : ℝ} (hθ₀ : f.height θ₀ ∈ I) (hθ₀' : f.height θ₀' = f.height θ₀)
    (hne : f (Circle.exp θ₀) ≠ f (Circle.exp θ₀')) :
    ∃ g g' : ℝ → ℝ, ContinuousOn g I ∧ ContinuousOn g' I ∧
      g (f.height θ₀) = θ₀ ∧ g' (f.height θ₀) = θ₀' ∧
      (∀ s ∈ I, f.height (g s) = s ∧ f.height (g' s) = s ∧
        f (Circle.exp (g s)) ≠ f (Circle.exp (g' s))) ∧
      ∀ k k' : ℝ → ℝ, ContinuousOn k I → ContinuousOn k' I →
        (∀ s ∈ I, f.height (k s) = s ∧ f.height (k' s) = s) →
        k (f.height θ₀) = θ₀ → k' (f.height θ₀) = θ₀' → EqOn k g I ∧ EqOn k' g' I := by
  obtain ⟨g, hg, hg0, hgI⟩ := f.exists_heightBranch_of_isOpen hIo hI hnc hθ₀
  obtain ⟨g', hg', hg'0, hg'I⟩ := f.exists_heightBranch_of_isOpen hIo hI hnc (hθ₀' ▸ hθ₀)
  rw [hθ₀'] at hg'0
  have hne' : f (Circle.exp (g (f.height θ₀))) ≠ f (Circle.exp (g' (f.height θ₀))) := by
    rw [hg0, hg'0]
    exact hne
  refine ⟨g, g', hg, hg', hg0, hg'0, fun s hs => ⟨hgI s hs, hg'I s hs,
    f.apply_circleExp_ne_of_heightBranch hI hnc hg hg' hgI hg'I hθ₀ hne' s hs⟩, ?_⟩
  intro k k' hk hk' hkI hk0 hk'0
  exact ⟨f.eqOn_of_heightBranch hI hnc hk hg (fun s hs => (hkI s hs).1) hgI hθ₀
      (hk0.trans hg0.symm),
    f.eqOn_of_heightBranch hI hnc hk' hg' (fun s hs => (hkI s hs).2) hg'I hθ₀
      (hk'0.trans hg'0.symm)⟩

/-- Helper lemma: the noncritical levels of a knot, the levels `t` on which every point of the
knot has `t'(θ) ≠ 0`, form an open set (the critical values are the image of a compact set). -/
theorem isOpen_noncriticalLevels_smallChecks (f : ParametrizedKnot) :
    IsOpen {s : ℝ | ∀ θ, f.height θ = s → deriv f.height θ ≠ 0} := by
  have hcd : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f.height :=
    (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.comp f.contDiff'
  have hp : Periodic f.height (2 * π) := fun θ => by simp only [height, Circle.periodic_exp θ]
  have hdp : Periodic (deriv f.height) (2 * π) := fun θ => by
    rw [← deriv_comp_add_const, show (fun x => f.height (x + 2 * π)) = f.height from funext hp]
  have hK : IsCompact (f.height '' (Icc 0 (2 * π) ∩ {θ | deriv f.height θ = 0})) :=
    (isCompact_Icc.inter_right
      (isClosed_eq (hcd.continuous_deriv (WithTop.coe_le_coe.2 le_top)) continuous_const)).image
        hcd.continuous
  have hKc : {s : ℝ | ∀ θ, f.height θ = s → deriv f.height θ ≠ 0} =
      (f.height '' (Icc 0 (2 * π) ∩ {θ | deriv f.height θ = 0}))ᶜ := by
    ext s
    constructor
    · rintro h ⟨θ, ⟨-, hθ⟩, hs⟩
      exact h θ hs hθ
    · intro h θ hs hθ
      refine h ⟨toIcoMod two_pi_pos 0 θ, ⟨Ico_subset_Icc_self ?_, ?_⟩, ?_⟩
      · simpa only [zero_add] using toIcoMod_mem_Ico two_pi_pos 0 θ
      · change deriv f.height _ = 0
        rw [← self_sub_toIcoDiv_zsmul, sub_eq_add_neg, ← neg_smul, hdp.zsmul]
        exact hθ
      · rw [← self_sub_toIcoDiv_zsmul, sub_eq_add_neg, ← neg_smul, hp.zsmul]
        exact hs
  rw [hKc]
  exact hK.isClosed.isOpen_compl

/-- The same over a connected component `I` of the noncritical levels of the knot (the printed
regime: a Morse knot; no Morse hypothesis is needed): a pair `θ₀, θ₀'` of distinct points of the
knot on a noncritical level `t₀` extends to a pair of branches `(θ(t), θ'(t))` of the height,
continuous on the component `I` of `t₀`, through `(θ₀, θ₀')` at `t₀`, that is a pair of distinct
points of the knot on every level of `I`; and every pair of continuous branches through
`(θ₀, θ₀')` at `t₀` is that pair on all of `I`.
Catalogue: qt-def-pairing-kontsevich-integral. -/
theorem existsUnique_pairBranch_connectedComponentIn (f : ParametrizedKnot) {θ₀ θ₀' : ℝ}
    (hθ₀ : ∀ θ, f.height θ = f.height θ₀ → deriv f.height θ ≠ 0)
    (hθ₀' : f.height θ₀' = f.height θ₀) (hne : f (Circle.exp θ₀) ≠ f (Circle.exp θ₀'))
    {I : Set ℝ} (hI : I = connectedComponentIn
      {s : ℝ | ∀ θ, f.height θ = s → deriv f.height θ ≠ 0} (f.height θ₀)) :
    ∃ g g' : ℝ → ℝ, ContinuousOn g I ∧ ContinuousOn g' I ∧
      g (f.height θ₀) = θ₀ ∧ g' (f.height θ₀) = θ₀' ∧
      (∀ s ∈ I, f.height (g s) = s ∧ f.height (g' s) = s ∧
        f (Circle.exp (g s)) ≠ f (Circle.exp (g' s))) ∧
      ∀ k k' : ℝ → ℝ, ContinuousOn k I → ContinuousOn k' I →
        (∀ s ∈ I, f.height (k s) = s ∧ f.height (k' s) = s) →
        k (f.height θ₀) = θ₀ → k' (f.height θ₀) = θ₀' → EqOn k g I ∧ EqOn k' g' I := by
  subst hI
  exact f.existsUnique_pairBranch f.isOpen_noncriticalLevels_smallChecks.connectedComponentIn
    isPreconnected_connectedComponentIn (fun s hs => connectedComponentIn_subset _ _ hs)
    (mem_connectedComponentIn hθ₀) hθ₀' hne

end ParametrizedKnot
