/-
Pushed pairs carried by local bijections of manifolds.
-/
import Canon.Lemmas.HandleCalculus.LineField.Proofs.Pairs
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.Cells.Blocks

/-!
# Images of pushed pairs

A map that is continuous and one to one near a point of the sheet, and carries the polyhedron to
the polyhedron and its complement to the complement, carries pairs pushed off the sheet to such
pairs.  At a boundary point of the surface it does so for push-offs when it is piecewise affine on
a compact neighbourhood: a small enough homothetic part of the adapted chart is carried to an
adapted chart with sheets on both sides.

## Main results

* `HandleCalculus.LineField.hasPairs_image`: images of pairs.
* `HandleCalculus.LineField.isPushOffAt_image`: images of push-offs.
-/

noncomputable section

open Set Metric Filter Topology Geometry Geometry.SimplicialComplex Canon

namespace HandleCalculus.LineField

variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F] {k : ℕ} {W X : Set E}
  {W' X' : Set F} {C B : Set (Fin k → ℝ)} {f : (Fin k → ℝ) → E} {f' : (Fin k → ℝ) → F}
  {P : (Fin k → ℝ) → ℝ → Sym2 E} {y : Fin k → ℝ} {G : E → F}

/-- A map that keeps the polyhedra apart near the point carries pairs off the polyhedron to such
pairs. -/
theorem hasPairs_image {O : Set E} (hO : IsOpen O) (hy : y ∈ C) (hyO : f y ∈ O) (hXW : X ⊆ W)
    (hfX : MapsTo f C X) (hG : ContinuousOn G (O ∩ W)) (hGX : ∀ e ∈ O ∩ (W \ X), G e ∈ W' \ X')
    (hGi : InjOn G (O ∩ W)) (hGf : ∀ z ∈ C, f z ∈ O → G (f z) = f' z) (h : HasPairs W X f C P y) :
    HasPairs W' X' f' C (fun z s => (P z s).map G) y := by
  obtain ⟨N, hN, ε, hε, A, hA, hA0, hAO, hAP⟩ := h.exists_mapsTo hy hO hyO
  have hmem : ∀ p ∈ (N ∩ C) ×ˢ Icc 0 ε, (A p).1 ∈ O ∩ W ∧ (A p).2 ∈ O ∩ W := by
    rintro ⟨z, s⟩ ⟨hz, hs⟩
    have h1 := hAO ⟨hz.1, hs⟩
    rcases hs.1.eq_or_lt with rfl | hpos
    · rw [hA0 z hz.1] at h1 ⊢
      exact ⟨⟨h1.1, hXW (hfX hz.2)⟩, h1.2, hXW (hfX hz.2)⟩
    · obtain ⟨ha, hb, -⟩ := hAP z hz.1 s ⟨hpos, hs.2⟩
      exact ⟨⟨h1.1, ha.1⟩, h1.2, hb.1⟩
  refine ⟨N ∩ C, inter_mem hN self_mem_nhdsWithin, ε, hε, fun p => (G (A p).1, G (A p).2),
    ?_, fun z hz => ?_, fun z hz s hs => ?_⟩
  · have hA' := hA.mono (prod_mono_left inter_subset_left : (N ∩ C) ×ˢ Icc 0 ε ⊆ N ×ˢ Icc 0 ε)
    exact (hG.comp (continuous_fst.comp_continuousOn hA') fun p hp => (hmem p hp).1).prodMk
      (hG.comp (continuous_snd.comp_continuousOn hA') fun p hp => (hmem p hp).2)
  · have h1 := hAO (mk_mem_prod hz.1 (left_mem_Icc.2 hε.le))
    rw [hA0 z hz.1] at h1
    simp [hA0 z hz.1, hGf z hz.2 h1.1]
  · obtain ⟨ha, hb, he, hne⟩ := hAP z hz.1 s hs
    have h1 := hAO (mk_mem_prod hz.1 (Ioc_subset_Icc_self hs))
    exact ⟨hGX _ ⟨h1.1, ha⟩, hGX _ ⟨h1.2, hb⟩, by simp [he, Sym2.map_mk],
      fun e => hne (hGi ⟨h1.1, ha.1⟩ ⟨h1.2, hb.1⟩ e)⟩

/-- **Images of push-offs.**  A piecewise affine bijection between compact polyhedra that are
neighbourhoods of the sheet point and of its image, carrying `X` to `X'` as it carries the
surfaces, carries push-offs at the point to push-offs. -/
theorem isPushOffAt_image [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] {P₁ : Set E} {P₁' : Set F}
    (hG : IsPiecewiseAffineBijOn G P₁ P₁') (hP₁c : IsCompactPolyhedron P₁) (hP₁W : P₁ ⊆ W)
    (hP₁W' : P₁' ⊆ W') (hP₁ : P₁ ∈ 𝓝[W] f y) (hP₁' : P₁' ∈ 𝓝[W'] G (f y))
    (hGX : ∀ e ∈ P₁, G e ∈ X' ↔ e ∈ X) (hGf : ∀ z ∈ C, f z ∈ P₁ → G (f z) = f' z)
    (hfX : MapsTo f C X) (hXW : X ⊆ W) (hfc : ContinuousOn f C) (hy : y ∈ C)
    (h : IsPushOffAt W X C B f P y) :
    IsPushOffAt W' X' C B f' (fun z s => (P z s).map G) y := by
  obtain ⟨g, N, ε, a, b, ⟨hg, hgW, hgn, hg0, hNC, hN, hinj, hplane, hhyp⟩, htwo, hε, hab, hab0,
    hs⟩ := h
  have hgc : ContinuousOn g (Icc (-1) 1) := Geometry.SimplicialComplex.IsPLEmbeddingOn.continuousOn hg
  have h0 : (0 : Fin 4 → ℝ) ∈ Icc (-1 : Fin 4 → ℝ) 1 := mem_cube_of_norm_le (by simp)
  have hyP : f y ∈ P₁ := mem_of_mem_nhdsWithin (hXW (hfX hy)) hP₁
  -- a small cube of the chart inside the neighbourhood
  obtain ⟨O, hO, hyO, hOsub⟩ := mem_nhdsWithin.1 hP₁
  obtain ⟨U, hU, hUeq⟩ := continuousOn_iff'.1 hgc O hO
  have h0U : (0 : Fin 4 → ℝ) ∈ U := (hUeq.subset ⟨by rw [mem_preimage, hg0]; exact hyO, h0⟩).1
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hU 0 h0U
  obtain ⟨c, hc, hcδ, hc1⟩ : ∃ c : ℝ, 0 < c ∧ c < δ ∧ c ≤ 1 :=
    ⟨min (δ / 2) 1, by positivity, (min_le_left _ _).trans_lt (half_lt_self hδ), min_le_right _ _⟩
  have hsmall : ∀ q : Fin 4 → ℝ, ‖q‖ ≤ c → q ∈ Icc (-1 : Fin 4 → ℝ) 1 ∧ g q ∈ P₁ := fun q hq => by
    have hqI := mem_cube_of_norm_le (hq.trans hc1)
    exact ⟨hqI, hOsub ⟨(hUeq.superset ⟨hball (mem_ball_zero_iff.2 (hq.trans_lt hcδ)), hqI⟩).1,
      hgW (mem_image_of_mem g hqI)⟩⟩
  set A : (Fin 4 → ℝ) →ᵃ[ℝ] Fin 4 → ℝ := (c • LinearMap.id (R := ℝ) (M := Fin 4 → ℝ)).toAffineMap
  have hAp : ∀ q, A q = c • q := fun q => rfl
  have hAsmall : ∀ q ∈ Icc (-1 : Fin 4 → ℝ) 1, ‖A q‖ ≤ c := fun q hq => by
    rw [hAp, norm_smul, Real.norm_of_nonneg hc.le]
    refine mul_le_of_le_one_right hc.le ((pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => ?_)
    exact abs_le.2 ⟨hq.1 i, hq.2 i⟩
  have hA : IsPLEmbeddingOn (Icc (-1) 1) A := isPLEmbeddingOn_affine (isCompactPolyhedron_Icc _ _) A
    fun p _ q _ e => by simpa [hAp, hc.ne'] using e
  have hgA : IsPLEmbeddingOn (Icc (-1) 1) (g ∘ A) :=
    hg.comp hA fun q hq => (hsmall _ (hAsmall q hq)).1
  have hmaps : MapsTo (g ∘ A) (Icc (-1) 1) P₁ := fun q hq => (hsmall _ (hAsmall q hq)).2
  have hnew : IsPLEmbeddingOn (Icc (-1) 1) (G ∘ (g ∘ A)) :=
    (Canon.GluingSpines.isPLEmbeddingOn_of_injOn hP₁c hG.isPiecewiseAffineOn
      hG.bijOn.injOn).comp hgA hmaps
  -- the inverse homothety brings small points back
  have hback : ∀ q : Fin 4 → ℝ, ‖q‖ ≤ c → c⁻¹ • q ∈ Icc (-1 : Fin 4 → ℝ) 1 ∧ A (c⁻¹ • q) = q :=
    fun q hq => ⟨mem_cube_of_norm_le (by
      rw [norm_smul, norm_inv, Real.norm_of_nonneg hc.le]
      exact (inv_mul_le_iff₀ hc).2 (by rw [mul_one]; exact hq)),
      by rw [hAp, smul_inv_smul₀ hc.ne']⟩
  -- the image of the small cube is a neighbourhood
  have hginv : ContinuousOn (Function.invFunOn g (Icc (-1) 1)) (g '' Icc (-1) 1) :=
    Geometry.SimplicialComplex.IsPLEmbeddingOn.continuousOn_invFunOn hg isCompact_Icc
  have hgA_nhds : (g ∘ A) '' Icc (-1) 1 ∈ 𝓝[W] f y := by
    obtain ⟨U', hU', hU'eq⟩ := continuousOn_iff'.1 hginv _ (isOpen_ball (x := (0 : Fin 4 → ℝ)) (ε := c))
    have hyU' : f y ∈ U' := (hU'eq.subset ⟨by
      rw [mem_preimage, ← hg0, hg.1.leftInvOn_invFunOn h0]
      exact mem_ball_self hc, hg0 ▸ mem_image_of_mem g h0⟩).1
    filter_upwards [hgn, mem_nhdsWithin_of_mem_nhds (hU'.mem_nhds hyU')] with e ⟨q, hq, hqe⟩ heU
    have := (hU'eq.superset ⟨heU, ⟨q, hq, hqe⟩⟩).1
    rw [mem_preimage, ← hqe, hg.1.leftInvOn_invFunOn hq, mem_ball_zero_iff] at this
    obtain ⟨hm, he⟩ := hback q this.le
    exact ⟨_, hm, by rw [Function.comp_apply, he, hqe]⟩
  have hGc : ContinuousOn G P₁ := hG.isPiecewiseAffineOn.1
  have hP₁cpt : IsCompact P₁ := by
    obtain ⟨T, hT, rfl⟩ := hP₁c
    exact hT.isCompact_biUnion fun s _ => s.finite_toSet.isCompact_convexHull (𝕜 := ℝ)
  have himg_nhds : (G ∘ (g ∘ A)) '' Icc (-1) 1 ∈ 𝓝[W'] G (f y) := by
    rw [image_comp]
    have := image_mem_nhdsWithin_image hP₁cpt hGc hG.bijOn.injOn hyP
      (nhdsWithin_mono _ hP₁W hgA_nhds)
    rw [hG.bijOn.image_eq] at this
    exact nhdsWithin_le_of_mem hP₁' this
  -- where the push-offs lie in the small cube
  have hcont0 : ∀ z ∈ N, a z 0 = b z 0 := fun z hz =>
    hg.1 (hab0 z hz).1 (hab0 z hz).2.1 ((hab0 z hz).2.2.1.trans (hab0 z hz).2.2.2.symm)
  have hyN : y ∈ N := mem_of_mem_nhdsWithin hy hN
  have hzero : a y 0 = 0 :=
    hg.1 (hab0 y hyN).1 h0 ((hab0 y hyN).2.2.1.trans hg0.symm)
  obtain ⟨N', hN', ε', hε', hε'ε, hin⟩ : ∃ N' ∈ 𝓝[C] y, ∃ ε' > 0, ε' ≤ ε ∧
      ∀ z ∈ N ∩ N', ∀ s ∈ Icc 0 ε', ‖a z s‖ ≤ c ∧ ‖b z s‖ ≤ c := by
    have hz0 : ((y, (0 : ℝ)) : (Fin k → ℝ) × ℝ) ∈ N ×ˢ Icc 0 ε := ⟨hyN, left_mem_Icc.2 hε.le⟩
    have hev : ∀ᶠ w in 𝓝[N ×ˢ Icc 0 ε] (y, (0 : ℝ)), ‖(a w.1 w.2, b w.1 w.2)‖ < c :=
      (hab _ hz0).norm.eventually_lt_const (by simpa [hzero, ← hcont0 y hyN] using hc)
    obtain ⟨M, hM, hMsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 hev
    obtain ⟨M₁, hM₁, M₂, hM₂, hprod⟩ := mem_nhds_prod_iff.1 hM
    obtain ⟨η, hη, hηsub⟩ := Metric.mem_nhds_iff.1 hM₂
    refine ⟨M₁, mem_nhdsWithin_of_mem_nhds hM₁, min ε (η / 2), by positivity, min_le_left _ _,
      fun z hz s hs => ?_⟩
    have hsη : s ∈ ball (0 : ℝ) η := by
      rw [mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hs.1]
      linarith [hs.2, min_le_right ε (η / 2)]
    have := hMsub ⟨hprod (mk_mem_prod hz.2 (hηsub hsη)),
      mk_mem_prod hz.1 ⟨hs.1, hs.2.trans (min_le_left _ _)⟩⟩
    rw [mem_ofPred_eq, Prod.norm_def, max_lt_iff] at this
    exact ⟨this.1.le, this.2.le⟩
  -- points of the sheet come from the small cube
  obtain ⟨N'', hN'', hNP⟩ : ∃ N'' ∈ 𝓝[C] y, ∀ z ∈ N ∩ N'', f z ∈ (g ∘ A) '' Icc (-1) 1 := by
    refine ⟨f ⁻¹' ((g ∘ A) '' Icc (-1) 1 ∪ Wᶜ) ∩ C, inter_mem ?_ self_mem_nhdsWithin,
      fun z hz => ?_⟩
    · obtain ⟨O', hO', hyO', hO'sub⟩ := mem_nhdsWithin.1 hgA_nhds
      refine mem_of_superset ((hfc y hy).preimage_mem_nhdsWithin (hO'.mem_nhds hyO')) fun z hz => ?_
      exact (em (f z ∈ W)).imp (fun hw => hO'sub ⟨hz, hw⟩) id
    · exact hz.2.1.elim id fun hh => absurd (hXW (hfX (hNC hz.1))) hh
  set M := N ∩ N' ∩ N''
  have hMN : M ⊆ N := fun z hz => hz.1.1
  refine ⟨G ∘ (g ∘ A), M, ε', fun z s => c⁻¹ • a z s, fun z s => c⁻¹ • b z s,
    ⟨hnew, ?_, ?_, ?_, hMN.trans hNC, inter_mem (inter_mem hN hN') hN'', ?_, fun z hz => ?_,
      fun q hq hqX => ?_⟩, fun hB => ?_, hε', ?_, fun z hz => ?_, fun z hz s hs' => ?_⟩
  · rintro _ ⟨q, hq, rfl⟩
    exact hP₁W' (hG.bijOn.mapsTo (hmaps hq))
  · rw [← hGf y hy hyP]
    exact himg_nhds
  · rw [← hGf y hy hyP, Function.comp_apply, Function.comp_apply, hAp, smul_zero, hg0]
  · intro p hp q hq e
    obtain ⟨_, hp', hpe⟩ := hNP p ⟨hMN hp, hp.2⟩
    obtain ⟨_, hq', hqe⟩ := hNP q ⟨hMN hq, hq.2⟩
    have h1 : f p ∈ P₁ := hpe ▸ hmaps hp'
    have h2 : f q ∈ P₁ := hqe ▸ hmaps hq'
    exact hinj (hMN hp) (hMN hq) (hG.bijOn.injOn h1 h2
      ((hGf p (hNC (hMN hp)) h1).trans (e.trans (hGf q (hNC (hMN hq)) h2).symm)))
  · obtain ⟨q, hq, hqe⟩ := hNP z ⟨hMN hz, hz.2⟩
    obtain ⟨q', hq', hq'0, hq'e⟩ := hplane z (hMN hz)
    refine ⟨q, hq, ?_, ?_⟩
    · have heq : A q = q' := hg.1 (hsmall _ (hAsmall q hq)).1 hq' (hqe.trans hq'e.symm)
      have h2 := congrArg Complex.re hq'0
      have h3 := congrArg Complex.im hq'0
      simp only [normalCoord, ← heq, hAp, Pi.smul_apply, smul_eq_mul, Complex.zero_re,
        Complex.zero_im, mul_eq_zero, hc.ne', false_or] at h2 h3
      exact Complex.ext h2 h3
    · rw [Function.comp_apply, hqe, hGf z (hNC (hMN hz)) (hqe ▸ hmaps hq)]
  · have h1 : g (A q) ∈ X := (hGX _ (hmaps hq)).1 hqX
    have h2 := hhyp _ (hsmall _ (hAsmall q hq)).1 h1
    simpa [hAp, hc.ne'] using h2
  · obtain ⟨δ₀, (hδ₀ : 0 < δ₀), hev⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (htwo hB)
    refine eventually_of_mem (Ioc_mem_nhdsGT (show (0 : ℝ) < min 1 (δ₀ / 2) by positivity))
      fun d hd => ?_
    have hcd : c * d ∈ Ioo 0 δ₀ := ⟨mul_pos hc hd.1, by
      nlinarith [hd.1, hd.2.trans (min_le_right 1 (δ₀ / 2))]⟩
    have hset : ∀ Q : ℝ → Prop, {q : Fin 4 → ℝ | ‖q‖ ≤ d ∧ (G ∘ g ∘ A) q ∈ X' ∧ Q (q 2)} =
        (fun q : Fin 4 → ℝ => c⁻¹ • q) '' {q | ‖q‖ ≤ c * d ∧ g q ∈ X ∧ Q (c⁻¹ * q 2)} := by
      intro Q
      ext q
      have hqm : ‖q‖ ≤ d → (g ∘ A) q ∈ P₁ := fun hq =>
        hmaps (mem_cube_of_norm_le (hq.trans (hd.2.trans (min_le_left _ _))))
      constructor
      · rintro ⟨hq, hX, hQ⟩
        exact ⟨A q, ⟨by rw [hAp, norm_smul, Real.norm_of_nonneg hc.le]
                        exact mul_le_mul_of_nonneg_left hq hc.le,
          (hGX _ (hqm hq)).1 hX, by simpa [hAp, hc.ne'] using hQ⟩, by simp [hAp, hc.ne']⟩
      · rintro ⟨p, ⟨hp, hX, hQ⟩, rfl⟩
        have hq : ‖c⁻¹ • p‖ ≤ d := by
          rw [norm_smul, norm_inv, Real.norm_of_nonneg hc.le]
          exact (inv_mul_le_iff₀ hc).2 hp
        refine ⟨hq, (hGX _ (hqm hq)).2 ?_, by simpa using hQ⟩
        simpa [hAp, hc.ne'] using hX
    have hcont : Continuous fun q : Fin 4 → ℝ => c⁻¹ • q := continuous_const_smul _
    obtain ⟨h1, h2⟩ := hev hcd
    have hp : ∀ x : ℝ, (0 < c⁻¹ * x ↔ 0 < x) ∧ (c⁻¹ * x < 0 ↔ x < 0) := fun x =>
      ⟨mul_pos_iff_of_pos_left (inv_pos.2 hc), by
        constructor <;> intro hx <;> nlinarith [inv_pos.2 hc]⟩
    constructor
    · rw [hset fun x => 0 < x]
      simpa only [(hp _).1] using h1.image _ hcont.continuousOn
    · rw [hset fun x => x < 0]
      simpa only [(hp _).2] using h2.image _ hcont.continuousOn
  · exact ((hab.mono (prod_mono hMN (Icc_subset_Icc_right hε'ε))).fst.const_smul c⁻¹).prodMk
      ((hab.mono (prod_mono hMN (Icc_subset_Icc_right hε'ε))).snd.const_smul c⁻¹)
  · have hzi := hin z ⟨hMN hz, hz.1.2⟩ 0 (left_mem_Icc.2 hε'.le)
    obtain ⟨-, -, e1, e2⟩ := hab0 z (hMN hz)
    obtain ⟨hma, hea⟩ := hback _ hzi.1
    obtain ⟨hmb, heb⟩ := hback _ hzi.2
    refine ⟨hma, hmb, ?_, ?_⟩ <;> simp only [Function.comp_apply, hea, heb, e1, e2]
    all_goals exact hGf z (hNC (hMN hz)) (e1 ▸ (hsmall _ hzi.1).2)
  · have hzi := hin z ⟨hMN hz, hz.1.2⟩ s (Ioc_subset_Icc_self hs')
    obtain ⟨-, -, he, hna, hnb, hbd, hint⟩ := hs z (hMN hz) s ⟨hs'.1, hs'.2.trans hε'ε⟩
    obtain ⟨hma, hea⟩ := hback _ hzi.1
    obtain ⟨hmb, heb⟩ := hback _ hzi.2
    have hn : ∀ q : Fin 4 → ℝ, normalCoord q ≠ 0 → normalCoord (c⁻¹ • q) ≠ 0 := fun q hq h0' =>
      hq (Complex.ext (by simpa [normalCoord, hc.ne'] using congrArg Complex.re h0')
        (by simpa [normalCoord, hc.ne'] using congrArg Complex.im h0'))
    have hGa := hGX _ (hsmall _ hzi.1).2
    have hGb := hGX _ (hsmall _ hzi.2).2
    refine ⟨hma, hmb, ?_, hn _ hna, hn _ hnb, fun hzB => ?_, fun hzB => ?_⟩
    · simp [he, Sym2.map_mk, hea, heb]
    · obtain ⟨h1, h2, h3⟩ := hbd hzB
      refine ⟨by simp [hea, hGa, h1], by simp [heb, hGb, h2], ?_⟩
      have hc2 : 0 < c⁻¹ * c⁻¹ := mul_pos (inv_pos.2 hc) (inv_pos.2 hc)
      simp only [Pi.smul_apply, smul_eq_mul]
      nlinarith [mul_neg_of_pos_of_neg hc2 h3]
    · obtain ⟨h1, h2, h3⟩ := hint hzB
      exact ⟨by simp [hea, hGa, h1], by simp [heb, hGb, h2],
        fun e => h3 (smul_right_injective _ (inv_ne_zero hc.ne') e)⟩

end HandleCalculus.LineField

end
