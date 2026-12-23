import Canon.Other.Proofs.Lemmas.Skein.ClassicalBasis.SectionEnds

/-!
# Moving a section of a graph region

A diagram that runs through a graph region along one section is isotopic to the diagram that runs
there along another section with the same germs at the sides. At a left end that closes at a marked
point the slope of the section may change.
-/

noncomputable section

open Set Filter
open scoped Manifold ContDiff Topology

namespace Canon.MarkedSurface

variable {S : MarkedSurface}

namespace GraphRegion

variable {R : GraphRegion S} {g g' : ℝ → ℝ} {τ : ℝ} {D : CurveDiagram S}

/-- A small change of a section moves a diagram by an isotopy. -/
lemma IsSmallStep.exists_isIsotopic (h : R.IsSmallStep g g' τ)
    (hD : D.image ∩ R.carrier = R.graph g) :
    ∃ D' : CurveDiagram S, D.IsIsotopic D' ∧ D'.image ∩ R.carrier = R.graph g' ∧
      D'.image \ R.carrier = D.image \ R.carrier := by
  obtain ⟨K, hK, hKs, hoff⟩ := h.exists_support
  obtain ⟨e0, -, esm, efree, eimm, einj, efix⟩ := R.openCoords.extend_props R.isOpen_bandRegion
    (openCoords_source R ▸ R.carrier_subset_freePoints) hK.isClosed (openCoords_source R ▸ hKs)
    (fun z _ => stepMap_zero z) h.contDiffOn h.mapsTo h.injOn (fun s z hz => h.injective_fderiv s
      hz)
    hoff
  set F := R.surfaceStep g g' τ
  have hg := h.isSection
  have hsmc : ∀ i, D.isArc i = true →
      ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ (D.curve i) (paramDomain true) := fun i hi => by
    have := D.isTransverse.contMDiffOn i
    rwa [hi] at this
  have hendne : ∀ i, D.isArc i = true → ∀ β, endVelocity S (D.curve i) β ≠ 0 := fun i hi β => by
    have := D.isTransverse.2.2.1 i (endParam β) (by rw [hi]; exact endParam_mem_paramDomain β)
    rw [hi] at this
    cases β <;> simpa [endVelocity] using this
  have hsigma : ∀ s, R.lo R.a = R.hi R.a → slopeAt R g g' s ∈
      Ioo (derivWithin R.lo (Icc R.a R.b) R.a) (derivWithin R.hi (Icc R.a R.b) R.a) := fun s hcl
        => by
    have h := (convex_Ioo _ _).add_smul_sub_mem (hg.2.2.2 hcl).2 (h.isSection'.2.2.2 hcl).2
      ⟨Real.smoothTransition.nonneg s, Real.smoothTransition.le_one s⟩
    exact h
  refine Exists.imp ?_ (CurveDiagram.exists_isIsotopic_map (D := D) (F := F) e0 esm efree eimm
    einj efix (fun i hi β s => ?_) (fun i hi β s => ?_) fun i j hi hj α β hαβ hne s r hr hv => ?_)
  · rintro D' ⟨hiso, himg⟩
    refine ⟨hiso, ?_⟩
    rw [himg]
    obtain ⟨h1, h2⟩ := R.openCoords.extend_image h.mapsTo D.image 1
    rw [openCoords_source] at h1 h2
    refine ⟨h2.trans ?_, h1⟩
    have hset : {z | z ∈ R.openCoords.target ∧ R.openCoords.invFun z ∈ D.image} =
        (fun u => planePoint u (g u)) '' Ioo R.a R.b := by
      ext z
      constructor
      · rintro ⟨hz, hzD⟩
        obtain ⟨u, hu, hzu⟩ := hD.subset ⟨hzD, ⟨z, hz, rfl⟩⟩
        exact ⟨u, hu, R.coords.symm.injOn (R.bandRegion_subset_target (hg.mem_band hu))
          (R.bandRegion_subset_target hz) hzu⟩
      · rintro ⟨u, hu, rfl⟩
        exact ⟨hg.mem_band hu, (hD.symm.subset ⟨u, hu, rfl⟩).1⟩
    rw [hset, ← image_comp, ← image_comp]
    refine image_congr fun u hu => ?_
    show R.coords.invFun (R.stepMap g g' τ 1 (planePoint u (g u))) = _
    rw [h.stepMap_graph 1 hu, Real.smoothTransition.one, one_mul, add_sub_cancel]
  · rcases end_cases hg hD hi β with ho | ⟨hcl, hv, d, -, hU, -, hev⟩
    · exact (still_end (g := g) (g' := g') (τ := τ) hi β ho s).1
    · exact (h.moved_end hi β hcl hv hU hev s).1
  · rcases end_cases hg hD hi β with ho | ⟨hcl, hv, d, hd, hU, -, hev⟩
    · rw [(still_end (g := g) (g' := g') (τ := τ) hi β ho s).2]
      exact ⟨hendne i hi β, (D.isTransverse.2.2.2.1 i hi β).2⟩
    · have hw := (h.moved_end hi β hcl hv hU hev s).2
      refine ⟨fun h0 => ?_, fun hbd h0 => ?_⟩
      · rw [h0] at hw
        have h1 := congrArg (fun w : EuclideanSpace ℝ (Fin 2) => w 0) ((map_zero _).symm.trans hw)
        simp [planePoint] at h1
        rcases h1 with h1 | h1 <;> simp [h1] at hd
      · have hwin := R.left_end.resolve_left (fun h => h.ne hcl)
        set k := (bif β then (-1 : ℝ) else 1) * d
        rw [hv] at hbd
        refine hwin.2.2.2 hbd (slopeAt R g g' s) (Ioo_subset_Icc_self (hsigma s hcl))
          (k⁻¹ • endVelocity S (fun t => F s (D.curve i t)) β) ?_ (by simp [h0])
        refine (map_smul _ _ _).trans ?_
        rw [show R.coords.invFun (planePoint R.a (R.lo R.a)) = R.vertex from rfl, hw, smul_smul,
          inv_mul_cancel₀ hd.ne', one_smul]
  · rcases end_cases hg hD hi α with ho | ⟨hcl, hvi, d, hd, hU, hU', hev⟩ <;>
      rcases end_cases hg hD hj β with ho' | ⟨hcl', hvj, d', hd', hUj, hUj', hevj⟩
    · rw [(still_end (g := g) (g' := g') (τ := τ) hi α ho s).2, (still_end (g := g) (g' := g') (τ
        := τ) hj β ho' s).2] at hv
      exact D.isTransverse.2.2.2.2.2.2.2 i j hi hj α β hαβ hne r hr hv
    · exact false_of_common_direction hαβ hr (still_end (g := g) (g' := g') (τ := τ) hi α ho s).2
        ho hvj hd'
        (h.moved_end hj β hcl' hvj hUj hevj s).2 (hsigma s hcl') hcl' hv (hsmc i hi)
    · refine false_of_common_direction hαβ.symm (inv_pos.2 hr) (still_end (g := g) (g' := g') (τ
        := τ) hj β ho' s).2 ho' hvi hd
        (h.moved_end hi α hcl hvi hU hev s).2 (hsigma s hcl) hcl ?_ (hsmc j hj)
      rw [hv, inv_smul_smul₀ hr.ne']
    · -- two ends along one section have one direction
      have hx := (hev.self_of_nhdsWithin (endParam_mem_paramDomain α)).1
      have hxj := (hevj.self_of_nhdsWithin (endParam_mem_paramDomain β)).1
      have e1 := differential_endVelocity R.coords (hsmc i hi _ (endParam_mem_paramDomain α)) hx
        (v := d • planePoint 1 (derivWithin g (Icc R.a R.b) R.a)) (by
          rw [planePoint_smul, mul_one]
          exact (hasDerivWithinAt_planePoint hU hU').congr_of_eventuallyEq
            (Eventually.of_forall fun t => (GraphRegion.planePoint_eta _).symm)
            (GraphRegion.planePoint_eta _).symm)
      have e2 := differential_endVelocity R.coords (hsmc j hj _ (endParam_mem_paramDomain β)) hxj
        (v := d' • planePoint 1 (derivWithin g (Icc R.a R.b) R.a)) (by
          rw [planePoint_smul, mul_one]
          exact (hasDerivWithinAt_planePoint hUj hUj').congr_of_eventuallyEq
            (Eventually.of_forall fun t => (GraphRegion.planePoint_eta _).symm)
            (GraphRegion.planePoint_eta _).symm)
      rw [smul_smul] at e1 e2
      rw [hvi] at e1 hx; rw [hvj] at e2
      refine D.isTransverse.2.2.2.2.2.2.2 i j hi hj α β hαβ hne
        (((bif α then (-1 : ℝ) else 1) * d) / ((bif β then (-1 : ℝ) else 1) * d')) (div_pos hd hd')
        (R.coords.injective_differential hx ?_)
      refine e1.trans (Eq.trans ?_ (map_smul _ _ _).symm)
      rw [e2, smul_smul, div_mul_cancel₀ _ hd'.ne']

/-- A diagram that runs through a region along one section is isotopic to the diagram that runs
along another section with the same germs at the sides, and agrees with it outside. -/
theorem exists_isIsotopic_section (hg : R.IsSection g) (hg' : R.IsSection g')
    (hb : g =ᶠ[𝓝[Icc R.a R.b] R.b] g')
    (ha : R.lo R.a < R.hi R.a → g =ᶠ[𝓝[Icc R.a R.b] R.a] g')
    (hD : D.image ∩ R.carrier = R.graph g) :
    ∃ D' : CurveDiagram S, D.IsIsotopic D' ∧ D'.image ∩ R.carrier = R.graph g' ∧
      D'.image \ R.carrier = D.image \ R.carrier := by
  obtain ⟨τ₁, hτ₁, -, hm₁⟩ := hg.exists_margin
  obtain ⟨τ₂, hτ₂, -, hm₂⟩ := hg'.exists_margin
  set τ := min τ₁ τ₂
  obtain ⟨L, hL, hL₁, hL₂⟩ := exists_bound_marginCutoff τ
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * L)
  have hN0 : (0 : ℝ) < N := by linarith
  -- the intermediate sections
  set G : ℕ → ℝ → ℝ := fun k u => g u + (k / N : ℝ) * (g' u - g u)
  have hk : ∀ k, k ≤ N → (k / N : ℝ) ∈ Icc (0 : ℝ) 1 := fun k hk =>
    ⟨by positivity, (div_le_one hN0).2 (by exact_mod_cast hk)⟩
  have hdiff : ∀ k u, G (k + 1) u - G k u = (1 / N : ℝ) * (g' u - g u) := fun k u => by
    simp only [G]; push_cast; ring
  have hgerm : ∀ {l : Filter ℝ} (k : ℕ), g =ᶠ[l] g' → G k =ᶠ[l] G (k + 1) := fun k h => by
    filter_upwards [h] with u hu
    simp [G, hu]
  have hstep : ∀ k, k + 1 ≤ N → R.IsSmallStep (G k) (G (k + 1)) τ := fun k hk1 => by
    have hbound : ∀ u ∈ Ioo R.a R.b, |G (k + 1) u - G k u| * L ≤ R.width u / 2 := fun u hu => by
      have h1 := hg.2.1 u (Ioo_subset_Ioc_self hu)
      have h2 := hg'.2.1 u (Ioo_subset_Ioc_self hu)
      have hd : |g' u - g u| ≤ R.width u := abs_le.2
        ⟨by rw [GraphRegion.width]; linarith [h1.2, h2.1], by
          rw [GraphRegion.width]; linarith [h1.1, h2.2]⟩
      rw [hdiff, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / N), div_mul_eq_mul_div, one_mul,
        div_mul_eq_mul_div, div_le_iff₀ hN0]
      nlinarith [mul_le_mul_of_nonneg_right hd hL.le, R.width_pos (Ioo_subset_Ioc_self hu)]
    refine ⟨hg.combination hg' (hk k (by omega)), hg.combination hg' (hk (k + 1) hk1),
      lt_min hτ₁ hτ₂, fun u hu => ?_, fun u hu r hr r' hr' => ?_, fun u hu r hr => ?_,
      hgerm k hb, fun h => hgerm k (ha h)⟩
    · obtain ⟨ht0, ht1⟩ := hk k (by omega)
      obtain ⟨p1, q1⟩ := hm₁ u hu
      obtain ⟨p2, q2⟩ := hm₂ u hu
      have hW := (R.width_pos hu).le
      have l1 := mul_le_mul_of_nonneg_right (min_le_left τ₁ τ₂) hW
      have l2 := mul_le_mul_of_nonneg_right (min_le_right τ₁ τ₂) hW
      constructor <;> simp only [G] <;>
        nlinarith [mul_le_mul_of_nonneg_left (l1.trans p1) (sub_nonneg.2 ht1),
          mul_le_mul_of_nonneg_left (l2.trans p2) ht0,
          mul_le_mul_of_nonneg_left (l1.trans q1) (sub_nonneg.2 ht1),
          mul_le_mul_of_nonneg_left (l2.trans q2) ht0]
    · rw [abs_mul]
      calc |G (k + 1) u - G k u| * |marginCutoff τ r - marginCutoff τ r'|
          ≤ |G (k + 1) u - G k u| * (L * |r - r'|) :=
            mul_le_mul_of_nonneg_left (hL₂ r hr r' hr') (abs_nonneg _)
        _ = |G (k + 1) u - G k u| * L * |r - r'| := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (hbound u hu) (abs_nonneg _)
    · rw [abs_mul]
      exact (mul_le_mul_of_nonneg_left (hL₁ r hr) (abs_nonneg _)).trans (hbound u hu)
  have key : ∀ k, k ≤ N → ∃ D' : CurveDiagram S, D.IsIsotopic D' ∧
      D'.image ∩ R.carrier = R.graph (G k) ∧ D'.image \ R.carrier = D.image \ R.carrier := by
    intro k
    induction k with
    | zero => exact fun _ => ⟨D, .refl _, by simpa [G] using hD, rfl⟩
    | succ k ih =>
      intro hk1
      obtain ⟨D₁, h1, h2, h3⟩ := ih (by omega)
      obtain ⟨D₂, h4, h5, h6⟩ := (hstep k hk1).exists_isIsotopic h2
      exact ⟨D₂, h1.trans _ _ _ h4, h5, h6.trans h3⟩
  have hGN : G N = g' := by funext u; simp [G, hN0.ne']
  exact hGN ▸ key N le_rfl

end GraphRegion

end Canon.MarkedSurface

end
