import Canon.Other.Proofs.Lemmas.Skein.ClassicalBasis.SubRegion

/-!
# Moving two sections

A diagram that runs through a graph region along two sections, one below the other, is isotopic to
the diagram that runs there along any two such sections with the same germs at the sides: the lower
one steps below both, then the upper one and then the lower one move to their places.
-/

noncomputable section

open Set Filter
open scoped Manifold ContDiff Topology

namespace Canon.MarkedSurface

variable {S : MarkedSurface}

/-- Changing the points in a part of a set changes them in the set only. -/
lemma inter_sdiff_of_part {α : Type*} {P P' Q C : Set α} {X : Set α} (hQ : Q ⊆ C)
    (hin : P' ∩ Q = X) (hout : P' \ Q = P \ Q) :
    P' ∩ C = X ∪ ((P ∩ C) \ Q) ∧ P' \ C = P \ C := by
  constructor
  · rw [← hin, inter_sdiff_right_comm, ← hout]
    ext x
    simp only [mem_inter_iff, mem_union, Set.mem_sdiff]
    constructor
    · intro h; by_cases hx : x ∈ Q <;> simp_all
    · rintro (h | h)
      · exact ⟨h.1, hQ h.2⟩
      · exact ⟨h.1.1, h.2⟩
  · rw [← union_eq_right.2 hQ, ← Set.sdiff_sdiff, hout, Set.sdiff_sdiff]

namespace GraphRegion

variable {R : GraphRegion S} {g k g' : ℝ → ℝ} {D : CurveDiagram S}

lemma graph_sdiff_below (hk : R.IsSection k) : R.graph k \ (R.below hk).carrier = R.graph k := by
  refine sdiff_eq_left.2 (disjoint_left.2 ?_)
  rintro _ ⟨u, hu, rfl⟩ ⟨z, hz, he⟩
  have hzu := R.coords.symm.injOn ((R.below hk).bandRegion_subset_target hz)
    (R.bandRegion_subset_target (hk.mem_band hu)) he
  exact absurd hz.2.2 (by simp [below, hzu])

lemma graph_sdiff_above (hg : R.IsSection g) : R.graph g \ (R.above hg).carrier = R.graph g := by
  refine sdiff_eq_left.2 (disjoint_left.2 ?_)
  rintro _ ⟨u, hu, rfl⟩ ⟨z, hz, he⟩
  have hzu := R.coords.symm.injOn ((R.above hg).bandRegion_subset_target hz)
    (R.bandRegion_subset_target (hg.mem_band hu)) he
  exact absurd hz.2.1 (by simp [above, hzu])

lemma graph_subset_below {j : ℝ → ℝ} (hk : R.IsSection k) (h : (R.below hk).IsSection j) :
    R.graph j ⊆ (R.below hk).carrier := by
  rintro _ ⟨u, hu, rfl⟩
  exact ⟨_, h.mem_band hu, rfl⟩

lemma graph_subset_above {j : ℝ → ℝ} (hk : R.IsSection k) (h : (R.above hk).IsSection j) :
    R.graph j ⊆ (R.above hk).carrier := by
  rintro _ ⟨u, hu, rfl⟩
  exact ⟨_, h.mem_band hu, rfl⟩

/-- The lower of two sections moves below the upper one. -/
lemma exists_isIsotopic_lower (hg : R.IsSection g) (hg' : R.IsSection g') (hk : R.IsSection k)
    (h : R.Precedes g k) (h' : R.Precedes g' k) (hb : g =ᶠ[𝓝[Icc R.a R.b] R.b] g')
    (ha : R.lo R.a < R.hi R.a → g =ᶠ[𝓝[Icc R.a R.b] R.a] g')
    (hD : D.image ∩ R.carrier = R.graph g ∪ R.graph k) :
    ∃ D' : CurveDiagram S, D.IsIsotopic D' ∧
      D'.image ∩ R.carrier = R.graph g' ∪ R.graph k ∧
      D'.image \ R.carrier = D.image \ R.carrier := by
  have hs := h.isSection_below hg hk
  obtain ⟨D', hiso, hin, hout⟩ := exists_isIsotopic_section hs (h'.isSection_below hg' hk) hb
    (fun hop => ha (hop.trans_le (hk.mem_Icc_bounds (left_mem_Icc.2 R.lt.le)).2))
    (inter_below_carrier hk hg h hD)
  obtain ⟨h1, h2⟩ := inter_sdiff_of_part (below_carrier_subset hk) hin hout
  refine ⟨D', hiso, ?_, h2⟩
  rw [h1, hD, union_sdiff_distrib, graph_sdiff_below hk,
    sdiff_eq_empty.2 (graph_subset_below hk hs), empty_union]
  rfl

/-- The upper of two sections moves above the lower one. -/
lemma exists_isIsotopic_upper (hg : R.IsSection g) (hg' : R.IsSection g') (hk : R.IsSection k)
    (h : R.Precedes k g) (h' : R.Precedes k g') (hb : g =ᶠ[𝓝[Icc R.a R.b] R.b] g')
    (ha : R.lo R.a < R.hi R.a → g =ᶠ[𝓝[Icc R.a R.b] R.a] g')
    (hD : D.image ∩ R.carrier = R.graph k ∪ R.graph g) :
    ∃ D' : CurveDiagram S, D.IsIsotopic D' ∧
      D'.image ∩ R.carrier = R.graph k ∪ R.graph g' ∧
      D'.image \ R.carrier = D.image \ R.carrier := by
  have hs := h.isSection_above hk hg
  obtain ⟨D', hiso, hin, hout⟩ := exists_isIsotopic_section hs (h'.isSection_above hk hg') hb
    (fun hop => ha ((hk.mem_Icc_bounds (left_mem_Icc.2 R.lt.le)).1.trans_lt hop))
    (inter_above_carrier hg hk h hD)
  obtain ⟨h1, h2⟩ := inter_sdiff_of_part (above_carrier_subset hk) hin hout
  refine ⟨D', hiso, ?_, h2⟩
  rw [h1, hD, union_sdiff_distrib, graph_sdiff_above hk,
    sdiff_eq_empty.2 (graph_subset_above hk hs), union_empty, union_comm]
  rfl

/-- Below two sections, the first of them, there is a section with the germs of the first. -/
lemma exists_lower_section {U₁ U₂ : ℝ → ℝ} (hg : R.IsSection g)
    (h₂ : R.IsSection U₂) (hgU : R.Precedes g U₁) (hb : ∀ᶠ u in 𝓝[Icc R.a R.b] R.b, g u < U₂ u)
    (ha : R.lo R.a < R.hi R.a → ∀ᶠ u in 𝓝[Icc R.a R.b] R.a, g u < U₂ u) :
    ∃ M, R.IsSection M ∧ R.Precedes M U₁ ∧ R.Precedes M U₂ ∧ g =ᶠ[𝓝[Icc R.a R.b] R.b] M ∧
      (R.lo R.a < R.hi R.a → g =ᶠ[𝓝[Icc R.a R.b] R.a] M) := by
  classical
  obtain ⟨δb, hδb, hbb⟩ := Metric.mem_nhdsWithin_iff.1 hb
  obtain ⟨δa, hδa, hba⟩ : ∃ δ > 0, R.lo R.a < R.hi R.a →
      ∀ u ∈ Icc R.a R.b, |u - R.a| < δ → g u < U₂ u := by
    by_cases hop : R.lo R.a < R.hi R.a
    · obtain ⟨δ, hδ, h⟩ := Metric.mem_nhdsWithin_iff.1 (ha hop)
      exact ⟨δ, hδ, fun _ u hu hd => h ⟨by rwa [Metric.mem_ball, Real.dist_eq], hu⟩⟩
    · exact ⟨1, one_pos, fun h => absurd h hop⟩
  -- a cutoff at the two sides
  set φb : ℝ → ℝ := fun u => Real.smoothTransition (4 * (u - (R.b - δb / 2)) / δb)
  set φa : ℝ → ℝ := fun u => if R.lo R.a < R.hi R.a then
    Real.smoothTransition (4 * (R.a + δa / 2 - u) / δa) else 0
  set φ : ℝ → ℝ := fun u => 1 - (1 - φb u) * (1 - φa u)
  have hφb : ∀ u, φb u ∈ Icc (0 : ℝ) 1 := fun u =>
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have hφa : ∀ u, φa u ∈ Icc (0 : ℝ) 1 := fun u => by
    by_cases h : R.lo R.a < R.hi R.a <;>
      simp [φa, h, Real.smoothTransition.nonneg, Real.smoothTransition.le_one]
  have hφ : ∀ u, φ u ∈ Icc (0 : ℝ) 1 := fun u => by
    have := hφb u; have := hφa u
    constructor <;> simp only [φ] <;> nlinarith [(hφb u).1, (hφb u).2, (hφa u).1, (hφa u).2]
  have hφs : ContDiff ℝ ∞ φ := by
    have h1 : ContDiff ℝ ∞ φb := Real.smoothTransition.contDiff.comp (by fun_prop)
    have h2 : ContDiff ℝ ∞ φa := by
      by_cases h : R.lo R.a < R.hi R.a
      · simp only [φa, if_pos h]; exact Real.smoothTransition.contDiff.comp (by fun_prop)
      · simp only [φa, if_neg h]; exact contDiff_const
    exact contDiff_const.sub ((contDiff_const.sub h1).mul (contDiff_const.sub h2))
  have hφ0 : ∀ u ∈ Icc R.a R.b, φ u ≠ 0 → g u < U₂ u := fun u hu hne => by
    by_cases h1 : u ≤ R.b - δb / 2
    · by_cases hop : R.lo R.a < R.hi R.a
      · refine hba hop u hu ?_
        rw [abs_of_nonneg (by linarith [hu.1])]
        by_contra h2
        refine hne ?_
        simp only [φ, φb, φa, if_pos hop]
        rw [Real.smoothTransition.zero_of_nonpos (x := 4 * (u - (R.b - δb / 2)) / δb)
          (div_nonpos_of_nonpos_of_nonneg (by linarith) hδb.le),
            Real.smoothTransition.zero_of_nonpos
          (div_nonpos_of_nonpos_of_nonneg (by linarith [not_lt.1 h2]) hδa.le)]
        ring
      · refine absurd ?_ hne
        simp only [φ, φb, φa, if_neg hop]
        rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith)
          hδb.le)]
        ring
    · refine hbb ⟨?_, hu⟩
      rw [Metric.mem_ball, Real.dist_eq, abs_of_nonpos (by linarith [hu.2])]
      linarith [not_le.1 h1]
  -- a factor with which the distance to the lower bound fits below the second section
  have hd : ∀ f : ℝ → ℝ, ContDiffOn ℝ ∞ f (Icc R.a R.b) →
      HasDerivWithinAt f (derivWithin f (Icc R.a R.b) R.a) (Icc R.a R.b) R.a := fun f hf =>
    (hf.differentiableOn (by simp) _ (left_mem_Icc.2 R.lt.le)).hasDerivWithinAt
  obtain ⟨τ, hτ, hτle⟩ := exists_pos_mul_le (f := fun u => U₂ u - R.lo u)
    (W := fun u => g u - R.lo u) R.lt (h₂.1.continuousOn.sub R.contDiffOn_lo.continuousOn)
    (hg.1.continuousOn.sub R.contDiffOn_lo.continuousOn)
    (fun u hu => sub_pos.2 (h₂.2.1 u hu).1) (fun u hu => sub_pos.2 (hg.2.1 u hu).1) (by
      rcases R.left_end with ho | ⟨ho, -⟩
      · exact .inl ⟨sub_pos.2 (h₂.2.2.1 ho).1, sub_pos.2 (hg.2.2.1 ho).1⟩
      · exact .inr ⟨sub_eq_zero.2 (h₂.2.2.2 ho).1, sub_eq_zero.2 (hg.2.2.2 ho).1, _, _,
          sub_pos.2 (h₂.2.2.2 ho).2.1, sub_pos.2 (hg.2.2.2 ho).2.1,
          (hd _ h₂.1).sub (hd _ R.contDiffOn_lo), (hd _ hg.1).sub (hd _ R.contDiffOn_lo)⟩)
  set l' := derivWithin R.lo (Icc R.a R.b) R.a
  obtain ⟨c, hc, hc1, hc2⟩ : ∃ c > 0, c < τ ∧ (R.lo R.a = R.hi R.a →
      c * (derivWithin g (Icc R.a R.b) R.a - l') < derivWithin U₂ (Icc R.a R.b) R.a - l') := by
    rcases R.left_end with ho | ⟨ho, -⟩
    · exact ⟨τ / 2, half_pos hτ, half_lt_self hτ, fun h => absurd h ho.ne⟩
    · have h1 := sub_pos.2 (hg.2.2.2 ho).2.1
      have h2 := sub_pos.2 (h₂.2.2.2 ho).2.1
      refine ⟨min (τ / 2) ((derivWithin U₂ (Icc R.a R.b) R.a - l') / 2 /
        (derivWithin g (Icc R.a R.b) R.a - l')), lt_min (half_pos hτ) (by positivity),
        (min_le_left _ _).trans_lt (half_lt_self hτ), fun _ => ?_⟩
      refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right (min_le_right _ _) h1.le) ?_
      rw [div_mul_cancel₀ _ h1.ne']
      exact half_lt_self h2
  set lam := min c (1 / 2)
  have hlam : 0 < lam ∧ lam ≤ 1 / 2 ∧ lam ≤ c :=
    ⟨lt_min hc (by norm_num), min_le_right _ _, min_le_left _ _⟩
  set M : ℝ → ℝ := fun u => R.lo u + (g u - R.lo u) * (lam + (1 - lam) * φ u)
  have hMg : ∀ u, R.lo u ≤ g u → M u ≤ g u := fun u hu => by
    simp only [M]; nlinarith [mul_nonneg (sub_nonneg.2 hu) (mul_nonneg
      (show 0 ≤ 1 - lam by linarith [hlam.2.1]) (sub_nonneg.2 (hφ u).2))]
  have hMlo : ∀ u, R.lo u < g u → R.lo u < M u := fun u hu => lt_add_of_pos_right _
    (mul_pos (sub_pos.2 hu) (by nlinarith [(hφ u).1, hlam.1, hlam.2.1]))
  have hM2 : ∀ u ∈ Icc R.a R.b, R.lo u < g u → lam * (g u - R.lo u) < U₂ u - R.lo u →
      M u < U₂ u := fun u hu hlo hlt => by
    by_cases hne : φ u = 0
    · simp only [M, hne, mul_zero, add_zero]; linarith
    · exact (hMg u hlo.le).trans_lt (hφ0 u hu hne)
  have hsm : ContDiffOn ℝ ∞ M (Icc R.a R.b) := R.contDiffOn_lo.add
    ((hg.1.sub R.contDiffOn_lo).mul (contDiff_const.add (contDiff_const.mul hφs)).contDiffOn)
  have hφwedge : R.lo R.a = R.hi R.a → φ =ᶠ[𝓝 R.a] fun _ => φ R.a := fun hcl => by
    have hlt : R.a < R.b - δb / 2 ∨ R.b - δb / 2 ≤ R.a := lt_or_ge _ _
    rcases hlt with hlt | hle
    · have hz : ∀ u < R.b - δb / 2, φ u = 0 := fun u hu => by
        simp only [φ, φb, φa, if_neg hcl.not_lt]
        rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith)
          hδb.le)]
        ring
      filter_upwards [Iio_mem_nhds hlt] with u hu
      rw [hz u hu, hz R.a hlt]
    · refine absurd (hbb ⟨?_, left_mem_Icc.2 R.lt.le⟩) ?_
      · rw [Metric.mem_ball, Real.dist_eq, abs_of_nonpos (by linarith [R.lt])]
        linarith
      · simp [(hg.2.2.2 hcl).1, (h₂.2.2.2 hcl).1]
  have hM' : R.lo R.a = R.hi R.a → derivWithin M (Icc R.a R.b) R.a =
      l' + (derivWithin g (Icc R.a R.b) R.a - l') * (lam + (1 - lam) * φ R.a) := fun hcl => by
    refine HasDerivWithinAt.derivWithin ?_ (uniqueDiffOn_Icc R.lt _ (left_mem_Icc.2 R.lt.le))
    refine ((hd _ R.contDiffOn_lo).add (((hd _ hg.1).sub (hd _ R.contDiffOn_lo)).mul_const
      (lam + (1 - lam) * φ R.a))).congr_of_eventuallyEq ?_ rfl
    filter_upwards [nhdsWithin_le_nhds (hφwedge hcl)] with u hu
    simp [M, hu]
  have hφclosed : R.lo R.a = R.hi R.a → φ R.a = 0 := fun hcl => by
    by_contra hne
    exact absurd (hφ0 R.a (left_mem_Icc.2 R.lt.le) hne)
      (by simp [(hg.2.2.2 hcl).1, (h₂.2.2.2 hcl).1])
  have hsec : R.IsSection M := ⟨hsm, fun u hu =>
      ⟨hMlo u (hg.2.1 u hu).1, (hMg u (hg.2.1 u hu).1.le).trans_lt (hg.2.1 u hu).2⟩,
    fun ho => ⟨hMlo _ (hg.2.2.1 ho).1, (hMg _ (hg.2.2.1 ho).1.le).trans_lt (hg.2.2.1 ho).2⟩,
    fun ho => by
      obtain ⟨e, h1, h2⟩ := hg.2.2.2 ho
      refine ⟨by simp [M, e], ?_⟩
      rw [hM' ho, hφclosed ho, mul_zero, add_zero]
      constructor <;> nlinarith [hlam.1, hlam.2.1]⟩
  refine ⟨M, hsec, ⟨fun u hu => (hMg u (hg.2.1 u hu).1.le).trans_lt (hgU.1 u hu),
      fun ho => (hMg _ (hg.2.2.1 ho).1.le).trans_lt (hgU.2.1 ho), fun ho => ?_⟩,
    ⟨fun u hu => hM2 u (Ioc_subset_Icc_self hu) (hg.2.1 u hu).1 ?_, fun ho => ?_, fun ho => ?_⟩,
    ?_, fun ho => ?_⟩
  · rw [hM' ho, hφclosed ho]
    nlinarith [hgU.2.2 ho, (hg.2.2.2 ho).2.1, hlam.2.1]
  · have h1 := sub_pos.2 (hg.2.1 u hu).1
    nlinarith [hτle u hu, mul_lt_mul_of_pos_right (hlam.2.2.trans_lt hc1) h1]
  · exact (hMg _ (hg.2.2.1 ho).1.le).trans_lt
      (hba ho R.a (left_mem_Icc.2 R.lt.le) (by simpa using hδa))
  · rw [hM' ho, hφclosed ho]
    nlinarith [hc2 ho, (hg.2.2.2 ho).2.1, hlam.2.2]
  · filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds (show R.b - δb / 4 < R.b by linarith)),
      self_mem_nhdsWithin] with u hu _
    have h1 : φb u = 1 := Real.smoothTransition.one_of_one_le (by
      rw [le_div_iff₀ hδb]; linarith [mem_Ioi.1 hu])
    simp [M, φ, h1]
  · filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds (show R.a < R.a + δa / 4 by linarith))] with
      u hu
    have h1 : φa u = 1 := by
      simp only [φa, if_pos ho]
      exact Real.smoothTransition.one_of_one_le (by
        rw [le_div_iff₀ hδa]; linarith [mem_Iio.1 hu])
    simp [M, φ, h1]

/-- A diagram along two sections, one below the other, is isotopic to the one along two others
with the same germs at the sides. -/
theorem exists_isIsotopic_pair {G₁ G₂ L U : ℝ → ℝ} (h₁ : R.IsSection G₁) (h₂ : R.IsSection G₂)
    (hL : R.IsSection L) (hU : R.IsSection U) (h : R.Precedes G₁ G₂) (h' : R.Precedes L U)
    (hbL : G₁ =ᶠ[𝓝[Icc R.a R.b] R.b] L) (hbU : G₂ =ᶠ[𝓝[Icc R.a R.b] R.b] U)
    (haL : R.lo R.a < R.hi R.a → G₁ =ᶠ[𝓝[Icc R.a R.b] R.a] L)
    (haU : R.lo R.a < R.hi R.a → G₂ =ᶠ[𝓝[Icc R.a R.b] R.a] U)
    (hD : D.image ∩ R.carrier = R.graph G₁ ∪ R.graph G₂) :
    ∃ D' : CurveDiagram S, D.IsIsotopic D' ∧ D'.image ∩ R.carrier = R.graph L ∪ R.graph U ∧
      D'.image \ R.carrier = D.image \ R.carrier := by
  have hlt : ∀ {x : ℝ}, x ∈ Icc R.a R.b → L x < U x →
      G₁ =ᶠ[𝓝[Icc R.a R.b] x] L → ∀ᶠ u in 𝓝[Icc R.a R.b] x, G₁ u < U u := fun hx hlt he => by
    filter_upwards [he, (((hU.1.continuousOn _ hx).sub (hL.1.continuousOn _
      hx))).eventually_const_lt
      (sub_pos.2 hlt)] with u h1 h2
    linarith [show L u < U u from sub_pos.1 h2, h1]
  obtain ⟨M, hM, hM2, hMU, hgb, hga⟩ := exists_lower_section h₁ hU h
    (hlt (right_mem_Icc.2 R.lt.le) (h'.1 _ ⟨R.lt, le_rfl⟩) hbL)
    (fun ho => hlt (left_mem_Icc.2 R.lt.le) (h'.2.1 ho) (haL ho))
  obtain ⟨D₁, i₁, e₁, o₁⟩ := exists_isIsotopic_lower h₁ hM h₂ h hM2 hgb hga hD
  obtain ⟨D₂, i₂, e₂, o₂⟩ := exists_isIsotopic_upper h₂ hU hM hM2 hMU hbU haU e₁
  obtain ⟨D₃, i₃, e₃, o₃⟩ := exists_isIsotopic_lower hM hL hU hMU h' (hgb.symm.trans hbL)
    (fun ho => (hga ho).symm.trans (haL ho)) e₂
  exact ⟨D₃, i₁.trans _ _ _ (i₂.trans _ _ _ i₃), e₃, o₃.trans (o₂.trans o₁)⟩

end GraphRegion

end Canon.MarkedSurface

end
