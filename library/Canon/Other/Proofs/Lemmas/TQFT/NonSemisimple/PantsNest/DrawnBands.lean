import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.PantsNest.MovedPicture

/-!
# The bands that draw a strand

In the drawing each point of a band is the point of its strand at that height, and each strand is
run through by its bands over all the heights of the cube that it passes.

## Main results

* `Canon.RoundPants.viewedCurve_eq_strandPoint`;
* `Canon.RoundPants.exists_band_param`.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff Topology

namespace Canon.RoundPants

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {σ : Bool} {k l p : ℤ}

/-- Within the heights of the box a band is on its strand in the drawing, between the sides. -/
theorem viewedCurve_eq_strandPoint {q : NestBand} {t : ℝ} (ht : t ∈ Icc (bandLo q) (bandHi q))
    (hz : movedCurve σ k l p q t 2 ∈ Icc nestBottom nestTop') :
    viewedCurve σ k l p q t =
        strandPoint σ k l p (bandStrand σ q) (viewY (movedCurve σ k l p q t 2)) ∧
      movedCurve σ k l p q t 2 ∈ Icc (chainLo σ (bandStrand σ q)) (chainHi (bandStrand σ q)) ∧
      |viewedCurve σ k l p q t 0| < 1 := by
  obtain ⟨h1, h2, h3⟩ := movedCurve_mem_chain ht hz
  set z := movedCurve σ k l p q t 2
  have e : viewedCurve σ k l p q t = nestView σ (planePoint
      (chainX σ (outerOffset σ k l p) (innerOffset σ k l p) (bandStrand σ q) z) z) := by
    rw [viewedCurve, h2]
    rfl
  refine ⟨e.trans (nestView_chain σ k l p _ z), h1, ?_⟩
  rw [e, nestView_planePoint]
  simpa using abs_viewX_lt σ h3

/-- In the middle of the box the moves keep the heights of the bands. -/
theorem movedCurve_two_middle {q : NestBand} {t : ℝ} (ht : t ∈ Icc (bandLo q) (bandHi q))
    (h : bandCurve σ k l p q t 2 ∈ Icc (3 / 10 : ℝ) (23 / 10) ∨
      bandCurve σ k l p q t = planePoint 0 (11 / 4)) :
    movedCurve σ k l p q t 2 = bandCurve σ k l p q t 2 := by
  have hz : 3 / 10 ≤ bandCurve σ k l p q t 2 := by
    rcases h with h | h
    · exact h.1
    · rw [h, planePoint_two]; norm_num
  rcases band_regime (σ := σ) (k := k) (l := l) (p := p) ht with ⟨hn, hc⟩ |
      ⟨i, m, -, ρ, hρ, hs⟩ | ⟨m, -, ρ, -, hle, hs⟩
  · rw [movedCurve, nestMove_of_between σ hn.le fun i ↦ (hc i).le]
    simp [nestSlide]
  · exfalso
    rw [hs.curve_eq, centre_add_markDir, planePoint_two] at hz
    obtain rfl | rfl | rfl := fin_three m <;> simp at hz <;> linarith [hρ.2]
  · exfalso
    rcases h with h | h
    · have h2 := h.2
      rw [hs.curve_eq, zero_add, markDir, smul_planePoint, planePoint_two] at h2
      obtain rfl | rfl | rfl := fin_three m <;> simp at h2 <;> linarith
    · have e := congrArg norm (hs.curve_eq.symm.trans h)
      rw [zero_add, norm_smul, norm_markDir, mul_one, Real.norm_of_nonneg (by linarith)] at e
      have := norm_planePoint_le (x := 0) (z := 11 / 4) (c := 3) (by norm_num) (by norm_num)
      linarith

/-- Each band at a small sphere reaches below the box. -/
theorem exists_low_end (i m : Fin 3) :
    ∃ t ∈ Icc (bandLo (endBand σ i m)) (bandHi (endBand σ i m)),
      movedCurve σ k l p (endBand σ i m) t 2 ≤ 7 / 50 := by
  obtain ⟨t, ht, hs⟩ := exists_endBand_spoke (σ := σ) (k := k) (l := l) (p := p) i m
    (ρ := 1 / 4) ⟨le_rfl, by norm_num⟩
  refine ⟨t, ht, ?_⟩
  rw [movedCurve, hs.curve_eq, (nestMove_inner_spoke σ i m (by norm_num) (by norm_num)).1,
    nestCentre, centre_add_markDir, planePoint_two, innerStretch,
    nestScale_of_le (by norm_num)]
  obtain rfl | rfl | rfl := fin_three m <;> simp <;> norm_num

/-- Each band at the large sphere reaches above the box. -/
theorem exists_high_end (m : Fin 3) :
    ∃ t ∈ Icc (bandLo (outerEndBand m)) (bandHi (outerEndBand m)),
      29 / 10 ≤ movedCurve σ k l p (outerEndBand m) t 2 := by
  obtain ⟨t, ht, hs⟩ := exists_outerEndBand_spoke (σ := σ) (k := k) (l := l) (p := p) m
    (ρ := 4) (by obtain rfl | rfl | rfl := fin_three m <;> simp [endRange] <;> norm_num)
  refine ⟨t, ht, ?_⟩
  rw [movedCurve, hs.curve_eq, zero_add, (nestMove_outer_spoke σ m (.inl (by norm_num))).1,
    markDir, smul_planePoint, planePoint_two, outerStretch, outerScale_of_ge (by norm_num)]
  obtain rfl | rfl | rfl := fin_three m <;> simp <;> norm_num

theorem exists_endBand_inner {j : Fin 7} (hj : j ≠ 3) :
    ∃ i m, endBand σ i m = .inl (true, j) := by
  revert j σ
  decide

theorem exists_endBand_shell (m : Fin 3) : ∃ i, endBand σ i m = .inr m := by
  revert m σ
  decide

/-- A band takes on every height between two of its heights. -/
theorem exists_height {q : NestBand} {z : ℝ}
    (h₀ : ∃ t ∈ Icc (bandLo q) (bandHi q), movedCurve σ k l p q t 2 ≤ z)
    (h₁ : ∃ t ∈ Icc (bandLo q) (bandHi q), z ≤ movedCurve σ k l p q t 2) :
    ∃ t ∈ Icc (bandLo q) (bandHi q), movedCurve σ k l p q t 2 = z := by
  obtain ⟨t, ht, h⟩ := h₀
  obtain ⟨u, hu, h'⟩ := h₁
  have hc : Continuous fun t ↦ movedCurve σ k l p q t 2 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp
      (continuous_iff_continuousAt.2 fun s ↦ (hasDerivAt_movedCurve σ k l p q s).continuousAt)
  obtain ⟨v, hv, e⟩ := intermediate_value_uIcc hc.continuousOn
    (show z ∈ uIcc (movedCurve σ k l p q t 2) (movedCurve σ k l p q u 2) from
      Icc_subset_uIcc ⟨h, h'⟩)
  exact ⟨v, uIcc_subset_Icc ht hu hv, e⟩

/-- The heights at the junctions of the branchlets. -/
theorem movedCurve_junction {b : Bool} {j : Fin 7} {t z : ℝ}
    (ht : t ∈ Icc (bandLo (.inl (b, j))) (bandHi (.inl (b, j)))) (hz : coreZ (arcAt j) t = z)
    (h : (bif b then z / 4 else z) ∈ Icc (3 / 10 : ℝ) (23 / 10) ∨ b = false ∧ j = 3 ∧ z = 11 / 4) :
    movedCurve σ k l p (.inl (b, j)) t 2 = bif b then z / 4 else z := by
  have e : bandCurve σ k l p (.inl (b, j)) t 2 = bif b then z / 4 else z := by
    cases b <;> simp [bandCurve, core, inner_shrink_eq, hz]
  rw [movedCurve_two_middle ht ?_, e]
  rcases h with h | ⟨rfl, rfl, rfl⟩
  · exact .inl (e.symm ▸ h)
  · refine .inr ?_
    simp [bandCurve, core, coreX, arcAt] at hz ⊢
    simp [hz]

/-- A branchlet of the outer pants runs from its seam or its coupon to the coupon, the top of the
arch or the large sphere. -/
theorem outer_band_ends (j : Fin 7) :
    (∃ t ∈ Icc (bandLo (.inl (false, j))) (bandHi (.inl (false, j))),
      movedCurve σ k l p (.inl (false, j)) t 2 ≤ max (seam j) (chainLo σ (.inl j))) ∧
    ∃ t ∈ Icc (bandLo (.inl (false, j))) (bandHi (.inl (false, j))),
      min (chainHi (.inl j)) (29 / 10) ≤ movedCurve σ k l p (.inl (false, j)) t 2 := by
  have hsq : squareHalf = 1 / 4 := rfl
  have hat : ∀ (t z : ℝ), t ∈ Icc (bandLo (.inl (false, j))) (bandHi (.inl (false, j))) →
      coreZ (arcAt j) t = z → z ∈ Icc (3 / 10 : ℝ) (23 / 10) ∨ j = 3 ∧ z = 11 / 4 →
      ∃ t ∈ Icc (bandLo (.inl (false, j))) (bandHi (.inl (false, j))),
        movedCurve σ k l p (.inl (false, j)) t 2 = z := fun t z ht hz h ↦
    ⟨t, ht, movedCurve_junction ht hz (h.imp id fun h ↦ ⟨rfl, h⟩)⟩
  have hb : bend (1 / 2) = 1 / 2 ∧ bend (2⁻¹) = 1 / 2 := by
    constructor <;> simp [bend]
  constructor
  · by_cases hj : j = 3
    · subst hj
      obtain ⟨t, ht, e⟩ := hat 1 (11 / 4) (by simp [bandLo, bandHi])
        (by simp [coreZ, arcAt, hsq]; norm_num) (.inr ⟨rfl, rfl⟩)
      refine ⟨t, ht, e.trans_le (le_max_of_le_right ?_)⟩
      simp [chainLo, hsq]
      norm_num
    · obtain ⟨t, ht, e⟩ := hat ((![1, 1, 0, 0, 1, 1, 0] : Fin 7 → ℝ) j) (seam j)
        (by obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl := fin_seven j <;>
          simp [bandLo, bandHi] at hj ⊢ <;> norm_num)
        (by obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl := fin_seven j <;>
          simp [coreZ, arcAt, seam, hsq, bend] at hj ⊢ <;> norm_num)
        (.inl (by obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl := fin_seven j <;>
          simp [seam] at hj ⊢ <;> norm_num))
      exact ⟨t, ht, e.trans_le (le_max_left _ _)⟩
  · by_cases hm : ∃ m, j = highBranchlet m
    · obtain ⟨m, rfl⟩ := hm
      obtain ⟨t, ht, h⟩ := exists_high_end (σ := σ) (k := k) (l := l) (p := p) m
      exact ⟨t, ht, (min_le_right _ _).trans h⟩
    · obtain ⟨t, ht, e⟩ := hat ((![0, 0, 1 / 2, 0, 1 / 2, 0, 0] : Fin 7 → ℝ) j)
        (chainHi (.inl j))
        (by obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl := fin_seven j <;>
          simp [bandLo, bandHi] <;> norm_num)
        (by obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl := fin_seven j <;>
          first
            | exact absurd ⟨0, rfl⟩ hm
            | exact absurd ⟨1, rfl⟩ hm
            | exact absurd ⟨2, rfl⟩ hm
            | (simp [coreZ, arcAt, chainHi, hsq, hb] <;> norm_num))
        (.inl (by obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl := fin_seven j <;>
          first
            | exact absurd ⟨0, rfl⟩ hm
            | exact absurd ⟨1, rfl⟩ hm
            | exact absurd ⟨2, rfl⟩ hm
            | (simp [chainHi, hsq] <;> norm_num)))
      exact ⟨t, ht, (min_le_left _ _).trans e.ge⟩

/-- A branchlet of the inner pants runs from a small sphere or its coupon to the coupon, the top
of the arch or the seam. -/
theorem inner_band_ends (j : Fin 7) :
    (∃ t ∈ Icc (bandLo (.inl (true, j))) (bandHi (.inl (true, j))),
      movedCurve σ k l p (.inl (true, j)) t 2 ≤ if j = 3 then 11 / 16 else 7 / 50) ∧
    ∃ t ∈ Icc (bandLo (.inl (true, j))) (bandHi (.inl (true, j))),
      (![3 / 5, 9 / 16, 3 / 8, 1, 3 / 8, 9 / 16, 3 / 5] : Fin 7 → ℝ) j ≤
        movedCurve σ k l p (.inl (true, j)) t 2 := by
  have hsq : squareHalf = 1 / 4 := rfl
  have hat : ∀ (t z : ℝ), t ∈ Icc (bandLo (.inl (true, j))) (bandHi (.inl (true, j))) →
      coreZ (arcAt j) t / 4 = z → z ∈ Icc (3 / 10 : ℝ) (23 / 10) →
      ∃ t ∈ Icc (bandLo (.inl (true, j))) (bandHi (.inl (true, j))),
        movedCurve σ k l p (.inl (true, j)) t 2 = z := fun t z ht hz h ↦
    ⟨t, ht, (movedCurve_junction ht rfl (.inl (by subst hz; exact h))).trans hz⟩
  have hb : bend (1 / 2) = 1 / 2 ∧ bend (2⁻¹) = 1 / 2 := by
    constructor <;> simp [bend]
  constructor
  · by_cases hj : j = 3
    · subst hj
      obtain ⟨t, ht, e⟩ := hat 1 (11 / 16) (by simp [bandLo, bandHi])
        (by simp [coreZ, arcAt, hsq]; norm_num) (by norm_num)
      exact ⟨t, ht, by simp [e]⟩
    · obtain ⟨i, m, e⟩ := exists_endBand_inner (σ := σ) hj
      rw [if_neg hj, ← e]
      exact exists_low_end i m
  · obtain ⟨t, ht, e⟩ := hat ((![0, 0, 1 / 2, 0, 1 / 2, 0, 1] : Fin 7 → ℝ) j)
      ((![3 / 5, 9 / 16, 3 / 8, 1, 3 / 8, 9 / 16, 3 / 5] : Fin 7 → ℝ) j)
      (by obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl := fin_seven j <;>
        simp [bandLo, bandHi] <;> norm_num)
      (by obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl := fin_seven j <;>
        simp [coreZ, arcAt, hsq, hb] <;> norm_num)
      (by obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl := fin_seven j <;> simp <;> norm_num)
    exact ⟨t, ht, e.ge⟩

/-- A radius of the shell runs from its small sphere to the seam. -/
theorem shell_band_ends (m : Fin 3) :
    (∃ t ∈ Icc (bandLo (.inr m)) (bandHi (.inr m)),
      movedCurve σ k l p (.inr m) t 2 ≤ 7 / 50) ∧
    ∃ t ∈ Icc (bandLo (.inr m)) (bandHi (.inr m)),
      ![3 / 5, 1, 3 / 5] m ≤ movedCurve σ k l p (.inr m) t 2 := by
  constructor
  · obtain ⟨i, e⟩ := exists_endBand_shell (σ := σ) m
    rw [← e]
    exact exists_low_end i m
  · have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
    obtain ⟨hm, he⟩ := shellTime_mem (m := m) h1
    have ht : shellTime m 1 ∈ Icc (bandLo (.inr m)) (bandHi (.inr m)) := by
      simpa [bandLo, bandHi] using hm
    have e : bandCurve σ k l p (.inr m) (shellTime m 1) 2 = ![3 / 5, 1, 3 / 5] m := by
      simp [bandCurve, he, shellRadius_ends.2, markDir]
    refine ⟨_, ht, ((movedCurve_two_middle ht (.inl ?_)).trans e).ge⟩
    rw [e]
    obtain rfl | rfl | rfl := fin_three m <;> simp <;> norm_num

/-- Every height of the box that a strand passes is the height of one of its bands. -/
theorem exists_band_param {s : NestStrand} {z : ℝ} (hz : z ∈ Icc (chainLo σ s) (chainHi s))
    (hz' : z ∈ Icc (7 / 50 : ℝ) (29 / 10)) :
    ∃ q, bandStrand σ q = s ∧
      ∃ t ∈ Icc (bandLo q) (bandHi q), movedCurve σ k l p q t 2 = z := by
  have hsq : squareHalf = 1 / 4 := rfl
  obtain ⟨hz0, hz1⟩ := hz
  obtain ⟨hz2, hz3⟩ := hz'
  rcases s with j | q
  · rcases le_or_gt z (seam j) with hle | hlt
    · rcases hu : under σ j with _ | i
      · have hj : j ≠ 3 := fun e ↦ by
          subst e
          simp [seam] at hle
          linarith
        obtain ⟨m, hm, hs⟩ : ∃ m, bandStrand σ (.inr m) = .inl j ∧
            seam j = ![3 / 5, 1, 3 / 5] m := by
          refine ⟨lowMark j, ?_⟩
          obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl := fin_seven j <;> cases σ <;>
            simp [under] at hu hj <;> simp [bandStrand, lowMark, seam]
        obtain ⟨hA, hB⟩ := shell_band_ends (σ := σ) (k := k) (l := l) (p := p) m
        exact ⟨_, hm, exists_height (hA.imp fun t h ↦ ⟨h.1, h.2.trans hz2⟩)
          (hB.imp fun t h ↦ ⟨h.1, (hle.trans hs.le).trans h.2⟩)⟩
      · obtain ⟨hA, hB⟩ := inner_band_ends (σ := σ) (k := k) (l := l) (p := p) i
        have hm : bandStrand σ (.inl (true, i)) = .inl j ∧
            (if i = 3 then (11 / 16 : ℝ) else 7 / 50) ≤ z ∧
            seam j = (![3 / 5, 9 / 16, 3 / 8, 1, 3 / 8, 9 / 16, 3 / 5] : Fin 7 → ℝ) i := by
          obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl := fin_seven j <;> cases σ <;>
            simp [under] at hu <;> subst hu <;>
            simp [chainLo, under, nestBottom, hsq] at hz0 <;>
            simp [bandStrand, seam] <;> linarith
        exact ⟨_, hm.1, exists_height (hA.imp fun t h ↦ ⟨h.1, h.2.trans hm.2.1⟩)
          (hB.imp fun t h ↦ ⟨h.1, (hle.trans hm.2.2.le).trans h.2⟩)⟩
    · obtain ⟨hA, hB⟩ := outer_band_ends (σ := σ) (k := k) (l := l) (p := p) j
      exact ⟨.inl (false, j), rfl,
        exists_height (hA.imp fun t h ↦ ⟨h.1, h.2.trans (max_le hlt.le hz0)⟩)
          (hB.imp fun t h ↦ ⟨h.1, (le_min hz1 hz3).trans h.2⟩)⟩
  · obtain ⟨hA, hB⟩ := inner_band_ends (σ := σ) (k := k) (l := l) (p := p) (innerAt q)
    have hm : bandStrand σ (.inl (true, innerAt q)) = .inr q ∧ innerAt q ≠ 3 ∧
        chainHi (.inr q) =
          (![3 / 5, 9 / 16, 3 / 8, 1, 3 / 8, 9 / 16, 3 / 5] : Fin 7 → ℝ) (innerAt q) := by
      obtain rfl | rfl | rfl | rfl := fin_four q <;> cases σ <;>
        simp [bandStrand, innerAt, chainHi, hsq] <;> norm_num
    refine ⟨_, hm.1, exists_height (hA.imp fun t h ↦ ⟨h.1, h.2.trans ?_⟩)
      (hB.imp fun t h ↦ ⟨h.1, (hz1.trans hm.2.2.le).trans h.2⟩)⟩
    rw [if_neg hm.2.1]
    exact hz2

end Canon.RoundPants
