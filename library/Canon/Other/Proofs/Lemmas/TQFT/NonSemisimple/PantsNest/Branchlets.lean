import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.PantsGraph
import Canon.Other.Proofs.Lemmas.Topology.InverseOn

/-!
# The arcs of the round pants as functions of the height

Cut at the top of the middle arc and prolonged straight beyond their ends, the arcs of the round
pants are seven monotone branchlets, numbered from left to right: over any height they are passed
in this order.

## Main definitions

* `Canon.RoundPants.arcAt`, `Canon.RoundPants.span`: the arc and the parameters of a branchlet.
* `Canon.RoundPants.abscissaAt`: the abscissa of a branchlet over a height.

## Main results

* `Canon.RoundPants.branchlet_lt`: the order of the branchlets.
-/

noncomputable section

open Set Function

namespace Canon.RoundPants

/-- The arc of a branchlet: side, leg, half arch, stem, half arch, leg, side. -/
def arcAt : Fin 7 → Fin 6 := ![0, 4, 1, 3, 1, 5, 2]

/-- The parameters of a branchlet, beyond `[0, 1]` where it is prolonged straight. -/
def span : Fin 7 → Set ℝ :=
  ![Icc (-2) (13 / 5), Icc 0 (17 / 10), Icc (-13 / 50) (1 / 2), Icc 0 1, Icc (1 / 2) (63 / 50),
    Icc 0 (17 / 10), Icc (-8 / 5) 3]

/-- Whether the height rises along a branchlet. -/
def rises : Fin 7 → Bool := ![false, false, true, false, false, false, true]

theorem isCompact_span (j : Fin 7) : IsCompact (span j) := by
  fin_cases j <;> exact isCompact_Icc

theorem fin_seven (j : Fin 7) : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 := by
  revert j; decide

theorem step_lt_half {t : ℝ} (h : t < 1 / 2) : step t < 1 / 2 := by
  unfold step
  set u := 5 / 2 * (t - 3 / 10) with hu
  rcases le_or_gt u 0 with h' | h'
  · rw [Real.smoothTransition.zero_of_nonpos h']; norm_num
  · rw [Real.smoothTransition, div_lt_iff₀ (Real.smoothTransition.pos_denom u)]
    have hlt : expNegInvGlue u < expNegInvGlue (1 - u) := by
      rw [expNegInvGlue, expNegInvGlue, if_neg h'.not_ge, if_neg (by linarith), Real.exp_lt_exp,
        neg_lt_neg_iff]
      exact (inv_lt_inv₀ (by linarith) h').2 (by linarith)
    linarith

theorem deriv_step_nonneg (t : ℝ) : 0 ≤ deriv step t := monotone_step.deriv_nonneg

/-- Inside its parameters the height of a branchlet has the derivative of its sign. -/
theorem speedZ_sign (j : Fin 7) {t : ℝ} (ht : t ∈ span j) (hapex : arcAt j = 1 → t ≠ 1 / 2) :
    bif rises j then 0 < speedZ (arcAt j) t else speedZ (arcAt j) t < 0 := by
  have hd := deriv_step_nonneg t
  have := squareHalf_le
  obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl := fin_seven j <;>
    simp [arcAt, rises, span, speedZ] at ht hapex ⊢ <;> try linarith
  · have h : t < 1 / 2 := lt_of_le_of_ne (by linarith [ht.2]) fun e ↦ hapex (by norm_num [e])
    nlinarith [step_lt_half h]
  · have h : 1 / 2 < t := lt_of_le_of_ne (by linarith [ht.1]) fun e ↦ hapex (by norm_num [← e])
    have := step_lt_half (show 1 - t < 1 / 2 by linarith)
    rw [step_one_sub] at this
    nlinarith

theorem injOn_coreZ (j : Fin 7) : InjOn (coreZ (arcAt j)) (span j) := by
  have hc : ∀ i, Continuous (coreZ i) := fun i ↦ by
    have := contDiff_step.continuous
    have := contDiff_bend.continuous
    obtain rfl | rfl | rfl | rfl | rfl | rfl := fin_six i <;> simp [coreZ] <;> fun_prop
  have hd : ∀ i t, deriv (coreZ i) t = speedZ i t := fun i t ↦ by
    have h := ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt.comp_hasDerivAt t
      (hasDerivAt_core 0 i t))
    exact h.deriv
  have hconv : Convex ℝ (span j) := by fin_cases j <;> exact convex_Icc _ _
  have hint : ∀ t ∈ interior (span j), t ∈ span j ∧ (arcAt j = 1 → t ≠ 1 / 2) := fun t ht ↦ by
    refine ⟨interior_subset ht, ?_⟩
    obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl := fin_seven j <;>
      simp [arcAt, span] at ht ⊢ <;> intro e <;> linarith
  cases h : rises j
  · refine (strictAntiOn_of_deriv_neg hconv (hc _).continuousOn fun t ht ↦ ?_).injOn
    rw [hd]
    simpa [h] using speedZ_sign j (hint t ht).1 (hint t ht).2
  · refine (strictMonoOn_of_deriv_pos hconv (hc _).continuousOn fun t ht ↦ ?_).injOn
    rw [hd]
    simpa [h] using speedZ_sign j (hint t ht).1 (hint t ht).2

/-- The abscissa of a branchlet over a height. -/
def abscissaAt (δ : ℝ) (j : Fin 7) (z : ℝ) : ℝ :=
  coreX δ (arcAt j) (invFunOn (coreZ (arcAt j)) (span j) z)

theorem abscissaAt_coreZ (δ : ℝ) (j : Fin 7) {t : ℝ} (ht : t ∈ span j) :
    abscissaAt δ j (coreZ (arcAt j) t) = coreX δ (arcAt j) t := by
  rw [abscissaAt, (injOn_coreZ j).leftInvOn_invFunOn ht]

theorem continuousOn_abscissaAt (δ : ℝ) (j : Fin 7) :
    ContinuousOn (abscissaAt δ j) (coreZ (arcAt j) '' span j) := by
  have hx : Continuous (coreX δ (arcAt j)) := by
    have := contDiff_step.continuous
    rcases fin_six (arcAt j) with h | h | h | h | h | h <;> rw [h] <;> simp [coreX] <;> fun_prop
  have hz : Continuous (coreZ (arcAt j)) := by
    have := contDiff_step.continuous
    have := contDiff_bend.continuous
    rcases fin_six (arcAt j) with h | h | h | h | h | h <;> rw [h] <;> simp [coreZ] <;> fun_prop
  exact hx.comp_continuousOn
    (continuousOn_invFunOn (isCompact_span j) hz.continuousOn (injOn_coreZ j))

variable {δ t : ℝ}

/-- The left side: straight below `3/5` and above `12/5`. -/
theorem side_bounds (ht : t ∈ span 0) :
    coreX δ 0 t ∈ Icc (-4 : ℝ) (-54 / 25) ∧ coreZ 0 t ∈ Icc (3 / 25 : ℝ) 3 ∧
      (3 / 5 ≤ coreZ 0 t → coreX δ 0 t ≤ -14 / 5) ∧
      (coreZ 0 t ≤ 12 / 5 → -16 / 5 ≤ coreX δ 0 t) ∧
      (coreZ 0 t ≤ 3 / 5 → coreX δ 0 t = -2 - 4 / 3 * coreZ 0 t) ∧
      (12 / 5 ≤ coreZ 0 t → coreX δ 0 t = -(4 / 3) * coreZ 0 t) := by
  obtain ⟨hs0, hs1⟩ := step_mem t
  simp [span] at ht
  obtain ⟨h0, h1⟩ := ht
  simp [coreX, coreZ]
  refine ⟨⟨by linarith, by linarith⟩, ⟨?_, ?_⟩, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
  · rcases le_or_gt t 1 with h | h
    · linarith
    · rw [step_of_ge (by linarith)]; linarith
  · rcases le_or_gt t 0 with h | h
    · rw [step_of_le (by linarith)]; linarith
    · linarith
  · by_contra hc
    rw [step_of_ge (t := t) (by linarith)] at h
    linarith
  · by_contra hc
    rw [step_of_le (t := t) (by linarith)] at h
    linarith
  · have : 1 ≤ t := by
      by_contra hc
      linarith
    rw [step_of_ge (t := t) (by linarith)] at h ⊢
    linarith
  · have : t ≤ 0 := by
      by_contra hc
      linarith
    rw [step_of_le (t := t) (by linarith)] at h ⊢
    linarith

/-- The right side is the mirror image of the left one. -/
theorem side_mirror (δ t : ℝ) :
    coreX δ 2 t = -coreX δ 0 (1 - t) ∧ coreZ 2 t = coreZ 0 (1 - t) ∧
      (t ∈ span 6 → 1 - t ∈ span 0) := by
  simp [coreX, coreZ, span, step_one_sub]
  refine ⟨by ring, by ring, fun h h' ↦ ⟨by linarith, by linarith⟩⟩

/-- The left half of the arch: straight below `3/5`. -/
theorem arch_bounds (ht : t ∈ span 2) :
    coreX δ 1 t ∈ Icc (-228 / 125 : ℝ) 0 ∧ coreZ 1 t ∈ Icc (33 / 250 : ℝ) (3 / 2) ∧
      (3 / 5 ≤ coreZ 1 t → -6 / 5 ≤ coreX δ 1 t) ∧
      (coreZ 1 t ≤ 3 / 5 → coreX δ 1 t = -2 + 4 / 3 * coreZ 1 t) ∧
      (coreX δ 1 t = 0 → coreZ 1 t = 3 / 2) := by
  simp [span] at ht
  obtain ⟨h0, h1⟩ := ht
  simp [coreX, coreZ]
  have hb : bend t ≤ 1 / 2 ∧ (t ≤ 0 → bend t = t) ∧ (0 ≤ t → 0 ≤ bend t) ∧
      (0 < t → 0 < bend t) := by
    refine ⟨?_, fun h ↦ bend_of_le (by linarith), fun h ↦ (bend_mem ⟨h, by linarith⟩).1,
      fun h ↦ bend_pos h (by linarith)⟩
    rcases le_or_gt t 0 with h | h
    · rw [bend_of_le (by linarith)]; linarith
    · exact (bend_mem ⟨h.le, by linarith⟩).2
  obtain ⟨hb1, hb2, hb3, hb4⟩ := hb
  refine ⟨⟨by linarith, by linarith⟩, ⟨?_, by linarith⟩, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
  · rcases le_total t 0 with h | h
    · rw [hb2 h]; linarith
    · linarith [hb3 h]
  · by_contra hc
    rw [hb2 (by linarith)] at h
    linarith
  · have : t ≤ 0 := by
      by_contra hc
      linarith [hb4 (by linarith)]
    rw [hb2 this]
    linarith
  · obtain rfl : t = 1 / 2 := by linarith
    simp [bend]
    norm_num

/-- The right half of the arch is the mirror image of the left one. -/
theorem arch_mirror (δ t : ℝ) :
    coreX δ 1 t = -coreX δ 1 (1 - t) ∧ coreZ 1 t = coreZ 1 (1 - t) ∧
      (t ∈ span 4 → 1 - t ∈ span 2) := by
  simp [coreX, coreZ, span, bend_one_sub]
  refine ⟨by ring, fun h h' ↦ ⟨by linarith, by linarith⟩⟩

/-- The left leg: straight below the height one. -/
theorem branchlet_leg_bounds (hδ : δ ∈ Icc 0 portOffset) (ht : t ∈ span 1) :
    coreX δ 4 t ∈ Icc (-2 : ℝ) (-δ) ∧ coreZ 4 t ≤ 5 / 2 - squareHalf ∧
      (coreX δ 4 t < -6 / 5 ∨ 3 / 2 < coreZ 4 t) ∧ (coreZ 4 t ≤ 1 → coreX δ 4 t = -2) ∧
      coreX δ 5 t = -coreX δ 4 t ∧ coreZ 5 t = coreZ 4 t := by
  simp [span] at ht
  obtain ⟨h0, h1⟩ := ht
  have := squareHalf_le
  have := squareHalf_pos
  have hz : coreZ 4 t ≤ 5 / 2 - squareHalf := by simp [coreZ]; nlinarith
  have hm : coreX δ 5 t = -coreX δ 4 t ∧ coreZ 5 t = coreZ 4 t := by
    simp [coreX, coreZ]; ring
  have hbot : coreZ 4 t ≤ 1 → coreX δ 4 t = -2 := fun h ↦ by
    have : 1 ≤ t := by
      by_contra hc
      simp [coreZ] at h
      nlinarith
    simp [coreX, step_of_ge (t := t) (by linarith)]
    ring
  rcases le_or_gt t 1 with h | h
  · obtain ⟨hx, -, -, -, hd⟩ := leg_bounds hδ (t := t) ⟨h0, h⟩
    exact ⟨hx, hz, hd, hbot, hm⟩
  · have hx : coreX δ 4 t = -2 := hbot (by simp [coreZ]; nlinarith)
    obtain ⟨hd0, hd1⟩ := hδ
    have := portOffset_le
    exact ⟨by rw [hx]; constructor <;> linarith, hz, .inl (by rw [hx]; norm_num), fun _ ↦ hx, hm⟩

/-- The stem is on the axis, above the square. -/
theorem stem_bounds (ht : t ∈ span 3) :
    coreX δ 3 t = 0 ∧ coreZ 3 t ∈ Icc (5 / 2 + squareHalf) 4 := by
  simp [span] at ht
  exact (core_bounds δ ht).2.2.2

/-- Over a height the branchlets are passed from left to right, the halves of the arch meeting at
its top only. -/
theorem branchlet_lt (hδ : δ ∈ Icc 0 portOffset) {i j : Fin 7} (hij : i < j)
    (h15 : i = 1 → j = 5 → 0 < δ) {s t : ℝ} (hs : s ∈ span i) (ht : t ∈ span j)
    (he : coreZ (arcAt i) s = coreZ (arcAt j) t)
    (htop : i = 2 → j = 4 → coreZ 1 s ≠ 3 / 2) :
    coreX δ (arcAt i) s < coreX δ (arcAt j) t := by
  have hsq := squareHalf_pos
  have hd := hδ.1
  obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl := fin_seven i <;>
    obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl := fin_seven j <;>
      first
      | exact absurd hij (by decide)
      | skip
  all_goals simp only [show arcAt 0 = 0 from rfl, show arcAt 1 = 4 from rfl,
    show arcAt 2 = 1 from rfl, show arcAt 3 = 3 from rfl, show arcAt 4 = 1 from rfl,
    show arcAt 5 = 5 from rfl, show arcAt 6 = 2 from rfl] at he ⊢
  · linarith [(side_bounds (δ := δ) hs).1.2, (branchlet_leg_bounds hδ ht).1.1]
  · linarith [(side_bounds (δ := δ) hs).1.2, (arch_bounds (δ := δ) ht).1.1]
  · linarith [(side_bounds (δ := δ) hs).1.2, (stem_bounds (δ := δ) ht).1]
  · obtain ⟨e, -, m⟩ := arch_mirror δ t
    linarith [(side_bounds (δ := δ) hs).1.2, (arch_bounds (δ := δ) (m ht)).1.2]
  · obtain ⟨⟨-, h⟩, -, -, -, e, -⟩ := branchlet_leg_bounds (t := t) hδ ht
    linarith [(side_bounds (δ := δ) hs).1.2]
  · obtain ⟨e, -, m⟩ := side_mirror δ t
    linarith [(side_bounds (δ := δ) hs).1.2, (side_bounds (δ := δ) (m ht)).1.2]
  · obtain ⟨-, -, h, h', -, -⟩ := branchlet_leg_bounds hδ hs
    obtain ⟨⟨g, -⟩, ⟨-, g1⟩, g2, -, -⟩ := arch_bounds (δ := δ) ht
    rcases le_or_gt (3 / 5) (coreZ 1 t) with c | c
    · rcases h with h | h <;> [linarith [g2 c]; linarith]
    · linarith [h' (by linarith)]
  · linarith [(branchlet_leg_bounds hδ hs).2.1, (stem_bounds (δ := δ) ht).2.1]
  · obtain ⟨e, f, m⟩ := arch_mirror δ t
    obtain ⟨⟨-, g⟩, ⟨-, g1⟩, -, -, -⟩ := arch_bounds (δ := δ) (m ht)
    obtain ⟨-, -, h, -, -, -⟩ := branchlet_leg_bounds hδ hs
    rcases h with h | h <;> linarith
  · obtain ⟨⟨-, h⟩, -, -, -, e, -⟩ := branchlet_leg_bounds (t := t) hδ ht
    linarith [(branchlet_leg_bounds hδ hs).1.2, h15 rfl rfl]
  · obtain ⟨e, -, m⟩ := side_mirror δ t
    linarith [(branchlet_leg_bounds hδ hs).1.2, (side_bounds (δ := δ) (m ht)).1.2]
  · linarith [(arch_bounds (δ := δ) hs).2.1.2, (stem_bounds (δ := δ) ht).2.1]
  · obtain ⟨e, -, m⟩ := arch_mirror δ t
    obtain ⟨⟨-, g⟩, -, -, -, g0⟩ := arch_bounds (δ := δ) hs
    obtain ⟨⟨-, g'⟩, -, -, -, -⟩ := arch_bounds (δ := δ) (m ht)
    rcases g.lt_or_eq with h | h
    · linarith
    · exact absurd (g0 h) (htop rfl rfl)
  · obtain ⟨⟨-, g⟩, ⟨-, g1⟩, -, -, -⟩ := arch_bounds (δ := δ) hs
    obtain ⟨⟨-, h⟩, -, h', -, e, f⟩ := branchlet_leg_bounds (t := t) hδ ht
    rcases h' with h' | h' <;> linarith
  · obtain ⟨e, -, m⟩ := side_mirror δ t
    linarith [(arch_bounds (δ := δ) hs).1.2, (side_bounds (δ := δ) (m ht)).1.2]
  · obtain ⟨-, f, m⟩ := arch_mirror δ t
    linarith [(arch_bounds (δ := δ) (m ht)).2.1.2, (stem_bounds (δ := δ) hs).2.1]
  · obtain ⟨-, h, -, -, -, f⟩ := branchlet_leg_bounds (t := t) hδ ht
    linarith [(stem_bounds (δ := δ) hs).2.1]
  · obtain ⟨e, -, m⟩ := side_mirror δ t
    linarith [(stem_bounds (δ := δ) hs).1, (side_bounds (δ := δ) (m ht)).1.2]
  · obtain ⟨e, f, m⟩ := arch_mirror δ s
    obtain ⟨⟨g, -⟩, ⟨-, g1⟩, g2, -, -⟩ := arch_bounds (δ := δ) (m hs)
    obtain ⟨-, -, h, h', e', f'⟩ := branchlet_leg_bounds (t := t) hδ ht
    rcases le_or_gt (3 / 5) (coreZ 1 (1 - s)) with c | c
    · rcases h with h | h <;> [linarith [g2 c]; linarith]
    · linarith [h' (by linarith)]
  · obtain ⟨e, -, m⟩ := arch_mirror δ s
    obtain ⟨e', -, m'⟩ := side_mirror δ t
    linarith [(side_bounds (δ := δ) (m' ht)).1.2, (arch_bounds (δ := δ) (m hs)).1.1]
  · obtain ⟨⟨h, -⟩, -, -, -, e, -⟩ := branchlet_leg_bounds (t := s) hδ hs
    obtain ⟨e', -, m'⟩ := side_mirror δ t
    linarith [(side_bounds (δ := δ) (m' ht)).1.2]

end Canon.RoundPants
