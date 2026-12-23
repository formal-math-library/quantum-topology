import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.PantsNest.Bands

/-!
# The ends of the bands of a nesting

Every band of a nesting that comes close to one of the three small spheres or to the large one
does so at a straight end, along the radius of a marked point, and each marked point has one band.

## Main definitions

* `Canon.RoundPants.IsSpokeAt`, `Canon.RoundPants.endBand`, `Canon.RoundPants.outerEndBand`.

## Main results

* `Canon.RoundPants.band_near`, `Canon.RoundPants.band_far`;
* `Canon.RoundPants.exists_endBand_spoke`, `Canon.RoundPants.exists_outerEndBand_spoke`.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff Topology

namespace Canon.RoundPants

open DecoratedSurface (gradingColour)

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable (σ : Bool) (k l p : ℤ)

/-- The degrees of the three holes from left to right. -/
def holeDegrees : Fin 3 → ℤ := ![k, l, p]

/-- A band runs at this parameter along the radius of a marked point about `c`, at the distance
`ρ` and with the distance times the vector as its field. -/
structure IsSpokeAt (q : NestBand) (t : ℝ) (c : EuclideanSpace ℝ (Fin 3)) (m : Fin 3) (ρ : ℝ) :
    Prop where
  curve_eq : bandCurve σ k l p q t = c + ρ • markDir m
  field_eq : bandField σ k l p q t = ρ • markVector m
  speed_eq : ∃ a, 0 < a ∧ bandSpeed σ k l p q t = (a * markSign m) • markDir m

/-- The branchlet at a marked point of the left and of the right hole of a pants. -/
def lowBranchlet : Fin 2 → Fin 3 → Fin 7 := ![![0, 1, 2], ![4, 5, 6]]

/-- The branchlet at a marked point of the large sphere of a pants. -/
def highBranchlet : Fin 3 → Fin 7 := ![0, 3, 6]

/-- The hole of the inner pants at a hole of a nesting, none at that of the shell. -/
def holeSite : Fin 3 → Option (Fin 2) :=
  bif σ then ![some 0, some 1, none] else ![none, some 0, some 1]

/-- The band at a marked point of a small sphere of a nesting. -/
def endBand (i m : Fin 3) : NestBand :=
  (holeSite σ i).elim (.inr m) fun s ↦ .inl (true, lowBranchlet s m)

/-- The band at a marked point of the large sphere of a nesting. -/
def outerEndBand (m : Fin 3) : NestBand := .inl (false, highBranchlet m)

theorem arcAt_lowBranchlet (s : Fin 2) (m : Fin 3) :
    arcAt (lowBranchlet s m) = (sphereEnd (s.castSucc, m)).1 := by
  revert s m; decide

theorem arcAt_highBranchlet (m : Fin 3) : arcAt (highBranchlet m) = (sphereEnd (2, m)).1 := by
  revert m; decide

variable (r : ℕ) [r.AtLeastTwo]

/-- The band at a marked point carries the colour of that point and is present with it. -/
theorem endBand_degree_colour (i m : Fin 3) :
    (bandDegree σ k l p (endBand σ i m) ≠ 0 ↔ (m = 1 → holeDegrees k l p i ≠ 0)) ∧
      bandColour σ k l p r (endBand σ i m) = gradingColour r (holeDegrees k l p i) m := by
  obtain rfl | rfl | rfl := fin_three i <;> obtain rfl | rfl | rfl := fin_three m <;> cases σ <;>
    simp [endBand, holeSite, bandDegree, bandColour, branchletDegree, branchletColour,
      innerDegrees, shellDegree, holeDegrees, lowBranchlet, arcAt, legDegree, colour,
      gradingColour]

/-- The band at a marked point of the large sphere carries the colour of that point and is present
with it. -/
theorem outerEndBand_degree_colour (m : Fin 3) :
    (bandDegree σ k l p (outerEndBand m) ≠ 0 ↔ (m = 1 → k + l + p ≠ 0)) ∧
      bandColour σ k l p r (outerEndBand m) = gradingColour r (k + l + p) m := by
  obtain rfl | rfl | rfl := fin_three m <;> cases σ <;>
    simp [outerEndBand, bandDegree, bandColour, branchletDegree, branchletColour, outerDegrees,
      highBranchlet, arcAt, legDegree, colour, gradingColour, add_assoc]

variable {σ k l p}

theorem holeAbscissa_eq_site {i : Fin 3} :
    (∀ s, holeSite σ i = some s →
      holeAbscissas σ i = holeCentre σ + sphereAbscissa s.castSucc / 4) ∧
      (holeSite σ i = none → holeAbscissas σ i = -holeCentre σ) := by
  obtain rfl | rfl | rfl := fin_three i <;> cases σ <;>
    simp [holeSite, holeAbscissas, leftCentres, rightCentres, holeCentre, sphereAbscissa] <;>
    norm_num

theorem endParam_mem_cut {s : Fin 2} {m : Fin 3} {ρ : ℝ} (h : ρ ∈ endRange s.castSucc m) :
    endParam s.castSucc m ρ ∈ Icc (bandLo (.inl (true, lowBranchlet s m)))
      (bandHi (.inl (true, lowBranchlet s m))) := by
  have hp := endParam_mem h
  fin_cases s <;> fin_cases m <;>
    simp [lowBranchlet, bandLo, bandHi, endParam, endRange] at h hp ⊢ <;>
    constructor <;> linarith [h.1, h.2, hp.1, hp.2]

theorem isSpokeAt_inner {s : Fin 2} {m : Fin 3} {ρ : ℝ} (h : ρ ∈ endRange s.castSucc m) :
    IsSpokeAt σ k l p (.inl (true, lowBranchlet s m)) (endParam s.castSucc m ρ)
      (planePoint (holeCentre σ + sphereAbscissa s.castSucc / 4) 0) m (ρ / 4) := by
  obtain ⟨hc, ⟨a, ha, hv⟩, hf⟩ := core_end (innerOffset σ k l p) h
  rw [← arcAt_lowBranchlet] at hc hv hf
  refine ⟨?_, ?_, a / 4, by positivity, ?_⟩
  · simp only [bandCurve, hc, shrink, centre_add_markDir, smul_planePoint, planePoint_add,
      planePoint_inj]
    constructor <;> ring
  · simp only [bandField, hf, smul_smul]
    ring_nf
  · rw [(bandSpeed_pants σ k l p _ _).2, hv, smul_smul]
    ring_nf

theorem isSpokeAt_outer {m : Fin 3} {ρ : ℝ} (h : ρ ∈ endRange 2 m) :
    IsSpokeAt σ k l p (outerEndBand m) (endParam 2 m ρ) 0 m ρ ∧
      endParam 2 m ρ ∈ Icc (bandLo (outerEndBand m)) (bandHi (outerEndBand m)) := by
  obtain ⟨hc, ⟨a, ha, hv⟩, hf⟩ := core_end (outerOffset σ k l p) h
  rw [← arcAt_highBranchlet] at hc hv hf
  refine ⟨⟨?_, hf, a, ha, ?_⟩, ?_⟩
  · simp only [outerEndBand, bandCurve, hc, zero_add]
    rw [add_eq_right]
    ext j
    fin_cases j <;> simp [planePoint, sphereAbscissa]
  · rw [outerEndBand, (bandSpeed_pants σ k l p _ _).1, hv]
  · have hp := endParam_mem h
    fin_cases m <;> simpa [outerEndBand, highBranchlet, bandLo, bandHi] using hp

theorem isSpokeAt_shell (m : Fin 3) (t : ℝ) :
    IsSpokeAt σ k l p (.inr m) t (planePoint (-holeCentre σ) 0) m
      (shellRadius (shellTime m t)) :=
  ⟨rfl, rfl, exists_bandSpeed_shell σ k l p m t⟩

theorem shellTime_mem {m : Fin 3} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    shellTime m t ∈ Icc (0 : ℝ) 1 ∧ shellTime m (shellTime m t) = t := by
  obtain ⟨h0, h1⟩ := ht
  unfold shellTime
  split_ifs
  · exact ⟨⟨by linarith, by linarith⟩, sub_sub_cancel 1 t⟩
  · exact ⟨⟨h0, h1⟩, rfl⟩

/-- Each marked point of a small sphere has its band along the radius up to the distance
`57/200`. -/
theorem exists_endBand_spoke (i m : Fin 3) {ρ : ℝ} (hρ : ρ ∈ Icc (1 / 4 : ℝ) (57 / 200)) :
    ∃ t ∈ Icc (bandLo (endBand σ i m)) (bandHi (endBand σ i m)),
      IsSpokeAt σ k l p (endBand σ i m) t (planePoint (holeAbscissas σ i) 0) m ρ := by
  obtain ⟨h1, h2⟩ := hρ
  rcases hs : holeSite σ i with _ | s
  · simp only [endBand, hs, Option.elim_none, holeAbscissa_eq_site.2 hs]
    obtain ⟨u, hu, rfl⟩ : ∃ u ∈ Icc (0 : ℝ) 1, shellRadius u = ρ :=
      intermediate_value_Icc zero_le_one contDiff_shellRadius.continuous.continuousOn
        ⟨by rw [shellRadius_ends.1]; exact h1, by rw [shellRadius_ends.2]; linarith⟩
    obtain ⟨hm, he⟩ := shellTime_mem (m := m) hu
    refine ⟨shellTime m u, by simpa [bandLo, bandHi] using hm, ?_⟩
    simpa [he] using isSpokeAt_shell (σ := σ) (k := k) (l := l) (p := p) m (shellTime m u)
  · simp only [endBand, hs, Option.elim_some, holeAbscissa_eq_site.1 s hs]
    have hr : 4 * ρ ∈ endRange s.castSucc m := by
      fin_cases s <;> fin_cases m <;> simp [endRange] <;> constructor <;> linarith
    refine ⟨_, endParam_mem_cut hr, ?_⟩
    simpa using isSpokeAt_inner (σ := σ) (k := k) (l := l) (p := p) hr

/-- Each marked point of the large sphere has its band along the radius. -/
theorem exists_outerEndBand_spoke (m : Fin 3) {ρ : ℝ} (hρ : ρ ∈ endRange 2 m) :
    ∃ t ∈ Icc (bandLo (outerEndBand m)) (bandHi (outerEndBand m)),
      IsSpokeAt σ k l p (outerEndBand m) t 0 m ρ :=
  ⟨_, (isSpokeAt_outer (σ := σ) (k := k) (l := l) (p := p) hρ).2, (isSpokeAt_outer hρ).1⟩

theorem norm_planePoint_le {x z c : ℝ} (hc : 0 ≤ c) (h : x ^ 2 + z ^ 2 ≤ c ^ 2) :
    ‖planePoint x z‖ ≤ c :=
  (sq_le_sq₀ (norm_nonneg _) hc).1 ((norm_sq_planePoint x z).trans_le h)

theorem planePoint_sub (x z x' z' : ℝ) :
    planePoint x z - planePoint x' z' = planePoint (x - x') (z - z') := by
  rw [sub_eq_add_neg, neg_planePoint, planePoint_add]
  rfl

/-- The bands of the outer pants keep away from the three small spheres of a nesting. -/
theorem le_norm_outer_sub {δ : ℝ} (hδ : δ ∈ Icc 0 portOffset) (i : Fin 3) (j : Fin 6) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    1 / 2 ≤ ‖core δ j t - planePoint (holeAbscissas σ i) 0‖ := by
  obtain ⟨-, hl, hr⟩ := mem_region.1 (core_mem_region hδ j ht)
  have hc : ‖planePoint (holeAbscissas σ i) 0 - leftCentre‖ ≤ 1 / 2 ∨
      ‖planePoint (holeAbscissas σ i) 0 - rightCentre‖ ≤ 1 / 2 := by
    have el : leftCentre = planePoint (-2) 0 := by
      ext n; fin_cases n <;> simp [planePoint]
    have er : rightCentre = planePoint 2 0 := by
      ext n; fin_cases n <;> simp [planePoint]
    rw [el, er, planePoint_sub, planePoint_sub, sub_zero, norm_planePoint_zero,
      norm_planePoint_zero]
    obtain rfl | rfl | rfl := fin_three i <;> cases σ <;>
      simp [holeAbscissas, leftCentres, rightCentres] <;> norm_num [abs_le]
  rcases hc with h | h
  · linarith [norm_sub_le_norm_sub_add_norm_sub (core δ j t)
      (planePoint (holeAbscissas σ i) 0) leftCentre]
  · linarith [norm_sub_le_norm_sub_add_norm_sub (core δ j t)
      (planePoint (holeAbscissas σ i) 0) rightCentre]

theorem inner_shrink_eq (c x z : ℝ) :
    shrink c (planePoint x z) = planePoint (c + x / 4) (z / 4) := by
  simp only [shrink, smul_planePoint, planePoint_add, planePoint_inj]
  constructor <;> ring

/-- A band of the inner pants or the shell stays within distance one of the centre of its hole. -/
theorem inner_band_norm {q : NestBand} {t : ℝ} (ht : t ∈ Icc (bandLo q) (bandHi q))
    (hq : ∀ j, q ≠ .inl (false, j)) :
    ∃ c, (c = 2 ∨ c = -2) ∧ ‖bandCurve σ k l p q t - planePoint c 0‖ ≤ 1 := by
  have ht' := Icc_band_subset q ht
  rcases q with ⟨b | b, j⟩ | m
  · exact absurd rfl (hq j)
  · refine ⟨holeCentre σ, by cases σ <;> simp [holeCentre], ?_⟩
    simp only [bandCurve, shrink, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
    have h := (mem_region.1 (core_mem_region (offsets_mem σ k l p).2 (arcAt j) ht')).1
    norm_num
    linarith
  · refine ⟨-holeCentre σ, by cases σ <;> simp [holeCentre], ?_⟩
    simp only [bandCurve, add_sub_cancel_left, norm_smul, norm_markDir, Real.norm_eq_abs, mul_one]
    obtain ⟨h1, h2⟩ := shellRadius_mem (shellTime_mem (m := m) ht').1
    rw [abs_of_nonneg (by linarith)]
    exact h2

theorem lowBranchlet_of_arc {s : Fin 2} {m : Fin 3} {j : Fin 7} {t ρ : ℝ}
    (hj : arcAt j = (sphereEnd (s.castSucc, m)).1)
    (ht : t ∈ Icc (bandLo (.inl (true, j))) (bandHi (.inl (true, j))))
    (hr : ρ ∈ endRange s.castSucc m) (e : t = endParam s.castSucc m ρ) :
    j = lowBranchlet s m := by
  subst e
  obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl := fin_seven j <;> fin_cases s <;>
    fin_cases m <;> simp [arcAt, sphereEnd] at hj <;> simp [lowBranchlet] <;>
    simp [bandLo, bandHi, endParam, endRange] at ht hr <;> linarith [hr.1, hr.2]

/-- A band next to a small sphere of a nesting is at the end at one of its marked points. -/
theorem band_near {q : NestBand} {t : ℝ} (ht : t ∈ Icc (bandLo q) (bandHi q)) {i : Fin 3}
    (h : ‖bandCurve σ k l p q t - planePoint (holeAbscissas σ i) 0‖ < 57 / 200) :
    ∃ m, q = endBand σ i m ∧ ∃ ρ ∈ Ico (1 / 4 : ℝ) (57 / 200),
      IsSpokeAt σ k l p q t (planePoint (holeAbscissas σ i) 0) m ρ := by
  have ht' := Icc_band_subset q ht
  rcases q with ⟨b | b, j⟩ | m
  · simp only [bandCurve] at h
    linarith [le_norm_outer_sub (σ := σ) (offsets_mem σ k l p).1 i (arcAt j) ht']
  · rcases hs : holeSite σ i with _ | s
    · exfalso
      obtain ⟨e, h1⟩ : planePoint (holeAbscissas σ i) 0 = planePoint (-holeCentre σ) 0 ∧
          ‖core (innerOffset σ k l p) (arcAt j) t‖ ≤ 4 :=
        ⟨by rw [holeAbscissa_eq_site.2 hs],
          (mem_region.1 (core_mem_region (offsets_mem σ k l p).2 (arcAt j) ht')).1⟩
      rw [e] at h
      have h3 := norm_sub_le_norm_sub_add_norm_sub (planePoint (holeCentre σ) 0)
        (bandCurve σ k l p (.inl (true, j)) t) (planePoint (-holeCentre σ) 0)
      rw [planePoint_sub, sub_zero, norm_planePoint_zero] at h3
      simp only [bandCurve, shrink, sub_add_cancel_left, norm_neg, norm_smul,
        Real.norm_eq_abs] at h h3
      norm_num at h3
      cases σ <;> norm_num [holeCentre] at h h3 <;> linarith
    · have hsq : (coreX (innerOffset σ k l p) (arcAt j) t - sphereAbscissa s.castSucc) ^ 2 +
          coreZ (arcAt j) t ^ 2 < (57 / 50) ^ 2 := by
        have h2 := pow_lt_pow_left₀ h (norm_nonneg _) two_ne_zero
        simp only [bandCurve, core, inner_shrink_eq, holeAbscissa_eq_site.1 s hs, planePoint_sub,
          norm_sq_planePoint] at h2
        linarith
      obtain ⟨m, hm, ρ, hr, rfl, hlt⟩ := exists_end_of_near (offsets_mem σ k l p).2 ht'
        (show s.castSucc ≠ 2 by fin_cases s <;> decide) hsq
      obtain rfl := lowBranchlet_of_arc hm ht hr rfl
      refine ⟨m, by simp [endBand, hs], ρ / 4, ⟨?_, by linarith⟩, ?_⟩
      · fin_cases s <;> fin_cases m <;> simp [endRange] at hr <;> linarith [hr.1]
      · rw [holeAbscissa_eq_site.1 s hs]
        exact isSpokeAt_inner hr
  · obtain ⟨h1, h2⟩ := shellRadius_mem (shellTime_mem (m := m) ht').1
    rcases hs : holeSite σ i with _ | s
    · rw [holeAbscissa_eq_site.2 hs] at h ⊢
      refine ⟨m, by simp [endBand, hs], shellRadius (shellTime m t), ⟨h1, ?_⟩,
        isSpokeAt_shell m t⟩
      simp only [bandCurve, add_sub_cancel_left, norm_smul, norm_markDir, Real.norm_eq_abs,
        mul_one] at h
      rwa [abs_of_nonneg (by linarith)] at h
    · exfalso
      rw [holeAbscissa_eq_site.1 s hs] at h
      have h3 := norm_sub_le_norm_sub_add_norm_sub (planePoint (-holeCentre σ) 0)
        (bandCurve σ k l p (.inr m) t) (planePoint (holeCentre σ + sphereAbscissa s.castSucc / 4) 0)
      rw [planePoint_sub, sub_zero, norm_planePoint_zero] at h3
      simp only [bandCurve, sub_add_cancel_left, norm_neg, norm_smul, norm_markDir,
        Real.norm_eq_abs, mul_one, abs_of_nonneg (show 0 ≤ shellRadius (shellTime m t) by linarith)]
        at h h3
      cases σ <;> fin_cases s <;> norm_num [holeCentre, sphereAbscissa] at h h3 <;> linarith

/-- A band that leaves the ball of radius `97/25` is at a straight end at the large sphere. -/
theorem band_far {q : NestBand} {t : ℝ} (ht : t ∈ Icc (bandLo q) (bandHi q))
    (h : 97 / 25 ≤ ‖bandCurve σ k l p q t‖) :
    ∃ m, q = outerEndBand m ∧ ∃ ρ ∈ endRange 2 m, 97 / 25 ≤ ρ ∧
      IsSpokeAt σ k l p q t 0 m ρ := by
  by_cases hq : ∃ j, q = .inl (false, j)
  · obtain ⟨j, rfl⟩ := hq
    have hsq : (97 / 25) ^ 2 ≤ coreX (outerOffset σ k l p) (arcAt j) t ^ 2 +
        coreZ (arcAt j) t ^ 2 := by
      rw [← norm_sq_planePoint]
      exact pow_le_pow_left₀ (by norm_num) h 2
    obtain ⟨m, hm, ρ, hr, rfl, hle⟩ :=
      exists_end_of_far (offsets_mem σ k l p).1 (Icc_band_subset _ ht) hsq
    have hj : j = highBranchlet m := by
      have : arcAt j = 0 ∨ arcAt j = 3 ∨ arcAt j = 2 := by
        fin_cases m <;> simp [sphereEnd] at hm <;> simp [hm]
      obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl := fin_seven j <;>
        fin_cases m <;> simp [arcAt, sphereEnd] at hm this <;> simp [highBranchlet]
    subst hj
    exact ⟨m, rfl, ρ, hr, hle, (isSpokeAt_outer hr).1⟩
  · obtain ⟨c, hc, hle⟩ := inner_band_norm (σ := σ) (k := k) (l := l) (p := p) ht
      fun j e ↦ hq ⟨j, e⟩
    have := norm_le_norm_sub_add (bandCurve σ k l p q t) (planePoint c 0)
    rw [norm_planePoint_zero] at this
    rcases hc with rfl | rfl <;> norm_num at this <;> linarith

end Canon.RoundPants
