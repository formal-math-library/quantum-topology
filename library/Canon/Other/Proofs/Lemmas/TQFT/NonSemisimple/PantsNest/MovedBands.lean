import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.PantsNest.BandEnds

/-!
# The bands after the moves

In the range of heights of the box the move of a nesting takes each band into the image of a strand
under the shift of that nesting, its height changing as that of the strand does; below and above
this range it takes the bands to radii.

## Main definitions

* `Canon.RoundPants.bandStrand`: the strand of a band.
* `Canon.RoundPants.movedCurve`, `Canon.RoundPants.movedSpeed`.

## Main results

* `Canon.RoundPants.movedCurve_mem_chain`, `Canon.RoundPants.movedSpeed_sign`;
* `Canon.RoundPants.band_bottom`, `Canon.RoundPants.band_top`.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff Topology

namespace Canon.RoundPants

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The strand of a band: an inner branchlet at the large sphere continues an outer one, and the
radii of the shell continue those of the outer pants into the other hole. -/
def bandStrand (σ : Bool) : NestBand → NestStrand
  | .inl (false, j) => .inl j
  | .inl (true, i) =>
    ![.inl ((bif σ then ![0, 1, 2] else ![4, 5, 6] : Fin 3 → Fin 7) 0), .inr 0, .inr 1,
      .inl ((bif σ then ![0, 1, 2] else ![4, 5, 6] : Fin 3 → Fin 7) 1), .inr 2, .inr 3,
      .inl ((bif σ then ![0, 1, 2] else ![4, 5, 6] : Fin 3 → Fin 7) 2)] i
  | .inr m => .inl ((bif σ then ![4, 5, 6] else ![0, 1, 2] : Fin 3 → Fin 7) m)

variable (σ : Bool) (k l p : ℤ)

theorem strandDegree_bandStrand (q : NestBand) :
    strandDegree σ k l p (bandStrand σ q) = bandDegree σ k l p q := by
  rcases q with ⟨b | b, j⟩ | m
  · rfl
  · obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl := fin_seven j <;> cases σ <;>
      simp [bandStrand, strandDegree, bandDegree, branchletDegree, outerDegrees, innerDegrees,
        arcAt, legDegree, innerAt]
  · obtain rfl | rfl | rfl := fin_three m <;> cases σ <;>
      simp [bandStrand, strandDegree, bandDegree, branchletDegree, outerDegrees, shellDegree,
        arcAt, legDegree]

variable (r : ℕ) [r.AtLeastTwo]

theorem strandColour_bandStrand (q : NestBand) :
    strandColour σ k l p r (bandStrand σ q) = bandColour σ k l p r q := by
  rcases q with ⟨b | b, j⟩ | m
  · rfl
  · obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl := fin_seven j <;> cases σ <;>
      simp [bandStrand, strandColour, bandColour, branchletColour, outerDegrees, innerDegrees,
        arcAt, colour, innerAt]
  · obtain rfl | rfl | rfl := fin_three m <;> cases σ <;>
      simp [bandStrand, strandColour, bandColour, branchletColour, outerDegrees, shellDegree,
        arcAt, colour, DecoratedSurface.gradingColour]

/-- The core of a band after the move. -/
def movedCurve (q : NestBand) (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  nestMove σ (bandCurve σ k l p q t)

/-- The velocity of a band after the move. -/
def movedSpeed (q : NestBand) (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  fderiv ℝ (nestMove σ) (bandCurve σ k l p q t) (bandSpeed σ k l p q t)

theorem hasDerivAt_movedCurve (q : NestBand) (t : ℝ) :
    HasDerivAt (movedCurve σ k l p q) (movedSpeed σ k l p q t) t :=
  (((nestMove σ).contMDiff.contDiff.differentiable (by simp)) _).hasFDerivAt.comp_hasDerivAt t
    ((contDiff_bandCurve σ k l p q).differentiable (by simp) t).hasDerivAt

variable {σ k l p}

/-- A band is away from the compressions or at one of the straight ends. -/
theorem band_regime {q : NestBand} {t : ℝ} (ht : t ∈ Icc (bandLo q) (bandHi q)) :
    (‖bandCurve σ k l p q t‖ < 97 / 25 ∧
        ∀ i, 7 / 25 < ‖bandCurve σ k l p q t - planePoint (holeAbscissas σ i) 0‖) ∨
      (∃ i m, q = endBand σ i m ∧ ∃ ρ ∈ Ico (1 / 4 : ℝ) (57 / 200),
        IsSpokeAt σ k l p q t (planePoint (holeAbscissas σ i) 0) m ρ) ∨
      ∃ m, q = outerEndBand m ∧ ∃ ρ ∈ endRange 2 m, 97 / 25 ≤ ρ ∧
        IsSpokeAt σ k l p q t 0 m ρ := by
  rcases le_or_gt (97 / 25) ‖bandCurve σ k l p q t‖ with h | h
  · exact .inr (.inr (band_far ht h))
  by_cases h' : ∀ i, 7 / 25 < ‖bandCurve σ k l p q t - planePoint (holeAbscissas σ i) 0‖
  · exact .inl ⟨h, h'⟩
  · push Not at h'
    obtain ⟨i, hi⟩ := h'
    exact .inr (.inl ⟨i, band_near ht (by linarith)⟩)

theorem seam_mem_branchDom {j : Fin 7} (hj : j ≠ 3) : seam j ∈ branchDom j := by
  have := squareHalf_le
  obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl := fin_seven j <;>
    simp [branchDom, seam] at hj ⊢ <;> norm_num <;> linarith

theorem coreZ_band_bounds {δ : ℝ} (hδ : δ ∈ Icc 0 portOffset) {j : Fin 7} {b : Bool} {t : ℝ}
    (ht : t ∈ Icc (bandLo (.inl (b, j))) (bandHi (.inl (b, j)))) :
    coreZ (arcAt j) t ∈ (![Icc (3 / 5) (12 / 5), Icc 1 (5 / 2 - squareHalf),
      Icc (3 / 5) (3 / 2), Icc (5 / 2 + squareHalf) 4, Icc (3 / 5) (3 / 2),
      Icc 1 (5 / 2 - squareHalf), Icc (3 / 5) (12 / 5)] : Fin 7 → Set ℝ) j := by
  have ht' := Icc_band_subset _ ht
  obtain ⟨⟨-, a⟩, ⟨-, b'⟩, ⟨-, c⟩, -, d⟩ := core_bounds δ ht'
  obtain ⟨-, -, f, e, -⟩ := leg_bounds hδ ht'
  obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl := fin_seven j
  exacts [a, e, b', d, b', f.symm ▸ e, c]

/-- A point of a band in the range of heights is on its strand. -/
theorem chain_of_band_point {q : NestBand} {t x z : ℝ} (ht : t ∈ Icc (bandLo q) (bandHi q))
    (e : bandCurve σ k l p q t = planePoint x z) (hz : z ∈ Icc nestBottom nestTop') :
    z ∈ Icc (chainLo σ (bandStrand σ q)) (chainHi (bandStrand σ q)) ∧
      chainX σ (outerOffset σ k l p) (innerOffset σ k l p) (bandStrand σ q) z = x := by
  obtain ⟨hd, hd'⟩ := offsets_mem σ k l p
  obtain ⟨hz0, hz1⟩ := hz
  have hsq : squareHalf = 1 / 4 := rfl
  rcases q with ⟨b | b, j⟩ | m
  · have hb := coreZ_band_bounds hd ht
    simp only [bandCurve, core, planePoint_inj] at e
    obtain ⟨rfl, rfl⟩ := e
    have hr : coreZ (arcAt j) t ∈ Icc (chainLo σ (.inl j)) (chainHi (.inl j)) := by
      obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl := fin_seven j <;> cases σ <;>
        simp [nestBottom, nestTop', hsq] at hb hz0 hz1 ⊢ <;>
        simp [chainLo, chainHi, under, nestBottom, nestTop', hsq] <;>
        constructor <;> linarith [hb.1, hb.2]
    refine ⟨hr, ?_⟩
    simp only [bandStrand, chainX, follow]
    have hs : under σ j ≠ none → seam j ≤ coreZ (arcAt j) t := fun h ↦ by
      obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl := fin_seven j <;> cases σ <;>
        simp [under] at h <;> simp [seam] at hb ⊢ <;> linarith [hb.1]
    have hx : branchX σ (outerOffset σ k l p) (innerOffset σ k l p) (false, j)
        (coreZ (arcAt j) t) = coreX (outerOffset σ k l p) (arcAt j) t :=
      abscissaAt_coreZ _ _ (mem_span_of_band ht)
    split_ifs with hle
    · rcases hu : under σ j with _ | i
      · simpa [hu] using hx
      · obtain ⟨-, -, -, hj3, -⟩ := under_eq_some hu
        simp only [Option.map_some, Option.getD_some]
        have he : coreZ (arcAt j) t = seam j := le_antisymm hle (hs (by simp [hu]))
        rw [← hx]
        refine branchX_seam hd hu (he ▸ seam_mem_branchDom hj3)
          ((follow_spec σ (s := .inl j) hr).1 i (by simp [follow, hu, hle])).1 hle fun _ ↦ ?_
        rw [he]
        obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl := fin_seven j <;>
          simp [seam] at hj3 ⊢ <;> norm_num
    · exact hx
  · have hb := coreZ_band_bounds hd' ht
    simp only [bandCurve, core, inner_shrink_eq, planePoint_inj] at e
    obtain ⟨rfl, rfl⟩ := e
    have hx : branchX σ (outerOffset σ k l p) (innerOffset σ k l p) (true, j)
        (coreZ (arcAt j) t / 4) =
          holeCentre σ + coreX (innerOffset σ k l p) (arcAt j) t / 4 := by
      simp only [branchX, mul_div_cancel₀ _ (show (4 : ℝ) ≠ 0 by norm_num),
        abscissaAt_coreZ _ _ (mem_span_of_band ht)]
    refine ⟨?_, ?_⟩
    · obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl := fin_seven j <;> cases σ <;>
        simp [nestBottom, nestTop', hsq] at hb hz0 hz1 <;>
        simp [bandStrand, chainLo, chainHi, under, nestBottom, nestTop', hsq] <;>
        constructor <;> linarith [hb.1, hb.2]
    · rw [← hx, chainX]
      congr 1
      obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl := fin_seven j <;> cases σ <;>
        simp [hsq] at hb <;> simp [bandStrand, follow, under, seam, innerAt] <;>
        exact if_pos (by linarith [hb.1, hb.2])
  · obtain ⟨h1, h2⟩ := shellRadius_mem (shellTime_mem (m := m) (Icc_band_subset _ ht)).1
    simp only [bandCurve, centre_add_markDir, planePoint_inj] at e
    obtain ⟨rfl, rfl⟩ := e
    have hle : shellRadius (shellTime m t) * ![3 / 5, 1, 3 / 5] m ≤ ![3 / 5, 1, 3 / 5] m := by
      obtain rfl | rfl | rfl := fin_three m <;> simp <;> linarith
    set R := shellRadius (shellTime m t)
    have hr : R * ![3 / 5, 1, 3 / 5] m ∈
        Icc (chainLo σ (bandStrand σ (.inr m))) (chainHi (bandStrand σ (.inr m))) := by
      obtain rfl | rfl | rfl := fin_three m <;> cases σ <;>
        simp [nestBottom, nestTop'] at hz0 hz1 hle <;>
        simp [bandStrand, chainLo, chainHi, under, nestBottom, nestTop', hsq] <;>
        constructor <;> linarith
    refine ⟨hr, ?_⟩
    obtain ⟨j, hj, hu, h3, hc, hm, hseam⟩ : ∃ j, bandStrand σ (.inr m) = .inl j ∧
        under σ j = none ∧ j ≠ 3 ∧ lowCentre j = -holeCentre σ ∧ lowMark j = m ∧
          seam j = ![3 / 5, 1, 3 / 5] m := by
      refine ⟨_, rfl, ?_⟩
      obtain rfl | rfl | rfl := fin_three m <;> cases σ <;>
        simp [under, lowCentre, lowMark, seam, holeCentre]
    rw [hj] at hr ⊢
    simp only [chainX, follow, hu, Option.map_none, Option.getD_none, ite_self, branchX]
    rw [abscissaAt_low hd h3 ((follow_spec σ (s := .inl j) hr).2 j (by simp [follow, hu])).1
      (hle.trans hseam.ge), hc, hm]
    obtain rfl | rfl | rfl := fin_three m <;> simp [markSlope] <;> ring

/-- The points of the radii about the small centres are on the strands. -/
theorem chain_of_inner_spoke {i m : Fin 3} {g : ℝ} (hg : g ∈ Icc (0 : ℝ) (57 / 200))
    (hz : g * ![3 / 5, 1, 3 / 5] m ∈ Icc nestBottom nestTop') :
    g * ![3 / 5, 1, 3 / 5] m ∈ Icc (chainLo σ (bandStrand σ (endBand σ i m)))
        (chainHi (bandStrand σ (endBand σ i m))) ∧
      chainX σ (outerOffset σ k l p) (innerOffset σ k l p) (bandStrand σ (endBand σ i m))
        (g * ![3 / 5, 1, 3 / 5] m) = holeAbscissas σ i + g * ![-4 / 5, 0, 4 / 5] m := by
  obtain ⟨hd, hd'⟩ := offsets_mem σ k l p
  obtain ⟨hz0, hz1⟩ := hz
  have hsq : squareHalf = 1 / 4 := rfl
  have he : ![3 / 5, 1, 3 / 5] m ≤ (1 : ℝ) ∧ (0 : ℝ) < ![3 / 5, 1, 3 / 5] m := by
    obtain rfl | rfl | rfl := fin_three m <;> simp <;> norm_num
  by_cases hg4 : 1 / 4 ≤ g
  · obtain ⟨t, ht, hs⟩ :=
      exists_endBand_spoke (σ := σ) (k := k) (l := l) (p := p) i m ⟨hg4, hg.2⟩
    exact chain_of_band_point ht (hs.curve_eq.trans (centre_add_markDir _ _ _)) ⟨hz0, hz1⟩
  rw [not_le] at hg4
  set z := g * ![3 / 5, 1, 3 / 5] m with hzdef
  have hz4 : 4 * z ≤ ![3 / 5, 1, 3 / 5] m := by rw [hzdef]; nlinarith [he.2]
  rcases hs : holeSite σ i with _ | s
  · obtain ⟨j, hj, hu, h3, hc, hm, hseam⟩ : ∃ j, bandStrand σ (endBand σ i m) = .inl j ∧
        under σ j = none ∧ j ≠ 3 ∧ lowCentre j = holeAbscissas σ i ∧ lowMark j = m ∧
          seam j = ![3 / 5, 1, 3 / 5] m := by
      simp only [endBand, hs, Option.elim_none, holeAbscissa_eq_site.2 hs]
      refine ⟨_, rfl, ?_⟩
      obtain rfl | rfl | rfl := fin_three m <;> cases σ <;>
        simp [under, lowCentre, lowMark, seam, holeCentre]
    rw [hj]
    have hr : z ∈ Icc (chainLo σ (.inl j)) (chainHi (.inl j)) := by
      have : z ≤ 1 / 4 := by linarith [hz4, he.1]
      obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl := fin_seven j <;> cases σ <;>
        simp [under] at hu h3 <;> simp [nestBottom, nestTop'] at hz0 hz1 <;>
        simp [chainLo, chainHi, under, nestBottom, nestTop', hsq] <;> constructor <;> linarith
    refine ⟨hr, ?_⟩
    simp only [chainX, follow, hu, Option.map_none, Option.getD_none, ite_self, branchX]
    rw [abscissaAt_low hd h3 ((follow_spec σ (s := .inl j) hr).2 j (by simp [follow, hu])).1
      (hseam.symm ▸ by linarith [hz0, show (0 : ℝ) ≤ nestBottom by norm_num [nestBottom]]), hc, hm]
    obtain rfl | rfl | rfl := fin_three m <;> simp [markSlope, hzdef] <;> ring
  · have hj : lowBranchlet s m ≠ 3 ∧ lowCentre (lowBranchlet s m) = sphereAbscissa s.castSucc ∧
        lowMark (lowBranchlet s m) = m ∧ seam (lowBranchlet s m) = ![3 / 5, 1, 3 / 5] m := by
      obtain rfl | rfl : s = 0 ∨ s = 1 := (by fin_cases s <;> simp) <;>
        obtain rfl | rfl | rfl := fin_three m <;>
          simp [lowBranchlet, lowCentre, lowMark, seam, sphereAbscissa]
    obtain ⟨h3, hc, hm, hseam⟩ := hj
    have hr : z ∈ Icc (chainLo σ (bandStrand σ (endBand σ i m)))
          (chainHi (bandStrand σ (endBand σ i m))) ∧
        follow σ (bandStrand σ (endBand σ i m)) z = (true, lowBranchlet s m) := by
      have : z ≤ 1 / 4 := by linarith [hz4, he.1]
      simp only [endBand, hs, Option.elim_some]
      obtain rfl | rfl : s = 0 ∨ s = 1 := (by fin_cases s <;> simp) <;>
        obtain rfl | rfl | rfl := fin_three m <;> cases σ <;>
        simp [nestBottom, nestTop'] at hz0 hz1 hz4 <;>
        simp [lowBranchlet, bandStrand, follow, innerAt, under, seam, chainLo, chainHi, nestBottom,
          nestTop', hsq] <;>
        (repeat' constructor) <;> first | linarith | exact if_pos (by linarith)
    refine ⟨hr.1, ?_⟩
    rw [chainX, hr.2, branchX, abscissaAt_low hd' h3
      ((follow_spec σ hr.1).1 _ hr.2).1 (hseam.symm ▸ hz4), hc, hm, holeAbscissa_eq_site.1 s hs]
    obtain rfl | rfl | rfl := fin_three m <;> simp [markSlope, hzdef] <;> ring

/-- The points of the radii at the large sphere are on the strands. -/
theorem chain_of_outer_spoke {m : Fin 3} {g : ℝ} (hg : 97 / 25 ≤ g)
    (hz : g * ![3 / 5, 1, 3 / 5] m ∈ Icc nestBottom nestTop') :
    g * ![3 / 5, 1, 3 / 5] m ∈ Icc (chainLo σ (bandStrand σ (outerEndBand m)))
        (chainHi (bandStrand σ (outerEndBand m))) ∧
      chainX σ (outerOffset σ k l p) (innerOffset σ k l p) (bandStrand σ (outerEndBand m))
        (g * ![3 / 5, 1, 3 / 5] m) = g * ![-4 / 5, 0, 4 / 5] m := by
  have hsq : squareHalf = 1 / 4 := rfl
  by_cases hg4 : g ≤ 4
  · have hr : g ∈ endRange 2 m := by
      obtain rfl | rfl | rfl := fin_three m <;> simp [endRange] <;> constructor <;> linarith
    obtain ⟨t, ht, hs⟩ := exists_outerEndBand_spoke (σ := σ) (k := k) (l := l) (p := p) m hr
    refine chain_of_band_point ht (hs.curve_eq.trans ?_) hz
    rw [zero_add, markDir, smul_planePoint]
  rw [not_le] at hg4
  set z := g * ![3 / 5, 1, 3 / 5] m with hzdef
  obtain ⟨hz0, hz1⟩ := hz
  have hlo : 12 / 5 < z := by
    obtain rfl | rfl | rfl := fin_three m <;> simp [hzdef] <;> linarith
  have hj : highMark (highBranchlet m) = m ∧
      (highBranchlet m = 0 ∨ highBranchlet m = 3 ∨ highBranchlet m = 6) := by
    obtain rfl | rfl | rfl := fin_three m <;> simp [highBranchlet, highMark]
  have hz4 : m = 1 → 4 < z := fun e ↦ by subst e; simpa [hzdef] using hg4
  have hr : z ∈ Icc (chainLo σ (.inl (highBranchlet m))) (chainHi (.inl (highBranchlet m))) ∧
      follow σ (.inl (highBranchlet m)) z = (false, highBranchlet m) := by
    obtain rfl | rfl | rfl := fin_three m <;> cases σ <;>
      simp [nestBottom, nestTop'] at hz0 hz1 hz4 <;>
      simp [highBranchlet, follow, under, seam, chainLo, chainHi, nestBottom, nestTop', hsq] <;>
      (repeat' constructor) <;> first | linarith | exact if_neg (by linarith)
  refine ⟨hr.1, ?_⟩
  rw [outerEndBand, bandStrand, chainX, hr.2, branchX,
    abscissaAt_high hj.2 ((follow_spec σ hr.1).2 _ hr.2).1 fun _ ↦ hlo.le, hj.1]
  obtain rfl | rfl | rfl := fin_three m <;> simp [markSlope, hzdef] <;> ring

theorem nestSlide_planePoint (x z : ℝ) :
    nestSlide σ (planePoint x z) =
      planePoint (x + shiftWidth (z ^ 2) * nestShift σ x) z := by
  ext j
  fin_cases j <;> simp [nestSlide, planePoint]

theorem stretch_bounds {ρ : ℝ} (hρ : 0 ≤ ρ) :
    innerStretch ρ ∈ Icc 0 ρ ∧ ρ ≤ outerStretch ρ :=
  ⟨⟨mul_nonneg (nestScale_pos _).le hρ, mul_le_of_le_one_left hρ (nestScale_le_one _)⟩,
    le_mul_of_one_le_left hρ (one_le_outerScale _)⟩

/-- In the range of heights of the box the moved band is the shifted strand, which does not reach
out to the sides. -/
theorem movedCurve_mem_chain {q : NestBand} {t : ℝ} (ht : t ∈ Icc (bandLo q) (bandHi q))
    (hz : movedCurve σ k l p q t 2 ∈ Icc nestBottom nestTop') :
    movedCurve σ k l p q t 2 ∈ Icc (chainLo σ (bandStrand σ q)) (chainHi (bandStrand σ q)) ∧
      movedCurve σ k l p q t = nestSlide σ (planePoint
        (chainX σ (outerOffset σ k l p) (innerOffset σ k l p) (bandStrand σ q)
          (movedCurve σ k l p q t 2)) (movedCurve σ k l p q t 2)) ∧
      |chainX σ (outerOffset σ k l p) (innerOffset σ k l p) (bandStrand σ q)
        (movedCurve σ k l p q t 2)| ≤ 39 / 10 := by
  rcases band_regime (σ := σ) (k := k) (l := l) (p := p) ht with ⟨hn, hc⟩ |
      ⟨i, m, rfl, ρ, hρ, hs⟩ | ⟨m, rfl, ρ, hρ, hle, hs⟩
  · have e := nestMove_of_between σ hn.le fun i ↦ (hc i).le
    obtain ⟨x, z, hxz⟩ : ∃ x z, bandCurve σ k l p q t = planePoint x z := by
      rcases q with ⟨b | b, j⟩ | m
      exacts [⟨_, _, rfl⟩, ⟨_, _, inner_shrink_eq ..⟩, ⟨_, _, centre_add_markDir ..⟩]
    rw [movedCurve, e, hxz, nestSlide_planePoint] at hz ⊢
    simp only [planePoint_two] at hz ⊢
    obtain ⟨h1, h2⟩ := chain_of_band_point ht hxz hz
    refine ⟨h1, by rw [h2, nestSlide_planePoint], ?_⟩
    have hx := PiLp.norm_apply_le (bandCurve σ k l p q t) (0 : Fin 3)
    rw [hxz, planePoint_zero, Real.norm_eq_abs] at hx
    rw [h2]
    linarith [show ‖planePoint x z‖ < 97 / 25 from hxz ▸ hn]
  · have h0 : 0 ≤ ρ := le_trans (by norm_num) hρ.1
    obtain ⟨e, -⟩ := nestMove_inner_spoke σ i m h0 (by linarith [hρ.2])
    obtain ⟨⟨hg0, hg1⟩, -⟩ := stretch_bounds h0
    set g := innerStretch ρ
    rw [movedCurve, hs.curve_eq, e, nestCentre, centre_add_markDir] at hz ⊢
    simp only [planePoint_two] at hz ⊢
    obtain ⟨h1, h2⟩ := chain_of_inner_spoke (k := k) (l := l) (p := p) (σ := σ) (i := i) (m := m)
      ⟨hg0, by linarith [hρ.2]⟩ hz
    refine and_assoc.1 ⟨⟨h1, ?_⟩, ?_⟩
    rotate_left
    · rw [h2, abs_le]
      obtain rfl | rfl | rfl := fin_three i <;> obtain rfl | rfl | rfl := fin_three m <;>
        cases σ <;>
        simp [holeAbscissas, leftCentres, rightCentres] <;> constructor <;> linarith [hρ.2]
    have hx : |g * ![-4 / 5, 0, 4 / 5] m| ≤ 7 / 25 := by
      obtain rfl | rfl | rfl := fin_three m <;> simp [abs_mul, abs_div, abs_of_nonneg hg0] <;>
        linarith [hρ.2]
    have hw : (g * ![3 / 5, 1, 3 / 5] m) ^ 2 ≤ (3 / 4) ^ 2 := by
      obtain rfl | rfl | rfl := fin_three m <;> simp <;> nlinarith [hρ.2]
    rw [h2, nestSlide_planePoint, nestShift_near σ (i := i) (by simpa using hx),
      shiftWidth_of_le hw, planePoint_inj]
    exact ⟨by ring, rfl⟩
  · obtain ⟨e, -⟩ := nestMove_outer_spoke σ m (.inl (by linarith : 77 / 20 < ρ))
    obtain ⟨-, hg⟩ := stretch_bounds (ρ := ρ) (by linarith)
    set g := outerStretch ρ
    rw [movedCurve, hs.curve_eq, zero_add, e, markDir, smul_planePoint] at hz ⊢
    simp only [planePoint_two] at hz ⊢
    obtain ⟨h1, h2⟩ := chain_of_outer_spoke (k := k) (l := l) (p := p) (σ := σ) (m := m)
      (hle.trans hg) hz
    refine and_assoc.1 ⟨⟨h1, ?_⟩, ?_⟩
    rotate_left
    · rw [h2, abs_le]
      have := hz.2
      obtain rfl | rfl | rfl := fin_three m <;> simp [nestTop'] at this ⊢ <;> norm_num <;>
        constructor <;> linarith
    have hw : (11 / 10) ^ 2 ≤ (g * ![3 / 5, 1, 3 / 5] m) ^ 2 :=
      pow_le_pow_left₀ (by norm_num)
        (by obtain rfl | rfl | rfl := fin_three m <;> simp <;> linarith) 2
    rw [h2, nestSlide_planePoint, shiftWidth_of_ge hw, zero_mul, add_zero]

/-- Along a band, save at the top of an arch, the height after the move changes in the direction of
its strand. -/
theorem movedSpeed_sign {q : NestBand} {t : ℝ} (ht : t ∈ Icc (bandLo q) (bandHi q))
    (hapex : ∀ b j, q = .inl (b, j) → arcAt j = 1 → t ≠ 1 / 2) :
    bif strandRises (bandStrand σ q) then 0 < movedSpeed σ k l p q t 2
      else movedSpeed σ k l p q t 2 < 0 := by
  have hspoke : ∀ {m : Fin 3} {a b : ℝ}, 0 < a → 0 < b →
      (m = 2 ↔ strandRises (bandStrand σ q) = true) →
      movedSpeed σ k l p q t = (a * markSign m) • b • markDir m →
      bif strandRises (bandStrand σ q) then 0 < movedSpeed σ k l p q t 2
        else movedSpeed σ k l p q t 2 < 0 := fun {m a b} ha hb hm e ↦ by
    rw [e]
    have := (markDir_one_pos m).1
    have hp : 0 < a * (b * markDir m 2) := by positivity
    cases h : strandRises (bandStrand σ q) <;> simp [h] at hm <;>
      obtain rfl | rfl | rfl := fin_three m <;>
      simp [markSign] at hm hp ⊢ <;> linarith
  rcases band_regime (σ := σ) (k := k) (l := l) (p := p) ht with ⟨hn, hc⟩ |
      ⟨i, m, rfl, ρ, hρ, hs⟩ | ⟨m, rfl, ρ, hρ, hle, hs⟩
  · have hev : ∀ᶠ u in 𝓝 t, movedCurve σ k l p q u 2 = bandCurve σ k l p q u 2 := by
      have hcont := (contDiff_bandCurve σ k l p q).continuous.continuousAt (x := t)
      filter_upwards [hcont.eventually ((isOpen_lt continuous_norm continuous_const).mem_nhds hn),
        hcont.eventually (Filter.eventually_all.2 fun i ↦ (isOpen_lt continuous_const
          (continuous_id.sub continuous_const).norm).mem_nhds (hc i))] with u h1 h2
      rw [movedCurve, nestMove_of_between σ (le_of_lt h1) fun i ↦ le_of_lt (h2 i)]
      simp [nestSlide]
    have hd : ∀ {γ : ℝ → E3} {v : E3}, HasDerivAt γ v t → HasDerivAt (fun u ↦ γ u 2) (v 2) t :=
      fun h ↦ (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt.comp_hasDerivAt t h
    have e : movedSpeed σ k l p q t 2 = bandSpeed σ k l p q t 2 :=
      (hd (hasDerivAt_movedCurve σ k l p q t)).unique
        ((hd ((contDiff_bandCurve σ k l p q).differentiable (by simp) t).hasDerivAt)
          |>.congr_of_eventuallyEq hev)
    rw [e]
    rcases q with ⟨b | b, j⟩ | m
    · rw [(bandSpeed_pants σ k l p j t).1]
      simpa [bandStrand, strandRises, speed] using
        speedZ_sign j (mem_span_of_band ht) (hapex _ _ rfl)
    · rw [(bandSpeed_pants σ k l p j t).2]
      have h := speedZ_sign j (mem_span_of_band ht) (hapex _ _ rfl)
      obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl := fin_seven j <;> cases σ <;>
        simp [bandStrand, strandRises, innerAt, rises, arcAt, speed] at h ⊢ <;> linarith
    · obtain ⟨a, ha, ea⟩ := exists_bandSpeed_shell σ k l p m t
      rw [ea]
      obtain rfl | rfl | rfl := fin_three m <;> cases σ <;>
        simp [bandStrand, strandRises, rises, markSign, markDir] <;> linarith
  · obtain ⟨-, b, hb, -, hD, -⟩ :=
      nestMove_inner_spoke σ i m (le_trans (by norm_num) hρ.1) (by linarith [hρ.2])
    obtain ⟨a, ha, ea⟩ := hs.speed_eq
    refine hspoke ha hb ?_ (by rw [movedSpeed, hs.curve_eq, ea, map_smul, hD])
    obtain rfl | rfl | rfl := fin_three m <;> obtain rfl | rfl | rfl := fin_three i <;> cases σ <;>
      simp [endBand, holeSite, lowBranchlet, bandStrand, strandRises, rises, innerAt]
  · obtain ⟨-, b, hb, -, hD, -⟩ := nestMove_outer_spoke σ m (.inl (by linarith : 77 / 20 < ρ))
    obtain ⟨a, ha, ea⟩ := hs.speed_eq
    refine hspoke ha hb ?_ (by rw [movedSpeed, hs.curve_eq, zero_add, ea, map_smul, hD])
    obtain rfl | rfl | rfl := fin_three m <;>
      simp [outerEndBand, highBranchlet, bandStrand, strandRises, rises]

/-- Below the box a moved band is at a straight end at a small sphere. -/
theorem band_bottom {q : NestBand} {t : ℝ} (ht : t ∈ Icc (bandLo q) (bandHi q))
    (hz : movedCurve σ k l p q t 2 ≤ 29 / 200) :
    ∃ i m, q = endBand σ i m ∧ ∃ ρ ∈ Ico (1 / 4 : ℝ) (57 / 200),
      IsSpokeAt σ k l p q t (planePoint (holeAbscissas σ i) 0) m ρ := by
  rcases band_regime (σ := σ) (k := k) (l := l) (p := p) ht with ⟨hn, hc⟩ | h |
      ⟨m, rfl, ρ, hρ, hle, hs⟩
  · exfalso
    rw [movedCurve, nestMove_of_between σ hn.le fun i ↦ (hc i).le] at hz
    rcases q with ⟨b | b, j⟩ | m
    · have h := coreZ_band_bounds (offsets_mem σ k l p).1 ht
      simp [nestSlide, bandCurve, core] at hz
      obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl := fin_seven j <;> simp [squareHalf] at h <;>
        linarith [h.1]
    · have h := coreZ_band_bounds (offsets_mem σ k l p).2 ht
      simp [nestSlide, bandCurve, core, inner_shrink_eq] at hz
      obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl := fin_seven j <;> simp [squareHalf] at h <;>
        linarith [h.1]
    · obtain ⟨h1, -⟩ := shellRadius_mem (shellTime_mem (m := m) (Icc_band_subset _ ht)).1
      simp [nestSlide, bandCurve, centre_add_markDir] at hz
      obtain rfl | rfl | rfl := fin_three m <;> simp at hz <;> linarith
  · exact h
  · exfalso
    obtain ⟨e, -⟩ := nestMove_outer_spoke σ m (.inl (by linarith : 77 / 20 < ρ))
    rw [movedCurve, hs.curve_eq, zero_add, e] at hz
    simp at hz
    nlinarith [(markDir_one_pos m).1, (stretch_bounds (ρ := ρ) (by linarith)).2]

/-- Above the box a moved band is at a straight end at the large sphere. -/
theorem band_top {q : NestBand} {t : ℝ} (ht : t ∈ Icc (bandLo q) (bandHi q))
    (hz : 579 / 200 ≤ movedCurve σ k l p q t 2) :
    ∃ m, q = outerEndBand m ∧ ∃ ρ ∈ endRange 2 m, (77 / 20 < ρ ∨ m = 1 ∧ 11 / 4 ≤ ρ) ∧
      IsSpokeAt σ k l p q t 0 m ρ := by
  rcases band_regime (σ := σ) (k := k) (l := l) (p := p) ht with ⟨hn, hc⟩ |
      ⟨i, m, rfl, ρ, hρ, hs⟩ | ⟨m, rfl, ρ, hρ, hle, hs⟩
  · rw [movedCurve, nestMove_of_between σ hn.le fun i ↦ (hc i).le] at hz
    rcases q with ⟨b | b, j⟩ | m
    · have h := coreZ_band_bounds (offsets_mem σ k l p).1 ht
      simp [nestSlide, bandCurve, core] at hz
      obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl := fin_seven j <;>
        simp [squareHalf] at h <;> try (exfalso; linarith [h.2])
      have h01 := Icc_band_subset _ ht
      have hr : 4 - 5 / 4 * t ∈ endRange 2 1 := by
        simp [endRange]; constructor <;> linarith [h01.1, h01.2]
      have he : t = endParam 2 1 (4 - 5 / 4 * t) := by simp [endParam]; ring
      refine ⟨1, rfl, _, hr, .inr ⟨rfl, hr.1⟩, ?_⟩
      have h2 := (isSpokeAt_outer (σ := σ) (k := k) (l := l) (p := p) hr).1
      rwa [← he] at h2
    · exfalso
      have h := coreZ_band_bounds (offsets_mem σ k l p).2 ht
      simp [nestSlide, bandCurve, core, inner_shrink_eq] at hz
      obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl := fin_seven j <;> simp [squareHalf] at h <;>
        linarith [h.2]
    · exfalso
      obtain ⟨-, h2⟩ := shellRadius_mem (shellTime_mem (m := m) (Icc_band_subset _ ht)).1
      simp [nestSlide, bandCurve, centre_add_markDir] at hz
      obtain rfl | rfl | rfl := fin_three m <;> simp at hz <;> linarith
  · exfalso
    have h0 : 0 ≤ ρ := le_trans (by norm_num) hρ.1
    obtain ⟨e, -⟩ := nestMove_inner_spoke σ i m h0 (by linarith [hρ.2])
    rw [movedCurve, hs.curve_eq, e] at hz
    simp [nestCentre] at hz
    obtain ⟨⟨hg0, hg1⟩, -⟩ := stretch_bounds h0
    nlinarith [(markDir_one_pos m).2, hρ.2]
  · exact ⟨m, rfl, ρ, hρ, .inl (by linarith), hs⟩

end Canon.RoundPants
