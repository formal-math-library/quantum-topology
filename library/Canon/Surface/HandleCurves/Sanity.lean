import Canon.Lemmas.Surface.GenusThreeSwap
import Canon.Lemmas.Surface.GenusTwoHandleCurves
import Canon.Lemmas.Surface.TypeGenus
import Canon.Surface.CurveChain.Sanity
import Canon.Surface.HandleCurves
import Mathlib.Data.Fin.VecNotation

/-!
# Tests for `Surface.IsHandleCurves`

* Examples: a level and an upright circle of the torus, for one handle; on the standard surface of
  genus two, the left hole, the middle section, the right hole, the right section, the outer seam
  and the circle inside it in the lower sheet.
* Non-examples: a surface of another genus; a curve with a further point; a first handle with two
  meridians; each missing crossing; two meridians of the second handle that are one; two handles
  that are one; on the surface of genus three, the sides of the last handle exchanged, and the
  second meridian of the middle handle a parallel copy of the first.
* Properties: for one handle the curves are a pair crossing once; for two handles seven curves, of
  which the two first meridians agree, meet in the pattern of the figure and cut off a piece on
  either side; in the example of genus two the last meridians bound a further piece, the ring
  between them, met by no other curve.
-/

noncomputable section

open Set Surface.GenusTwo Surface.CurveChainSanity

namespace Surface.HandleCurvesTest

/-- For a single handle the curves are two curves crossing once on a surface of genus one, the
second meridian being the first. -/
theorem isHandleCurves_one_iff {X : Type*} [TopologicalSpace X] (a b : Fin 1 → Set X)
    (c : Fin 0 → Set X) (e : Fin 1 → Set X) :
    IsHandleCurves a b c e ↔ IsOfType X 1 0 0 ∧ IsSimpleClosedCurve (a 0) ∧
      IsSimpleClosedCurve (b 0) ∧ e 0 = a 0 ∧ CrossOnce (a 0) (b 0) := by
  refine ⟨fun h => ⟨h.isOfType, (h.isSimpleClosedCurve_ab 0).1, (h.isSimpleClosedCurve_ab 0).2,
    h.e_zero, h.crossOnce_ab 0⟩, fun ⟨h, ha, hb, he, hab⟩ => ?_⟩
  have h1 : ∀ {j j' : Fin 1}, j ≠ j' → False := fun h => h (Subsingleton.elim _ _)
  exact ⟨h, fun j => (Fin.fin_one_eq_zero j).symm ▸ ⟨ha, hb⟩, fun j => j.elim0,
    fun j => (Fin.fin_one_eq_zero j).symm ▸ he.symm ▸ ha, he,
    fun j => (Fin.fin_one_eq_zero j).symm ▸ hab,
    fun j => (Fin.fin_one_eq_zero j).symm ▸ he.symm ▸ hab, fun j => j.elim0,
    fun _ _ h => (h1 h).elim, fun j h => absurd (Fin.fin_one_eq_zero j) h, fun j => j.elim0,
    fun j => j.elim0, fun j => j.elim0, fun j => j.elim0⟩

/-- Example: a level and an upright circle of the torus, for one handle. -/
theorem isHandleCurves_torus (s t : Circle) :
    IsHandleCurves ![level s] ![upright t] (Fin.elim0 : Fin 0 → Set (Circle × Circle))
      ![level s] :=
  (isHandleCurves_one_iff _ _ _ _).2 ⟨isOfType_torus, isSimpleClosedCurve_level s,
    isSimpleClosedCurve_upright t, rfl, crossOnce_level_upright s t⟩

/-- Example: the seven curves, two of them equal, on the surface of genus two. -/
theorem isHandleCurves_genusTwo :
    IsHandleCurves ![leftHole, outerSeam] ![middleSection, rightSection] ![rightHole]
      ![leftHole, innerCircle] := by
  obtain ⟨sL, sM, sH, sR, sO⟩ := isSimpleClosedCurve_chain
  obtain ⟨xLM, xHM, xHR, xOR⟩ := crossOnce_chain
  obtain ⟨dLH, dLR, dMR, dLO, dMO, dHO⟩ := disjoint_chain
  obtain ⟨xIR, dIM, dIL, dIH, dIO⟩ := innerCircle_spec
  refine ⟨isOfType_of_homeomorph_standard (Homeomorph.refl _), Fin.forall_fin_two.2
    ⟨⟨sL, sM⟩, sO, sR⟩, fun j => by fin_cases j; exact sH, Fin.forall_fin_two.2
    ⟨sL, isSimpleClosedCurve_innerCircle⟩, rfl, Fin.forall_fin_two.2 ⟨xLM, xOR⟩,
    Fin.forall_fin_two.2 ⟨xLM, xIR⟩, fun j => by fin_cases j; exact ⟨xHM, xHR⟩,
    fun j j' h => ?_, fun j h => ?_, fun j => ?_, fun j j' h => ?_, fun j => ?_, fun j => ?_⟩
  · fin_cases j <;> fin_cases j'
    · exact absurd rfl h
    · exact ⟨dLO, dLR, dMR, dLO, dLR, dIL.symm⟩
    · exact ⟨dLO.symm, dMO.symm, dMR.symm, dIL, dIM, dIL⟩
    · exact absurd rfl h
  · fin_cases j
    exacts [absurd rfl h, dIO.symm]
  · fin_cases j
    refine ⟨Fin.forall_fin_two.2 ⟨⟨dLH.symm, dLH.symm⟩, dHO, dIH.symm⟩, fun j' h h' => ?_⟩
    fin_cases j'
    exacts [absurd rfl h, absurd rfl h']
  · exact absurd (Subsingleton.elim j j') h
  · fin_cases j
    refine exists_piece_upper (by rintro q ((h | h) | h) <;> simp [h]) ?_ ?_
    · rintro q ((h | h) | h)
      exacts [(height_seam (.inl (.inr h))).le, (height_seam (.inr h)).le,
        (height_seam (.inl (.inl h))).le]
    · rintro q (h | h)
      · obtain ⟨i, h | h⟩ := mem_iUnion.1 h <;> fin_cases i
        exacts [(height_seam (.inl (.inr h))).le, (height_seam (.inl (.inl h))).le,
          (height_seam (.inl (.inr h))).le, h.1.le]
      · obtain ⟨i, h⟩ := mem_iUnion.1 h
        fin_cases i
        exact (height_seam (.inr h)).le
  · fin_cases j
    obtain ⟨rL, rH, rO⟩ := disjoint_seams_ring 0 (-1) (9 / 10)
    have rI := disjoint_lowerCircle_ring 0 (ρ := 9 / 10) (r := -1) (s := 9 / 10) (.inr le_rfl)
    change Disjoint innerCircle _ at rI
    refine exists_piece_inner (by rintro q ((h | h) | h) <;> simp [h]) ?_ ?_ <;>
      simp [disjoint_union_left, disjoint_iUnion_left, Fin.forall_fin_two, rL, rH, rO, rI]

/-- In the example of genus two the last meridians cut off a piece free of the other curves, the
ring between them: on the closed surface they are parallel, as relation (G) of the source says. -/
theorem exists_piece_last_meridians :
    ∃ x ∉ outerSeam ∪ innerCircle,
      Disjoint (connectedComponentIn (outerSeam ∪ innerCircle)ᶜ x)
        (leftHole ∪ rightHole ∪ middleSection) := by
  have dist_le_one : ∀ q : standard 2, dist (proj q) 0 ≤ 1 := fun q => by
    by_contra! h
    have e := dist_proj_sq q 0
    rw [Complex.ofReal_zero, sub_zero] at e
    set x := (q : EuclideanSpace ℝ (Fin 3)) 0
    set y := (q : EuclideanSpace ℝ (Fin 3)) 1
    have h1 : 1 < x ^ 2 + y ^ 2 := by nlinarith
    have hp : 0 ≤ prof (proj q) := sq_height q ▸ sq_nonneg _
    have h2 : 0 < (x + 1 / 2) ^ 2 + y ^ 2 - 1 / 36 := by nlinarith [sq_nonneg (2 * x + 1)]
    have h3 : 0 < (x - 1 / 2) ^ 2 + y ^ 2 - 1 / 36 := by nlinarith [sq_nonneg (2 * x - 1)]
    have h4 := mul_neg_of_neg_of_pos (show 1 - x ^ 2 - y ^ 2 < 0 by linarith) (mul_pos h2 h3)
    simp only [prof, proj, x, y] at hp h4
    linarith
  refine exists_piece_lower 0 (9 / 10) 2 (w := (⟨0, 19 / 20⟩ : ℂ)) (by norm_num [prof]) ?_ ?_ ?_ ?_
  · have e : dist (⟨0, 19 / 20⟩ : ℂ) 0 = 19 / 20 := by
      rw [dist_zero_right, Complex.norm_def, Complex.normSq_mk,
        show (0 : ℝ) * 0 + 19 / 20 * (19 / 20) = (19 / 20) ^ 2 by ring,
        Real.sqrt_sq (by norm_num)]
    exact ⟨by linarith, by linarith⟩
  · intro q hz hd _ hn
    rcases hz.lt_or_eq with hz | hz
    · rcases hd.lt_or_eq with hd' | hd'
      · exact absurd ⟨hz, hd', by linarith [dist_le_one q]⟩ hn
      · exact .inr ⟨hz, hd'.symm⟩
    · have e := dist_proj_sq q 0
      rw [Complex.ofReal_zero, sub_zero] at e
      have hd2 := pow_le_pow_left₀ (by norm_num) hd 2
      rcases mem_seams_of_height_eq_zero hz with (h | h) | h
      · exact .inl h
      · have h' := ((GenusTwo.mem_range_holeLoop_iff 0 q).1 h).2
        norm_num [holeCentre] at h'
        nlinarith [sq_nonneg ((q : EuclideanSpace ℝ (Fin 3)) 1)]
      · have h' := ((GenusTwo.mem_range_holeLoop_iff 1 q).1 h).2
        norm_num [holeCentre] at h'
        nlinarith [sq_nonneg ((q : EuclideanSpace ℝ (Fin 3)) 1)]
  · exact disjoint_union_left.2 ⟨(disjoint_seams_ring _ _ _).2.2,
      disjoint_lowerCircle_ring 0 (.inl le_rfl)⟩
  · refine disjoint_union_left.2 ⟨disjoint_union_left.2
      ⟨(disjoint_seams_ring _ _ _).1, (disjoint_seams_ring _ _ _).2.1⟩,
      disjoint_left.2 fun q ⟨hy, ha, hb⟩ ⟨_, hd, _⟩ => ?_⟩
    have e := dist_proj_sq q 0
    rw [Complex.ofReal_zero, hy] at e
    nlinarith

/-- The pattern for two handles, read off the definition. -/
theorem pattern_two {X : Type*} [TopologicalSpace X] {a b : Fin 2 → Set X} {c : Fin 1 → Set X}
    {e : Fin 2 → Set X} (h : IsHandleCurves a b c e) :
    IsOfType X 2 0 0 ∧ e 0 = a 0 ∧ CrossOnce (e 1) (b 1) ∧ CrossOnce (c 0) (b 0) ∧
      CrossOnce (c 0) (b 1) ∧ Disjoint (a 1) (e 1) ∧ Disjoint (a 0) (e 1) ∧
      Disjoint (a 0) (c 0) ∧ Disjoint (e 1) (c 0) ∧ Disjoint (b 0) (e 1) ∧
      Disjoint (b 0) (b 1) ∧ (∃ x ∉ a 0 ∪ c 0 ∪ a 1,
        Disjoint (connectedComponentIn (a 0 ∪ c 0 ∪ a 1)ᶜ x) (e 1)) ∧
      ∃ x ∉ e 0 ∪ c 0 ∪ e 1, Disjoint (connectedComponentIn (e 0 ∪ c 0 ∪ e 1)ᶜ x) (a 1) := by
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  obtain ⟨-, -, hbb, hea, heb, -⟩ := h.disjoint_handles 1 0 h10
  refine ⟨h.isOfType, h.e_zero, h.crossOnce_eb 1, (h.crossOnce_cb 0).1, (h.crossOnce_cb 0).2,
    h.disjoint_ae 1 h10, hea.symm, ((h.disjoint_c 0).1 0).1.symm, ((h.disjoint_c 0).1 1).2.symm,
    heb.symm, hbb.symm, ?_, ?_⟩
  · obtain ⟨x, hx, hd⟩ := h.pants_a 0
    exact ⟨x, hx, hd.mono_right fun q hq => .inl (mem_iUnion.2 ⟨1, .inr hq⟩)⟩
  · obtain ⟨x, hx, hd⟩ := h.pants_e 0
    exact ⟨x, hx, hd.mono_right fun q hq => .inl (mem_iUnion.2 ⟨1, .inl hq⟩)⟩

/-- A point of the torus off the first level and upright circle. -/
def torusPoint : Circle × Circle := (Circle.exp Real.pi, Circle.exp Real.pi)

theorem exp_pi_ne_one : Circle.exp Real.pi ≠ 1 := fun h => by
  have := congrArg (fun z : Circle => (z : ℂ).re) h
  norm_num [Circle.coe_exp, Complex.exp_mul_I] at this

/-- A meridian with a further point fails. -/
theorem not_isHandleCurves_meridian_point :
    ¬ IsHandleCurves ![leftHole, outerSeam ∪ {lowerPoint}] ![middleSection, rightSection]
      ![rightHole] ![leftHole, innerCircle] := fun h =>
  not_isSimpleClosedCurve_union_singleton isSimpleClosedCurve_chain.2.2.2.2
    lowerPoint_notMem.2.2.1 (h.isSimpleClosedCurve_ab 1).1

/-- A loop with a further point fails. -/
theorem not_isHandleCurves_loop_point :
    ¬ IsHandleCurves ![level 1] ![upright 1 ∪ {torusPoint}]
      (Fin.elim0 : Fin 0 → Set (Circle × Circle)) ![level 1] := fun h =>
  not_isSimpleClosedCurve_union_singleton (isSimpleClosedCurve_upright 1) exp_pi_ne_one
    (h.isSimpleClosedCurve_ab 0).2

/-- Two meridians of the first handle fail. -/
theorem not_isHandleCurves_two_first :
    ¬ IsHandleCurves ![level 1] ![upright 1] (Fin.elim0 : Fin 0 → Set (Circle × Circle))
      ![level (Circle.exp Real.pi)] := fun h => by
  have he : level (Circle.exp Real.pi) = level 1 := h.e_zero
  exact exp_pi_ne_one (he.subset (show (1, Circle.exp Real.pi) ∈ level (Circle.exp Real.pi) from rfl))

/-- A surface of genus two does not serve for one handle. -/
theorem not_isHandleCurves_genus :
    ¬ IsHandleCurves ![leftHole] ![middleSection] (Fin.elim0 : Fin 0 → Set (standard 2))
      ![leftHole] := fun h =>
  absurd (h.isOfType.genus_unique (isOfType_of_homeomorph_standard (Homeomorph.refl (standard 2))))
    (by norm_num)

/-- A joining curve with a further point fails. -/
theorem not_isHandleCurves_joining_point :
    ¬ IsHandleCurves ![leftHole, outerSeam] ![middleSection, rightSection]
      ![rightHole ∪ {lowerPoint}] ![leftHole, innerCircle] := fun h =>
  not_isSimpleClosedCurve_union_singleton isSimpleClosedCurve_chain.2.2.1 lowerPoint_notMem.2.1
    (h.isSimpleClosedCurve_c 0)

/-- A second meridian with a further point fails. -/
theorem not_isHandleCurves_second_point :
    ¬ IsHandleCurves ![leftHole, outerSeam] ![middleSection, rightSection] ![rightHole]
      ![leftHole, innerCircle ∪ {lowerPoint}] := fun h =>
  not_isSimpleClosedCurve_union_singleton isSimpleClosedCurve_innerCircle lowerPoint_notMem.2.2.2.1
    (h.isSimpleClosedCurve_e 1)

/-- A first-side meridian that misses its loop fails. -/
theorem not_isHandleCurves_no_ab :
    ¬ IsHandleCurves ![leftHole, smallCircle] ![middleSection, rightSection] ![rightHole]
      ![leftHole, outerSeam] := fun h =>
  not_crossOnce_of_disjoint (disjoint_smallCircle _ _) (h.crossOnce_ab 1)

/-- A second-side meridian that misses its loop fails. -/
theorem not_isHandleCurves_no_eb :
    ¬ IsHandleCurves ![leftHole, outerSeam] ![middleSection, rightSection] ![rightHole]
      ![leftHole, smallCircle] := fun h =>
  not_crossOnce_of_disjoint (disjoint_smallCircle _ _) (h.crossOnce_eb 1)

/-- A joining curve round the first hole only fails. -/
theorem not_isHandleCurves_no_succ :
    ¬ IsHandleCurves ![leftHole, outerSeam] ![middleSection, rightSection]
      ![lowerCircle ((-1 / 2 : ℝ) : ℂ) (1 / 5)] ![leftHole, innerCircle] := fun h =>
  not_crossOnce_of_disjoint
    (disjoint_lowerCircle_axisSection (.inl (by norm_num)) (.inl (by norm_num)))
    (h.crossOnce_cb 0).2

/-- A joining curve along the outer seam, crossing the second loop only, fails. -/
theorem not_isHandleCurves_no_castSucc :
    ¬ IsHandleCurves ![leftHole, outerSeam] ![middleSection, rightSection]
      ![lowerCircle ((0 : ℝ) : ℂ) (19 / 20)] ![leftHole, innerCircle] := fun h =>
  not_crossOnce_of_disjoint
    (disjoint_lowerCircle_axisSection (.inr (by norm_num)) (.inl (by norm_num)))
    (h.crossOnce_cb 0).1

/-- One meridian for both sides of the second handle fails. -/
theorem not_isHandleCurves_one_second :
    ¬ IsHandleCurves ![leftHole, outerSeam] ![middleSection, rightSection] ![rightHole]
      ![leftHole, outerSeam] := fun h =>
  not_disjoint_iff.2 ⟨outerLoop 1, mem_range_self _, mem_range_self _⟩ (h.disjoint_ae 1 (by decide))

/-- Two handles that are one fail. -/
theorem not_isHandleCurves_one_handle :
    ¬ IsHandleCurves ![leftHole, leftHole] ![middleSection, middleSection]
      ![lowerCircle ((-1 / 2 : ℝ) : ℂ) (19 / 100)]
      ![leftHole, lowerCircle ((-1 / 2 : ℝ) : ℂ) (11 / 50)] := fun h =>
  not_disjoint_iff.2 ⟨holeLoop 2 0 1, mem_range_self _, mem_range_self _⟩
    (h.disjoint_handles 0 1 (by decide)).1

/-- Three handles, with the upper circle round two holes and the lower circle round all on one side,
fail whatever the second meridian `P` of the middle handle is: the two and their joining curve cut
off no piece free of the other curves. -/
theorem not_isHandleCurves_middle (P : Set (standard 3)) :
    ¬ IsHandleCurves ![GenusThree.small 0, GenusThree.roundTwo true, GenusThree.roundAll false]
      GenusThree.middle ![GenusThree.small 1, GenusThree.small 2]
      ![GenusThree.small 0, P, GenusThree.roundAll true] := fun h => by
  obtain ⟨x, hx, hd⟩ := h.pants_a 1
  obtain ⟨y, hy, hy'⟩ := GenusThree.exists_mem_component_first (x := x) hx
  refine disjoint_left.1 hd hy ?_
  rcases hy' with (h | h) | h
  exacts [.inl (mem_iUnion.2 ⟨0, .inl h⟩), .inr (mem_iUnion.2 ⟨0, h⟩),
    .inl (mem_iUnion.2 ⟨2, .inr h⟩)]

/-- A middle handle with parallel meridians fails, though they are simple closed curves, disjoint,
each crossing their loop once, so that only the pieces tell it from the figure. -/
theorem not_isHandleCurves_parallel :
    IsSimpleClosedCurve (GenusThree.circle true ((-1 / 3 : ℝ) : ℂ) (31 / 50)) ∧
      CrossOnce (GenusThree.circle true ((-1 / 3 : ℝ) : ℂ) (31 / 50)) (GenusThree.middle 1) ∧
      Disjoint (GenusThree.roundTwo true) (GenusThree.circle true ((-1 / 3 : ℝ) : ℂ) (31 / 50)) ∧
      ¬ IsHandleCurves ![GenusThree.small 0, GenusThree.roundTwo true, GenusThree.roundAll false]
        GenusThree.middle ![GenusThree.small 1, GenusThree.small 2]
        ![GenusThree.small 0, GenusThree.circle true ((-1 / 3 : ℝ) : ℂ) (31 / 50),
          GenusThree.roundAll true] := by
  have hp : ∀ w : ℂ, dist w ((-1 / 3 : ℝ) : ℂ) = 31 / 50 → 0 < GenusThree.prof w := fun w hw => by
    have e := GenusThree.dist_sq w (-1 / 3)
    rw [hw] at e
    have hx := abs_le.1 (abs_le_of_sq_le_sq (by nlinarith [sq_nonneg w.im] :
      (w.re - (-1 / 3)) ^ 2 ≤ (31 / 50) ^ 2) (by norm_num))
    refine (GenusThree.prof_sign w).2 ?_ ?_ ?_ ?_ <;> nlinarith
  exact ⟨GenusThree.isSimpleClosedCurve_circle (by norm_num) hp,
    GenusThree.crossOnce_circle_axisSection (σ := 1) (by norm_num) (by norm_num) hp (by norm_num)
      (by norm_num), GenusThree.disjoint_circle (.inr (.inl (by norm_num))),
    not_isHandleCurves_middle _⟩

/-- Three handles with the sides of the last exchanged fail: neighbouring meridians of one side and
their joining curve cut off no piece free of the other curves. -/
theorem not_isHandleCurves_sides :
    ¬ IsHandleCurves ![GenusThree.small 0, GenusThree.roundTwo true, GenusThree.roundAll false]
      GenusThree.middle ![GenusThree.small 1, GenusThree.small 2]
      ![GenusThree.small 0, GenusThree.roundTwo false, GenusThree.roundAll true] :=
  not_isHandleCurves_middle _

end Surface.HandleCurvesTest

end
