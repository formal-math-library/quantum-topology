import Canon.Other.Proofs.Lemmas.Skein.Encircling.Excursion
import Canon.Other.Proofs.Lemmas.Skein.Encircling.Winding
import Mathlib.Topology.Order.Basic

/-!
# Where the paths of an excursion may run

The excursion round the last of the strands that a path winds round is a winding path, and so is
its resolved form moved clear of that strand. The homotopies from the resolved paths to these miss
each other and the other strands.
-/

noncomputable section

open Set Function Filter
open scoped Topology

namespace Canon.Skein.Encircling

open LineKink (Space)

/-- The position `m` splits the positions `In` from `Out` with room `2 κ` on either side. -/
structure IsSplit (m κ : ℝ) (In Out : Finset ℝ) : Prop where
  pos : 0 < κ
  lower : -(1 / 2) < m
  upper : m + 2 * κ < 0
  gap_in : ∀ x ∈ In, m + 2 * κ < x
  gap_out : ∀ x ∈ Out, x < m - 2 * κ
  neg : ∀ x ∈ In ∪ Out, x < 0

lemma exists_isSplit {m : ℝ} {In Out : Finset ℝ} (hm : -(1 / 2) < m) (hm0 : m < 0)
    (hi : ∀ x ∈ In, m < x) (ho : ∀ x ∈ Out, x < m) (hneg : ∀ x ∈ In ∪ Out, x < 0) :
    ∃ κ, IsSplit m κ In Out := by
  have small : ∀ g : ℝ, 0 < g → ∀ᶠ κ in 𝓝[>] (0 : ℝ), 2 * κ < g := fun g hg =>
    eventually_nhdsWithin_of_eventually_nhds
      ((continuous_const.mul continuous_id).continuousAt.eventually_lt_const (by simpa using hg))
  obtain ⟨κ, hκ, h1, h2, h3⟩ := ((eventually_mem_nhdsWithin.and ((small (-m) (neg_pos.2 hm0)).and
    (((Finset.eventually_all In).2 fun x hx => small (x - m) (sub_pos.2 (hi x hx))).and
      ((Finset.eventually_all Out).2 fun x hx => small (m - x) (sub_pos.2 (ho x hx))))))).exists
  exact ⟨κ, hκ, hm, by linarith, fun x hx => by linarith [h2 x hx],
    fun x hx => by linarith [h3 x hx], hneg⟩

lemma outCut_mem (y : ℝ) : outCut y ∈ Icc (0 : ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

lemma liftCut_mem (y : ℝ) : liftCut y ∈ Icc (0 : ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

lemma bendRadius_lt_of_outCut_lt_one {y : ℝ} (h : outCut y < 1) : bendRadius y < 1 / 8 := by
  by_contra hc
  rw [outCut, Real.smoothTransition.one_of_one_le (by linarith [not_lt.1 hc])] at h
  exact lt_irrefl _ h

lemma arcShift_one_le {y : ℝ} (h : crossTime y < 1 / 2) : arcShift 1 y ≤ 1 := by
  rcases le_or_gt (crossTime y) (-(1 / 2)) with h' | h'
  · rw [(arcs_of_le h').1]; norm_num
  · have := smoothingWidth_le_abs_add (crossTime y)
    have := abs_lt.2 ⟨h', h⟩
    rw [arcShift]; linarith [le_abs_self (crossTime y)]

lemma neg_sixteen_le_arcShift (y : ℝ) : -16 < arcShift (-1) y := by
  have h1 : -11 ≤ crossTime y := by
    rw [crossTime]; linarith [abs_le_bendRadius y, abs_nonneg y]
  have := smoothingWidth_le_abs_add (crossTime y)
  rw [arcShift]
  rcases abs_cases (crossTime y) with ⟨h, -⟩ | ⟨h, -⟩ <;> linarith

lemma eq_zero_of_half_le {y : ℝ} (h : 1 / 2 ≤ |y|) : outCut y = 1 ∧ liftCut y = 1 ∧
    1 / 2 ≤ crossTime y := by
  refine ⟨outCut_eq_one (by linarith), liftCut_eq_one (by linarith), ?_⟩
  rw [crossTime]; linarith [abs_le_bendRadius y]

lemma abs_excursion_snd_le (ν m κ y : ℝ) : |(excursion ν m κ y).2| ≤ 1 / 16 := by
  obtain ⟨h0, h1⟩ := liftCut_mem y
  show |(1 - liftCut y) * (side ν y / 16)| ≤ _
  rw [abs_mul, abs_div, abs_of_nonneg (sub_nonneg.2 h1)]
  norm_num
  nlinarith [abs_side_le ν y, abs_nonneg (side ν y)]

/-- A number that is zero or the product of a factor in `[0,1]` and one in `(-1,1)`. -/
lemma abs_cut_mul_lt {t v : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (hv : t < 1 → |v| < 1) :
    |(1 - t) * v| < 1 := by
  rcases ht.2.eq_or_lt with rfl | h
  · simp
  · rw [abs_mul, abs_of_pos (sub_pos.2 h)]
    nlinarith [hv h, abs_nonneg v, ht.1]

namespace IsSplit

variable {m κ : ℝ} {In Out : Finset ℝ} (hs : IsSplit m κ In Out) {ν : ℝ}
include hs

lemma slope_lt : κ < 1 / 4 := by linarith [hs.lower, hs.upper]

lemma excursion_fst_mem (y : ℝ) : outCut y < 1 →
    m + κ * (bendRadius y - 1 / 12) ∈ Ioo (m - 2 * κ) (m + 2 * κ) := fun h => by
  have h1 := bendRadius_lt_of_outCut_lt_one h
  have h2 : 0 ≤ bendRadius y := (abs_nonneg y).trans (abs_le_bendRadius y)
  have := hs.pos
  constructor <;> nlinarith

lemma isPath_excursion : IsPath (excursion ν m κ) where
  smooth := contDiff_excursion
  eq_zero y hy := by
    obtain ⟨h1, h2, -⟩ := eq_zero_of_half_le hy
    simp [excursion, h1, h2]
  mem_box y := by
    refine ⟨abs_cut_mul_lt (outCut_mem y) fun h => ?_,
      (abs_excursion_snd_le ν m κ y).trans_lt (by norm_num)⟩
    obtain ⟨h1, h2⟩ := hs.excursion_fst_mem y h
    have := hs.slope_lt
    rw [abs_lt]; constructor <;> linarith [hs.lower, hs.upper, hs.pos]

lemma retreat_fst_gt (y : ℝ) : m < (retreat ν m κ y).1 := by
  show m < (1 - outCut y) * (m + κ / 128 * arcShift 1 y + κ)
  have h0 := mul_nonneg (div_nonneg hs.pos.le (by norm_num : (0 : ℝ) ≤ 128))
    (arcShift_one_nonneg y)
  have h := lt_mix (outCut_mem y) (c := m) (a := m + κ / 128 * arcShift 1 y + κ) (b := 0)
    (by linarith [hs.pos]) (by linarith [hs.upper, hs.pos])
  linarith

lemma isPath_retreat : IsPath (retreat ν m κ) where
  smooth := contDiff_retreat
  eq_zero y hy := by
    obtain ⟨h1, h2, -⟩ := eq_zero_of_half_le hy
    simp [retreat, excursion, h1, h2]
  mem_box y := by
    refine ⟨abs_cut_mul_lt (outCut_mem y) fun h => ?_,
      (abs_excursion_snd_le ν m κ y).trans_lt (by norm_num)⟩
    have h0 := mul_nonneg (div_nonneg hs.pos.le (by norm_num : (0 : ℝ) ≤ 128))
      (arcShift_one_nonneg y)
    have h1 : crossTime y ≤ 6 := by
      rw [crossTime]; linarith [bendRadius_lt_of_outCut_lt_one h]
    have h2 : arcShift 1 y ≤ 7 := by
      rcases lt_or_ge (crossTime y) (1 / 2) with hc | hc
      · linarith [arcShift_one_le hc]
      · rw [(arcs_of_ge hc).1]; linarith
    have := hs.slope_lt
    have := hs.pos
    rw [abs_lt]
    constructor <;> nlinarith [hs.lower, hs.upper]

omit hs in
lemma excursion_snd_sign (hν : ν = 1 ∨ ν = -1) {y : ℝ} (hy : y ∈ Icc (-(1 / 8) : ℝ) (-(1 / 24))) :
    ν * (excursion ν m κ y).2 = -(1 / 16) ∧ ν * (excursion ν m κ (-y)).2 = 1 / 16 := by
  obtain ⟨h1, h2⟩ := hy
  have hr : bendRadius y ≤ 1 / 8 ∧ bendRadius (-y) ≤ 1 / 8 := by
    rw [bendRadius_eq_abs (le_abs.2 (.inr (by linarith))),
      bendRadius_eq_abs (le_abs.2 (.inl (by linarith))), abs_neg, abs_of_neg (by linarith)]
    exact ⟨by linarith, by linarith⟩
  simp only [excursion, liftCut_eq_zero hr.1, liftCut_eq_zero hr.2]
  rcases hν with rfl | rfl
  · rw [side_eq_neg_one (by linarith), side_eq_one (by linarith)]; norm_num
  · rw [side_eq_one (by linarith), side_eq_neg_one (by linarith)]; norm_num

omit hs in
lemma going_returning (hν : ν = 1 ∨ ν = -1) (y : ℝ) :
    (y ∈ Icc (-(1 / 8) : ℝ) (-(1 / 24)) → ν * (excursion ν m κ y).2 < 0) ∧
      (y ∈ Icc (1 / 24 : ℝ) (1 / 8) → 0 < ν * (excursion ν m κ y).2) := by
  refine ⟨fun h => by rw [(excursion_snd_sign (m := m) (κ := κ) hν h).1]; norm_num, fun h => ?_⟩
  have := (excursion_snd_sign (m := m) (κ := κ) hν (y := -y)
      ⟨by linarith [h.2], by linarith [h.1]⟩).2
  rw [neg_neg] at this
  rw [this]; norm_num

lemma isWinding_excursion (hν : ν = 1 ∨ ν = -1) :
    IsWinding ν (insert m In) Out (excursion ν m κ) where
  isPath := hs.isPath_excursion
  gt_out y x hx := by
    show x < (1 - outCut y) * _
    rcases (outCut_mem y).2.eq_or_lt with h | h
    · rw [h]; simpa using hs.neg x (Finset.mem_union_right _ hx)
    · have hg := hs.gap_out x hx
      have := lt_mix (outCut_mem y) (c := x) (hg.trans (hs.excursion_fst_mem y h).1)
        (hs.neg x (Finset.mem_union_right _ hx))
      linarith
  outer y hy x hx := by
    show x < (1 - outCut y) * _
    rw [outCut_eq_one hy]
    rcases Finset.mem_insert.1 hx with rfl | hx
    · linarith [hs.upper, hs.pos]
    · simpa using hs.neg x (Finset.mem_union_left _ hx)
  inner y hy x hx := by
    have hr : bendRadius y ≤ 1 / 20 := (bendRadius_le y).trans (by linarith)
    show (1 - outCut y) * _ < x
    rw [outCut_eq_zero (by linarith), sub_zero, one_mul]
    have : κ * (bendRadius y - 1 / 12) < 0 := mul_neg_of_pos_of_neg hs.pos (by linarith)
    rcases Finset.mem_insert.1 hx with rfl | hx
    · linarith
    · linarith [hs.gap_in x hx, hs.pos]
  going y hy _ := (going_returning (m := m) (κ := κ) hν y).1 hy
  returning y hy _ := (going_returning (m := m) (κ := κ) hν y).2 hy

lemma isWinding_retreat (hν : ν = 1 ∨ ν = -1) :
    IsWinding ν In (insert m Out) (retreat ν m κ) where
  isPath := hs.isPath_retreat
  gt_out y x hx := by
    rcases Finset.mem_insert.1 hx with rfl | hx
    · exact hs.retreat_fst_gt y
    · linarith [hs.retreat_fst_gt (ν := ν) y, hs.gap_out x hx, hs.pos]
  outer y hy x hx := by
    show x < (1 - outCut y) * _
    rw [outCut_eq_one hy]
    simpa using hs.neg x (Finset.mem_union_left _ hx)
  inner y hy x hx := by
    have hr : bendRadius y ≤ 1 / 20 := (bendRadius_le y).trans (by linarith)
    show (1 - outCut y) * _ < x
    rw [outCut_eq_zero (by linarith), (arcs_of_le (y := y) (by rw [crossTime]; linarith)).1]
    linarith [hs.gap_in x hx, hs.pos]
  going y hy _ := (going_returning (m := m) (κ := κ) hν y).1 hy
  returning y hy _ := (going_returning (m := m) (κ := κ) hν y).2 hy

/-- The bulge moves in the half strip left of the strand. -/
lemma bulge_fst_mem (y : ℝ) : (bulge ν m κ y).1 ∈ Ioc (m - κ) m := by
  show m + κ / 128 * arcShift (-1) y ∈ _
  have := neg_sixteen_le_arcShift y
  have := arcShift_neg_one_nonpos y
  have := hs.pos
  constructor <;> nlinarith

omit hs in
lemma abs_bulge_snd_lt (y : ℝ) : |(bulge ν m κ y).2| < 1 := by
  obtain ⟨s1, s2⟩ := abs_le.1 (abs_side_le ν y)
  obtain ⟨a1, a2⟩ := arcBump_mem (-1) y
  obtain ⟨b1, b2⟩ := arcBump_mem 1 y
  show |(1 + side ν y) / 2 * (1 / 16 - arcBump (-1) y) - (1 - side ν y) / 2 * arcBump 1 y| < 1
  rw [abs_lt]
  constructor <;> nlinarith

/-- The resolved excursion, on its way to the retreat, misses the bulge and the other strands. -/
lemma shortened_blend_notMem (hν : ν = 1 ∨ ν = -1) (s y : ℝ) :
    graphPt (blend s (shortened ν m κ y) (retreat ν m κ y)) y ∉
      Prod.fst '' (graphSet (bulge ν m κ) ∪ lineSet (In ∪ Out)) := by
  have ht := LineKink.smoothTransition_mem s
  set t := Real.smoothTransition s
  have hx : (blend s (shortened ν m κ y) (retreat ν m κ y)).1 =
      (1 - outCut y) * (m + κ / 128 * arcShift 1 y + t * κ) := by
    simp only [blend_apply_fst, shortened, retreat]; ring
  have hκ := hs.pos
  have ha := arcShift_one_nonneg y
  -- it stays strictly right of the bulge
  have hright : (bulge ν m κ y).1 < (1 - outCut y) * (m + κ / 128 * arcShift 1 y + t * κ) := by
    rcases lt_or_ge (crossTime y) (1 / 2) with hc | hc
    · have hr : bendRadius y ≤ 5 / 48 := by
        rw [crossTime] at hc; linarith
      rw [outCut_eq_zero hr]
      show m + κ / 128 * arcShift (-1) y < _
      nlinarith [arcShift_lt y, mul_nonneg ht.1 hκ.le]
    · rw [(shortened_bulge_of_ge hc).2]
      obtain ⟨e1, -⟩ := arcs_of_ge hc
      have := lt_mix (outCut_mem y) (c := m) (b := 0)
        (a := m + κ / 128 * arcShift 1 y + t * κ)
        (by rw [e1]; nlinarith [mul_nonneg ht.1 hκ.le]) (by linarith [hs.upper])
      linarith
  rw [image_union]
  rintro (h | h)
  · have := congrArg Prod.fst (mem_image_fst_graphSet.1 h)
    simp only [graphPt_zero, graphPt_one, hx] at this
    exact hright.ne this.symm
  obtain ⟨hmem, hz⟩ := mem_image_fst_lineSet.1 h
  simp only [graphPt_zero, graphPt_two, hx] at hmem hz
  rcases Finset.mem_union.1 hmem with hin | hout
  · -- at the other strands it has the height of the excursion
    have hcut : outCut y < 1 := by
      by_contra hc
      rw [le_antisymm (outCut_mem y).2 (not_lt.1 hc)] at hin
      exact absurd (hs.neg _ (Finset.mem_union_left _ hin)) (by simp)
    have hgap := hs.gap_in _ hin
    have hr := bendRadius_lt_of_outCut_lt_one hcut
    have hc : 1 / 2 ≤ crossTime y := by
      by_contra hc
      rw [outCut_eq_zero (by rw [crossTime] at hc; linarith)] at hgap
      nlinarith [arcShift_one_le (not_le.1 hc), mul_le_mul_of_nonneg_right ht.2 hκ.le]
    rw [blend_apply_snd, show (retreat ν m κ y).2 = (excursion ν m κ y).2 from rfl,
      (shortened_bulge_of_ge hc).1, ← add_mul, sub_add_cancel, one_mul] at hz
    have h24 : 1 / 24 ≤ |y| := by
      rw [crossTime] at hc; linarith [bendRadius_le y]
    have h8 : |y| ≤ 1 / 8 := (abs_le_bendRadius y).trans hr.le
    rcases abs_cases y with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e] at h24 h8
    · have := (going_returning (m := m) (κ := κ) hν y).2 ⟨h24, h8⟩
      rw [hz, mul_zero] at this; exact lt_irrefl _ this
    · have := (going_returning (m := m) (κ := κ) hν y).1 ⟨by linarith, by linarith⟩
      rw [hz, mul_zero] at this; exact lt_irrefl _ this
  · linarith [hs.gap_out _ hout, (hs.bulge_fst_mem (ν := ν) y).1]

/-- The bulge, on its way back to the straight strand, misses a path right of it and the other
strands. -/
lemma bulge_blend_notMem {f : ℝ → ℝ × ℝ} (hf : ∀ y, m < (f y).1) (s y : ℝ) :
    graphPt (blend s (bulge ν m κ y) (m, 0)) y ∉
      Prod.fst '' (graphSet f ∪ lineSet (In ∪ Out)) := by
  have ht := LineKink.smoothTransition_mem s
  obtain ⟨h1, h2⟩ := hs.bulge_fst_mem (ν := ν) y
  have hlo : m - 2 * κ < (blend s (bulge ν m κ y) (m, 0)).1 := by
    rw [blend_apply_fst]
    exact lt_mix ht (by linarith [hs.pos]) (by linarith [hs.pos])
  have hhi : (blend s (bulge ν m κ y) (m, 0)).1 ≤ m := by
    rw [blend_apply_fst]
    nlinarith [mul_le_mul_of_nonneg_left h2 (sub_nonneg.2 ht.2)]
  rw [image_union]
  rintro (h | h)
  · have := congrArg Prod.fst (mem_image_fst_graphSet.1 h)
    simp only [graphPt_zero, graphPt_one] at this
    linarith [hf y]
  · obtain ⟨hmem, -⟩ := mem_image_fst_lineSet.1 h
    simp only [graphPt_zero] at hmem
    rcases Finset.mem_union.1 hmem with h | h
    · linarith [hs.gap_in _ h, hs.pos]
    · linarith [hs.gap_out _ h]

lemma isPath_shortened : IsPath (shortened ν m κ) where
  smooth := contDiff_shortened
  eq_zero y hy := by
    obtain ⟨h1, h2, -⟩ := eq_zero_of_half_le hy
    simp [shortened, h1, h2]
  mem_box y := by
    refine ⟨abs_cut_mul_lt (outCut_mem y) fun h => ?_, abs_cut_mul_lt (liftCut_mem y) fun _ => ?_⟩
    · have h0 := arcShift_one_nonneg y
      have h2 : arcShift 1 y ≤ 7 := by
        rcases lt_or_ge (crossTime y) (1 / 2) with hc | hc
        · linarith [arcShift_one_le hc]
        · rw [(arcs_of_ge hc).1, crossTime]; linarith [bendRadius_lt_of_outCut_lt_one h]
      have := hs.slope_lt
      have := hs.pos
      rw [abs_lt]
      constructor <;> nlinarith [hs.lower, hs.upper]
    · obtain ⟨s1, s2⟩ := abs_le.1 (abs_side_le ν y)
      obtain ⟨a1, a2⟩ := arcBump_mem (-1) y
      obtain ⟨b1, b2⟩ := arcBump_mem 1 y
      rw [abs_lt]
      constructor <;> nlinarith

/-- The bulge in the coordinates of its strip. -/
lemma isPath_bulge : IsPath fun y => (((bulge ν m κ y).1 - m) / κ, (bulge ν m κ y).2) where
  smooth := (((contDiff_bulge.fst).sub contDiff_const).div_const _).prodMk contDiff_bulge.snd
  eq_zero y hy := by
    rw [(shortened_bulge_of_ge (eq_zero_of_half_le hy).2.2).2]
    simp
  mem_box y := by
    obtain ⟨h1, h2⟩ := hs.bulge_fst_mem (ν := ν) y
    refine ⟨?_, abs_bulge_snd_lt (m := m) (κ := κ) y⟩
    rw [abs_div, abs_of_pos hs.pos, div_lt_one hs.pos, abs_lt]
    constructor <;> linarith [hs.pos]

end IsSplit

end Canon.Skein.Encircling
