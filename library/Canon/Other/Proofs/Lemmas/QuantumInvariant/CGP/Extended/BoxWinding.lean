import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.Extended.BrokenBoxPlane
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.Modification.Winding

/-!
# Two maps that see the strand broken in the box

The box with the broken strand is straightened by a map that takes to the straight segment only
points of the curve through both coupons and the left short arc. A complex function on space
vanishes only on the loop through the two short arcs and is a positive constant off the box.

## Main definitions

* `Canon.ModifiedStrand.straighten`, `Canon.ModifiedStrand.loopEquation`

## Main results

* `Canon.ModifiedStrand.exists_of_straighten_eq`, `Canon.ModifiedStrand.exists_of_loopEquation_eq`
* `Canon.ModifiedStrand.legs_middle`, `Canon.ModifiedStrand.legs_rising`
-/

noncomputable section

open Set Filter Topology Canon.SlicedTangle
open scoped Manifold ContDiff

namespace Canon.ModifiedStrand

open ColouredTriple (boxNear)

universe u

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {κ : Type u} {P V W : κ}

/-! ### The legs -/

/-- Between the heights of the outer coupon sides the legs are the two short arcs. -/
lemma legs_middle {q : κ × E3 × E3} (hq : q ∈ legs P V W 1)
    (hz : q.2.1 2 ∈ Ioo (4 / 3 : ℝ) (8 / 3)) :
    q.2.1 2 ∈ Icc (5 / 3 : ℝ) (7 / 3) ∧
      ((q.1 = V ∧ q.2.1 0 = shortLeft (q.2.1 2)) ∨ (q.1 = W ∧ q.2.1 0 = shortRight (q.2.1 2))) := by
  rw [legs_eq_short] at hq
  rcases hq with ((⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩) | ⟨t, ht, rfl⟩) | ⟨t, ht, rfl⟩
  · simp [leg] at hz; linarith [hz.1, hu.2]
  · simp [leg] at hz; linarith [hz.2, hu.1]
  · refine ⟨?_, .inl ⟨rfl, by simp [shortLeftCurve]⟩⟩
    simp [shortLeftCurve]; constructor <;> linarith [ht.1, ht.2]
  · refine ⟨?_, .inr ⟨rfl, by simp [shortRightCurve]⟩⟩
    simp [shortRightCurve]; constructor <;> linarith [ht.1, ht.2]

/-- Every leg rises. -/
lemma legs_rising {q : κ × E3 × E3} (hq : q ∈ legs P V W 1) : 0 < q.2.2 2 := by
  have h : ∀ (k p p' : ℝ) (u : ℝ), 0 < directionOf (deriv (leg k p p') u) 2 := fun k p p' u => by
    have hd : HasDerivAt (fun t => p + (p' - p) * swell t) ((p' - p) * deriv swell u) u :=
      (((RibbonGraphExamples.contDiff_swell.differentiable (by simp) u).hasDerivAt).const_mul
        (p' - p)).const_add p
    have hl : HasDerivAt (fun t : ℝ => k + t / 3) (1 / 3 : ℝ) u := by
      simpa using ((hasDerivAt_id' u).div_const 3).const_add k
    have hz : deriv (leg k p p') u 2 = 1 / 3 := by
      rw [show deriv (leg k p p') u = _ from
        RibbonGraphExamples.deriv_vec hd (hasDerivAt_const u 0) hl]
      simp
    have hne : deriv (leg k p p') u ≠ 0 := fun e => by rw [e] at hz; simp at hz
    simp only [directionOf, PiLp.smul_apply, smul_eq_mul, hz]
    exact mul_pos (inv_pos.2 (norm_pos_iff.2 hne)) (by norm_num)
  rcases hq with ((⟨u, -, rfl⟩ | ⟨u, -, rfl⟩) | (⟨u, -, rfl⟩ | ⟨u, -, rfl⟩)) |
    (⟨u, -, rfl⟩ | ⟨u, -, rfl⟩)
  all_goals exact h _ _ _ u

/-! ### Straightening -/

/-- Away from the boundary of the box, along horizontal lines, the point of the curve through the
left short arc is moved onto the straight segment. -/
def straighten (x : E3) : E3 :=
  x + (max 0 (1 - |x 1|) * push true (x 2) * max 0 (min (x 0 / (1 - push true (x 2)))
    ((3 - x 0) / (2 + push true (x 2))))) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)

private lemma push_bounds (z : ℝ) : 0 < 1 - push true z ∧ 0 < 2 + push true z := by
  have := push_mem (sd := true) z
  have := (bulge_mem (z - 1)).2
  constructor <;> linarith [(push_mem (sd := true) z).1, (push_mem (sd := true) z).2]

lemma straighten_coord (x : E3) : straighten x 1 = x 1 ∧ straighten x 2 = x 2 := by
  simp [straighten]

lemma continuous_straighten : Continuous straighten := by
  have hd := contDiff_dent.continuous
  have hu := contDiff_bulge.continuous
  have hr : Continuous ramp :=
    (contDiff_swellStep.continuous.comp (by fun_prop)).mul
      (contDiff_swellStep.continuous.comp (by fun_prop))
  have hp : Continuous fun x : E3 => push true (x 2) := by
    unfold push
    simp only [cond_true]
    fun_prop
  unfold straighten
  exact continuous_id.add ((((continuous_const.max (by fun_prop)).mul hp).mul
    (continuous_const.max (Continuous.min ((by fun_prop : Continuous fun x : E3 => x 0).div
      (continuous_const.sub hp) fun x => (push_bounds _).1.ne')
      ((continuous_const.sub (by fun_prop : Continuous fun x : E3 => x 0)).div
        (continuous_const.add hp) fun x => (push_bounds _).2.ne')))).smul continuous_const)

lemma straighten_of_notMem {x : E3} (h : x ∉ boxNear 0) : straighten x = x := by
  obtain ⟨hp, hp'⟩ := push_bounds (x 2)
  have key : max 0 (1 - |x 1|) * push true (x 2) * max 0 (min (x 0 / (1 - push true (x 2)))
      ((3 - x 0) / (2 + push true (x 2)))) = 0 := by
    simp only [boxNear, mem_ofPred_eq, sub_zero, add_zero, neg_zero, mem_Icc, not_and_or,
      not_le] at h
    rcases h with (h | h) | (h | h) | h
    · rw [max_eq_left (min_le_of_left_le (div_nonpos_of_nonpos_of_nonneg h.le hp.le)), mul_zero]
    · rw [max_eq_left (min_le_of_right_le
        (div_nonpos_of_nonpos_of_nonneg (by linarith) hp'.le)), mul_zero]
    · rw [max_eq_left (by linarith [neg_le_abs (x 1)]), zero_mul, zero_mul]
    · rw [max_eq_left (by linarith [le_abs_self (x 1)]), zero_mul, zero_mul]
    · rw [push_of_notMem fun hz => by rcases h with h | h <;> linarith [hz.1, hz.2],
        dent_of_notMem fun hz => by rcases h with h | h <;> linarith [hz.1, hz.2]]
      simp
  rw [straighten, key, zero_smul, add_zero]

lemma straighten_of_push_eq_zero {x : E3} (h : push true (x 2) = 0) : straighten x = x := by
  simp [straighten, h]

/-- The point sent to the straight segment is the one on the curve through the left short arc. -/
private lemma straighten_shape {x : E3} (hx : x ∈ boxNear 0) :
    straighten x 0 ∈ Icc (0 : ℝ) 3 ∧
      (x 1 = 0 → straighten x 0 = 1 → x 0 = 1 - push true (x 2)) := by
  obtain ⟨⟨h0, h3⟩, ⟨hy, hy'⟩, -⟩ := hx
  simp only [neg_zero, add_zero, sub_zero] at h0 h3 hy hy'
  obtain ⟨hp, hp'⟩ := push_bounds (x 2)
  set p := push true (x 2)
  set c := max 0 (1 - |x 1|)
  have hc : c ∈ Icc (0 : ℝ) 1 := ⟨le_max_left _ _,
    max_le zero_le_one (by linarith [abs_nonneg (x 1)])⟩
  have he : straighten x 0 =
      x 0 + c * p * max 0 (min (x 0 / (1 - p)) ((3 - x 0) / (2 + p))) := by
    simp [straighten, p, c]
  rcases le_or_gt (x 0) (1 - p) with hxp | hxp
  · have hmin : min (x 0 / (1 - p)) ((3 - x 0) / (2 + p)) = x 0 / (1 - p) := min_eq_left (by
      rw [div_le_div_iff₀ hp hp']; nlinarith)
    have ht : x 0 / (1 - p) ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg h0 hp.le, (div_le_one hp).2 hxp⟩
    rw [hmin, max_eq_right ht.1] at he
    have hx0 : x 0 = x 0 / (1 - p) * (1 - p) := (div_mul_cancel₀ _ hp.ne').symm
    refine ⟨⟨by nlinarith [ht.1, ht.2, hc.1, hc.2], by nlinarith [ht.1, ht.2, hc.1, hc.2]⟩,
      fun hy0 h1 => ?_⟩
    have hc1 : c = 1 := by simp [c, hy0]
    rw [he, hc1] at h1
    nlinarith
  · have hmin : min (x 0 / (1 - p)) ((3 - x 0) / (2 + p)) = (3 - x 0) / (2 + p) := min_eq_right (by
      rw [div_le_div_iff₀ hp' hp]; nlinarith)
    have ht : (3 - x 0) / (2 + p) ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (by linarith) hp'.le, (div_le_one hp').2 (by linarith)⟩
    rw [hmin, max_eq_right ht.1] at he
    have hx0 : 3 - x 0 = (3 - x 0) / (2 + p) * (2 + p) := (div_mul_cancel₀ _ hp'.ne').symm
    refine ⟨⟨by nlinarith [ht.1, ht.2, hc.1, hc.2], by nlinarith [ht.1, ht.2, hc.1, hc.2]⟩,
      fun hy0 h1 => ?_⟩
    have hc1 : c = 1 := by simp [c, hy0]
    rw [he, hc1] at h1
    nlinarith

lemma straighten_mem {x : E3} (hx : x ∈ boxNear 0) : straighten x ∈ boxNear 0 := by
  obtain ⟨h1, h2⟩ := straighten_coord x
  refine ⟨by simpa using (straighten_shape hx).1, ?_, ?_⟩
  · rw [h1]; exact hx.2.1
  · rw [h2]; exact hx.2.2

/-- Only points of legs and coupons go to the straight segment. -/
theorem exists_of_straighten_eq (P V W : κ) {x : E3} (hx : x ∈ boxNear 0) {z : ℝ}
    (h : straighten x = !₂[1, 0, z]) :
    (∃ q ∈ legs P V W 1, q.2.1 = x) ∨ ∃ k, x ∈ box k '' Icc 0 1 := by
  obtain ⟨h1, h2⟩ := straighten_coord x
  have hy : x 1 = 0 := by rw [← h1, h]; simp
  have hx0 := (straighten_shape hx).2 hy (by rw [h]; simp)
  have hz : x 2 ∈ Icc (1 : ℝ) 3 := by simpa using hx.2.2
  have hxe : x = !₂[1 - push true (x 2), 0, x 2] := by
    ext i; fin_cases i <;> simp [hy, hx0]
  by_cases hm : x 2 ∈ Icc (5 / 3 : ℝ) (7 / 3)
  · obtain ⟨⟨q, hq, hqe⟩, -⟩ := exists_mem_legs_short P V W hm
    refine .inl ⟨q, hq, ?_⟩
    conv_rhs => rw [hxe, push_of_mem hm]
    rw [hqe]
    simp [short]
  by_cases hb : x 2 ∈ Ioo (4 / 3 : ℝ) (8 / 3)
  · right
    have hr := ramp_mem (x 2)
    have hp : push true (x 2) = 1 / 2 + ramp (x 2) / 12 := by
      rw [push, dent_of_mem ⟨hb.1.le, hb.2.le⟩, bulge_of_notMem (u := 3 * x 2 - 5)
        fun hu => hm ⟨by linarith [hu.1], by linarith [hu.2]⟩]
      simp
    obtain ⟨k, hk⟩ : ∃ k : Fin 2, 3 * (x 2 - (![1, 2] k : ℝ) - 1 / 3) ∈ Icc (0 : ℝ) 1 := by
      rcases le_or_gt (x 2) (5 / 3) with h' | h'
      · exact ⟨0, by simp; constructor <;> linarith [hb.1]⟩
      · have : 7 / 3 < x 2 := not_le.1 fun h'' => hm ⟨h'.le, h''⟩
        exact ⟨1, by simp; constructor <;> linarith [hb.2]⟩
    refine ⟨k, (2 * (x 0 - 1 / 4), 3 * (x 2 - (![1, 2] k : ℝ) - 1 / 3)),
      ⟨⟨by simp; linarith [hr.1, hr.2], hk.1⟩, ⟨by simp; linarith [hr.1, hr.2], hk.2⟩⟩, ?_⟩
    ext i; fin_cases i <;> simp [box, couponBox, hy]
  · left
    refine ⟨_, bentPoint_mem_legs P V W (z := x 2) ?_, ?_⟩
    · rcases le_or_gt (x 2) (4 / 3) with h' | h'
      · exact .inl ⟨hz.1, h'⟩
      · exact .inr ⟨not_lt.1 fun h'' => hb ⟨h', h''⟩, hz.2⟩
    · conv_rhs => rw [hxe, push_of_notMem hb]
      rfl

/-! ### The loop through the short arcs -/

/-- How deep a point lies in the region between the short arcs. -/
def depth (x : E3) : ℝ :=
  min (min (x 0 - shortLeft (x 2)) (shortRight (x 2) - x 0)) (min (x 2 - 5 / 3) (7 / 3 - x 2))

/-- A function whose zeros are the boundary, in the plane of the diagram, of the region between
the short arcs. -/
def loopEquation (x : E3) : ℂ :=
  ⟨min (|x 1| - depth x) (1 / 12), x 1 * max 0 (depth x - |x 1| + 1 / 12)⟩

lemma continuous_loopEquation : Continuous loopEquation := by
  have hu := contDiff_bulge.continuous
  have hd : Continuous depth := by
    unfold depth shortLeft shortRight
    fun_prop
  have h : loopEquation = fun x => ((min (|x 1| - depth x) (1 / 12) : ℝ) : ℂ) +
      ((x 1 * max 0 (depth x - |x 1| + 1 / 12) : ℝ) : ℂ) * Complex.I := funext fun x => by
    apply Complex.ext <;> simp [loopEquation]
  rw [h]
  fun_prop

lemma loopEquation_of_notMem {x : E3} (h : x ∉ boxNear 0) :
    loopEquation x = ((1 / 12 : ℝ) : ℂ) := by
  have hd : depth x + 1 / 12 ≤ |x 1| := by
    have hl := bulge_mem (3 * x 2 - 5)
    have := abs_nonneg (x 1)
    simp only [boxNear, mem_ofPred_eq, sub_zero, add_zero, neg_zero, mem_Icc, not_and_or,
      not_le] at h
    have e1 : depth x ≤ x 0 - shortLeft (x 2) := (min_le_left _ _).trans (min_le_left _ _)
    have e2 : depth x ≤ shortRight (x 2) - x 0 := (min_le_left _ _).trans (min_le_right _ _)
    have e3 : depth x ≤ x 2 - 5 / 3 := (min_le_right _ _).trans (min_le_left _ _)
    have e4 : depth x ≤ 7 / 3 - x 2 := (min_le_right _ _).trans (min_le_right _ _)
    simp only [shortLeft, shortRight] at e1 e2
    rcases h with (h | h) | (h | h) | (h | h) <;>
      linarith [hl.1, hl.2, neg_le_abs (x 1), le_abs_self (x 1)]
  apply Complex.ext <;> simp only [loopEquation, Complex.ofReal_re, Complex.ofReal_im]
  · exact min_eq_right (by linarith)
  · rw [max_eq_left (by linarith), mul_zero]

/-- The zeros lie on the short arcs and the coupons. -/
theorem exists_of_loopEquation_eq (P V W : κ) {x : E3} (h : loopEquation x = 0) :
    (∃ q ∈ legs P V W 1, q.2.1 = x) ∨ ∃ k, x ∈ box k '' Icc 0 1 := by
  have hre : min (|x 1| - depth x) (1 / 12) = 0 := congrArg Complex.re h
  have him : x 1 * max 0 (depth x - |x 1| + 1 / 12) = 0 := congrArg Complex.im h
  have hd : depth x = |x 1| := by
    rcases min_choice (|x 1| - depth x) (1 / 12) with e | e <;> rw [e] at hre <;> linarith
  have hy : x 1 = 0 := by
    rcases mul_eq_zero.1 him with e | e
    · exact e
    · rw [hd, sub_self, zero_add, max_eq_right (by norm_num)] at e
      norm_num at e
  rw [hy, abs_zero] at hd
  have e1 : 0 ≤ x 0 - shortLeft (x 2) := hd ▸ (min_le_left _ _).trans (min_le_left _ _)
  have e2 : 0 ≤ shortRight (x 2) - x 0 := hd ▸ (min_le_left _ _).trans (min_le_right _ _)
  have e3 : 0 ≤ x 2 - 5 / 3 := hd ▸ (min_le_right _ _).trans (min_le_left _ _)
  have e4 : 0 ≤ 7 / 3 - x 2 := hd ▸ (min_le_right _ _).trans (min_le_right _ _)
  have hm : x 2 ∈ Icc (5 / 3 : ℝ) (7 / 3) := ⟨by linarith, by linarith⟩
  have hside : ∀ k : Fin 2, 3 * (x 2 - (![1, 2] k : ℝ) - 1 / 3) ∈ Icc (0 : ℝ) 1 →
      bulge (3 * x 2 - 5) = 0 → x ∈ box k '' Icc 0 1 := fun k hk hb => by
    rw [shortLeft, hb] at e1
    rw [shortRight, hb] at e2
    refine ⟨(2 * (x 0 - 1 / 4), 3 * (x 2 - (![1, 2] k : ℝ) - 1 / 3)),
      ⟨⟨by simp; linarith, hk.1⟩, ⟨by simp; linarith, hk.2⟩⟩, ?_⟩
    ext i; fin_cases i <;> simp [box, couponBox, hy]
  obtain ⟨⟨q, hq, hqe⟩, ⟨q', hq', hqe'⟩⟩ := exists_mem_legs_short P V W hm
  rcases min_choice (min (x 0 - shortLeft (x 2)) (shortRight (x 2) - x 0))
    (min (x 2 - 5 / 3) (7 / 3 - x 2)) with e | e <;> rw [depth, e] at hd
  · left
    rcases min_choice (x 0 - shortLeft (x 2)) (shortRight (x 2) - x 0) with e | e <;>
      rw [e] at hd
    · exact ⟨q, hq, hqe.trans (by ext i; fin_cases i <;> simp [hy]; linarith)⟩
    · exact ⟨q', hq', hqe'.trans (by ext i; fin_cases i <;> simp [hy]; linarith)⟩
  · right
    rcases min_choice (x 2 - 5 / 3) (7 / 3 - x 2) with e | e <;> rw [e] at hd
    · exact ⟨0, hside 0 (by simp; constructor <;> linarith)
        (bulge_of_notMem fun hu => by linarith [hu.1])⟩
    · exact ⟨1, hside 1 (by simp; constructor <;> linarith)
        (bulge_of_notMem fun hu => by linarith [hu.2])⟩

end Canon.ModifiedStrand

end
