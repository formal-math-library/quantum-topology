import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Johnson.Model.Box
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Johnson.Model.Graph

/-!
# The model graph against the level

The spine is inside the handlebody, its mirror and the circles are outside, and of every arc through
a point only the rising leg meets the level, once, at height three tenths.

## Main definitions

* `Canon.JohnsonModel.crossPlace`: where the leg through a point meets the level.

## Main results

* `Canon.JohnsonModel.spaceLevel_arcPath_eq_zero`,
  `Canon.JohnsonModel.spaceLevel_couponSquare_ne_zero`
* `Canon.JohnsonModel.spaceLevel_ring_pos`
* `Canon.JohnsonModel.exists_riseTime`: across the top sheet a leg rises straight up in the drawing.
* `Canon.JohnsonModel.exists_crossTime`: a leg crosses upwards, running straight up in the drawing.
-/

noncomputable section

open Real Set Function
open scoped Manifold ContDiff Topology

namespace Canon.JohnsonModel

open HandlebodyProfile (edge edge_pos)
open StandardSurface (Space holeAbscissa)
open Skein.RibbonExamples (flatCoupon_apply)

variable (l : Layout)

/-- The depth at which a leg is at height three tenths. -/
lemma lift_three_tenths : Layout.lift (3 / 10) = √edge := by
  rw [Layout.lift, Layout.depth, ramp]
  norm_num [smoothTransition_half]
  ring

/-- The place where the leg through point `j` meets the level, moved along the row by `x`. -/
def rowPlace (j : ℕ) (x : ℝ) : Space := !₂[l.pointTrack j + x, 3 / 10, √edge]

/-- The place where the leg through point `j` meets the level. -/
def crossPlace (j : ℕ) : Space := !₂[l.pointTrack j, 3 / 10, √edge]

@[simp] lemma rowPlace_zero (j : ℕ) : rowPlace l j 0 = crossPlace l j := by
  simp [rowPlace, crossPlace]

variable {l}

/-- Over the strip of the legs through the points the top sheet is flat. -/
lemma spaceLevel_eq_of_strip {p : Space} (h0 : p 0 ∈ Icc (-2 : ℝ) 2)
    (h1 : p 1 ∈ Icc (-1 : ℝ) (3 / 2)) : spaceLevel l.genus p = p 2 ^ 2 - edge := by
  have hg : (1 : ℝ) ≤ l.genus := by exact_mod_cast Nat.one_le_iff_ne_zero.2 l.pair_lt.ne_bot
  refine spaceLevel_eq_of_far (by nlinarith [h0.1, h0.2, h1.1, h1.2]) fun i _ => ?_
  have := Layout.three_le_holeAbscissa i
  nlinarith [h1.2, sq_nonneg (p 0)]

lemma spaceLevel_pos_of_depth {p : Space} (h : p 2 = Layout.depth) : 0 < spaceLevel l.genus p :=
  spaceLevel_pos_of_edge_lt (h ▸ Layout.edge_lt_depth_sq)

/-- A rising leg is on the level at height three tenths only. -/
lemma lift_sq_eq_edge_iff {h : ℝ} : Layout.lift h ^ 2 = edge ↔ h = 3 / 10 := by
  refine ⟨fun he => ?_, fun he => by rw [he, lift_three_tenths, Real.sq_sqrt edge_pos.le]⟩
  have hl : Layout.lift h = Layout.lift (3 / 10) := by
    rw [lift_three_tenths, ← he, Real.sqrt_sq (Layout.lift_nonneg h)]
  rcases le_or_gt h (1 / 10) with h1 | h1
  · rw [Layout.lift_of_le h1] at he
    simp [edge_pos.ne] at he
  rcases le_or_gt (1 / 2) h with h2 | h2
  · rw [Layout.lift_of_ge h2] at he
    linarith [Layout.edge_lt_depth_sq]
  have hm : h ∈ Icc (1 / 10 : ℝ) (1 / 2) := ⟨h1.le, h2.le⟩
  rcases lt_trichotomy h (3 / 10) with e | e | e
  · exact absurd hl ((lift_lt_lift_iff hm (by norm_num)).2 e).ne
  · exact e
  · exact absurd hl ((lift_lt_lift_iff (by norm_num) hm).2 e).ne'

/-- The circles are outside. -/
theorem spaceLevel_ring_pos (i : Fin l.genus) (t : ℝ) :
    0 < spaceLevel l.genus (ring l i t) := by
  rcases le_or_gt |ring l i t 2| 2 with hz | hz
  · obtain ⟨h1, h2⟩ := abs_le.1 (ring_one_mem l i t)
    rcases ring_cases l i t hz with hx | hx
    · refine spaceLevel_pos_of_hole i.2 ?_
      nlinarith [(ring_zero_mem l i t).1]
    · refine spaceLevel_pos_of_rim ?_
      have : (0 : ℝ) ≤ l.genus := by positivity
      have hc : l.centre = 3 * (l.genus : ℝ) + 4 := rfl
      rw [hc] at hx
      nlinarith [sq_nonneg (ring l i t 1)]
  · refine spaceLevel_pos_of_edge_lt ?_
    nlinarith [sq_abs (ring l i t 2), edge_lt_one]

/-- The coupons are off the level. -/
theorem spaceLevel_couponSquare_ne_zero (c : Fin 4) {q : ℝ × ℝ} (hq : q ∈ Icc (0 : ℝ × ℝ) 1) :
    spaceLevel l.genus (couponSquare l c q) ≠ 0 := by
  obtain ⟨⟨h00, h01⟩, h10, h11⟩ := hq
  simp only [Prod.fst_zero, Prod.snd_zero, Prod.fst_one, Prod.snd_one] at h00 h01 h10 h11
  have hm : couponSquare l c q 2 = 0 → (c = 0 ∨ c = 2) := fun h => by
    have := Layout.depth_pos
    fin_cases c <;> simp [couponSquare, flatCoupon_apply] at h ⊢ <;> linarith
  have hz : couponSquare l c q 2 = 0 ∨ couponSquare l c q 2 = Layout.depth := by
    rcases couponSquare_mem (l := l) c (p := q) ⟨⟨h00, h01⟩, h10, h11⟩ with
      ⟨-, -, h⟩ | ⟨-, -, h⟩ | ⟨-, -, h⟩ | ⟨-, -, h⟩ <;> tauto
  rcases hz with hz | hz
  · refine (spaceLevel_neg_of_inDisc ?_ hz).ne
    have hc := Layout.three_le_holeAbscissa l.pair
    have hg : holeAbscissa l.pair + 149 / 100 ≤ 3 * (l.genus : ℝ) + 152 / 100 := by
      have : (l.pair : ℝ) + 1 ≤ l.genus := by exact_mod_cast l.pair_lt
      simp only [StandardSurface.holeAbscissa]
      linarith
    rcases hm hz with rfl | rfl <;> simp [couponSquare, flatCoupon_apply, Layout.upperBottom]
    · exact l.inDisc_of_strip (by linarith) (by linarith) ⟨by linarith, by linarith⟩ fun i _ =>
        .inl (lt_abs.2 (.inr (by linarith [Layout.three_le_holeAbscissa i])))
    · exact l.inDisc_of_strip (by linarith) (by linarith) ⟨by linarith, by linarith⟩ fun i _ =>
        .inr (lt_abs.2 (.inr (by linarith)))
  · exact (spaceLevel_pos_of_depth hz).ne'

/-- An arc meets the level only as the rising leg through a point, at its crossing place. -/
theorem spaceLevel_arcPath_eq_zero {e : Arc l} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (h : spaceLevel l.genus (arcPath l e t) = 0) :
    ∃ j : Fin l.points, e = .inr (.inr j) ∧ arcPath l e t = crossPlace l j := by
  rcases arc_cases e with ⟨i, m, he⟩ | ⟨j, rfl⟩
  · obtain ⟨X, y, hX, sX⟩ := arcPath_spot he ht
    exfalso
    cases m
    · refine (spaceLevel_neg_of_inDisc (p := arcPath l e t) ?_ ?_).ne h
      · rw [hX]; simpa [place_zero] using sX.inDisc
      · rw [hX]; simp [place_two]
    · exact (spaceLevel_pos_of_depth (by rw [hX]; simp [place_two])).ne' h
  · obtain ⟨X, y, z, hX, htop, hc⟩ := arcPath_point j ht
    refine ⟨j, rfl, ?_⟩
    rw [hX] at h ⊢
    rcases hc with ⟨hlo, hXl, hzl⟩ | ⟨-, -, hzd⟩ | ⟨-, hzd, -⟩
    · have hy : y ≤ 3 / 2 := htop.trans (Layout.pointTop_mem (l := l) j.2).2.le
      have hm := l.pointLeg_mem j.2 (h := y)
      rw [spaceLevel_eq_of_strip (by simp [hXl]; constructor <;> linarith [hm.1, hm.2])
        (by simp; constructor <;> linarith)] at h
      obtain rfl : y = 3 / 10 := lift_sq_eq_edge_iff.1 (by simpa [hzl, sub_eq_zero] using h)
      rw [hXl, hzl, lift_three_tenths, l.pointLeg_of_ge (by norm_num)]
      rfl
    · exact absurd h (spaceLevel_pos_of_depth (by simp [hzd])).ne'
    · exact absurd h (spaceLevel_pos_of_depth (by simp [hzd])).ne'

/-- The place is on the level. -/
theorem spaceLevel_rowPlace (j : Fin l.points) {x : ℝ} (hx : |x| ≤ 1) :
    spaceLevel l.genus (rowPlace l j x) = 0 := by
  obtain ⟨a, b⟩ := abs_le.1 hx
  have hm := l.pointTrack_mem j.2
  rw [spaceLevel_eq_of_strip (by simp [rowPlace]; constructor <;> linarith [hm.1, hm.2])
    (by simp [rowPlace]; norm_num)]
  simp [rowPlace, Real.sq_sqrt edge_pos.le]

/-- Across the top sheet the leg through a point rises straight up in the drawing. -/
theorem exists_riseTime (j : Fin l.points) {h : ℝ} (hh : h ∈ Ioo (1 / 10 : ℝ) (1 / 2)) :
    ∃ t ∈ Ioo (0 : ℝ) 1, arcPath l (.inr (.inr j)) t = !₂[l.pointTrack j, h, Layout.lift h] ∧
      ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ deriv (arcPath l (.inr (.inr j))) t = !₂[0, a, b] := by
  obtain ⟨hH, -⟩ := Layout.pointTop_mem (l := l) j.2
  obtain ⟨hh1, hh2⟩ := hh
  set w := 1 / (4 * ((l.points : ℝ) + 1))
  have hw : 0 < w := by positivity
  have hw4 : w ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num)
    (by linarith [(l.points.cast_nonneg : (0 : ℝ) ≤ l.points)])
  set H := l.pointTop j
  set ra := √(H - Layout.lowerTop false)
  set rb := √(H - Layout.lowerTop true)
  set r := √(H - h)
  have hr : w < r := (Real.lt_sqrt hw.le).2 (by nlinarith)
  have hra : r < ra := Real.sqrt_lt_sqrt (by linarith) (by linarith [(Layout.lowerTop_mem false).2])
  have hrb : 0 < rb := Real.sqrt_pos.2 (by linarith [(Layout.lowerTop_mem true).2])
  have hr0 : 0 < r := hw.trans hr
  have hsum : 0 < ra + rb := by linarith
  set t₀ := (ra - r) / (ra + rb)
  set p := archParam H (Layout.lowerTop false) (Layout.lowerTop true)
  have hp : ∀ t, p t = (ra + rb) * t - ra := fun t => by
    show (t - 1) * ra + t * rb = _
    ring
  have hp0 : p t₀ = -r := by
    simp only [hp, t₀]
    field_simp
    ring
  have hh0 : H - p t₀ ^ 2 = h := by
    rw [hp0, neg_sq, Real.sq_sqrt (by linarith)]; ring
  have hev : ∀ᶠ t in 𝓝 t₀, arcPath l (.inr (.inr j)) t =
      !₂[l.pointTrack j, H - p t ^ 2, Layout.lift (H - p t ^ 2)] := by
    have hc : Continuous p := by
      rw [funext hp]; fun_prop
    have h1 : ∀ᶠ t in 𝓝 t₀, p t < -w :=
      (hc.tendsto t₀).eventually_lt_const (by rw [hp0]; linarith)
    have h2 : ∀ᶠ t in 𝓝 t₀, -(3 / 10) < H - p t ^ 2 :=
      ((show Continuous fun t => H - p t ^ 2 from continuous_const.sub (hc.pow 2)).tendsto
        t₀).eventually_const_lt (by rw [hh0]; linarith)
    filter_upwards [h1, h2] with t ht ht'
    show (1 - changeover w (p t)) • (!₂[l.pointLeg j (H - p t ^ 2), H - p t ^ 2,
      Layout.lift (H - p t ^ 2)] : Space) + changeover w (p t) • _ = _
    rw [changeover_of_le hw ht.le, l.pointLeg_of_ge ht'.le]
    simp
  obtain ⟨d, hd, hdl⟩ := deriv_lift_pos (h := H - p t₀ ^ 2) (by rw [hh0]; exact ⟨hh1, hh2⟩)
  have hdh : HasDerivAt (fun t => H - p t ^ 2) (2 * r * (ra + rb)) t₀ := by
    have h1 : HasDerivAt p (ra + rb) t₀ := by
      rw [funext hp]
      simpa using ((hasDerivAt_id t₀).const_mul (ra + rb)).sub_const ra
    refine ((h1.pow 2).const_sub H).congr_deriv ?_
    simp [hp0]
  refine ⟨t₀, ⟨div_pos (by linarith) hsum, (div_lt_one hsum).2 (by linarith)⟩,
    by rw [hev.self_of_nhds, hh0],
    2 * r * (ra + rb), d * (2 * r * (ra + rb)), by positivity, by positivity, ?_⟩
  refine HasDerivAt.deriv (HasDerivAt.congr_of_eventuallyEq ?_ hev)
  rw [hasDerivAt_iff_hasFDerivAt, ← hasFDerivWithinAt_univ, hasFDerivWithinAt_piLp]
  intro i
  refine HasFDerivAt.hasFDerivWithinAt ?_
  fin_cases i
  · exact (hasFDerivAt_const (l.pointTrack j) t₀).congr_fderiv (by ext; simp)
  · exact hdh.hasFDerivAt.congr_fderiv (by ext; simp)
  · refine (hdl.comp t₀ hdh).hasFDerivAt.congr_fderiv ?_
    ext
    simp

/-- A leg crosses once, upwards and straight up in the drawing. -/
theorem exists_crossTime (j : Fin l.points) :
    ∃ t ∈ Ioo (0 : ℝ) 1, arcPath l (.inr (.inr j)) t = crossPlace l j ∧
      ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ deriv (arcPath l (.inr (.inr j))) t = !₂[0, a, b] := by
  simpa [crossPlace, lift_three_tenths] using exists_riseTime (l := l) j (h := 3 / 10) (by norm_num)

end Canon.JohnsonModel

end
