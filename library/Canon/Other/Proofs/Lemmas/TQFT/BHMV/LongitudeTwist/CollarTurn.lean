import Canon.Other.Proofs.Lemmas.TQFT.BHMV.LongitudeTwist.SlitTurn
import Canon.Other.Proofs.Lemmas.TQFT.StandardCollar.TopFace

/-!
# The turn above a slit is the twist in the top of the collar

Over the annulus about a hole the collar of the standard handlebody is vertical, so near the
boundary the turn above a slit of the upper half of the annulus is the collar of the twist of the
surface on the upper sheet.

## Main results

* `Canon.StandardCollar.slitTurn_collar`: the turn of a point near the boundary.
-/

noncomputable section

open Set Filter
open scoped Manifold ContDiff

namespace Canon.StandardCollar

open HandlebodyProfile RegularFunction
open StandardSurface (sqDist innerRadius outerRadius centreBetween turn plane lift InRegion
  twistMap incl_lift lift_plane twistMap_eq_self sqDist_turn)
open BHMVPlanar (slitTurn slitCompl)

variable {g k : ℕ}

/-- The closed annulus about a hole lies over the flat part of the profile. -/
theorem half_lt_factor_of_annulus (hk : k < g) {w : ℝ × ℝ}
    (h1 : innerRadius k (k + 1) ^ 2 ≤ sqDist k (k + 1) w)
    (h2 : sqDist k (k + 1) w ≤ outerRadius k (k + 1) ^ 2) {q : EuclideanSpace ℝ (Fin 3)}
    (h0 : q 0 = w.1) (h3 : q 1 = w.2) (l : Option (Fin g)) : 1 / 2 < factor g l q := by
  have hk' : (k : ℝ) + 1 ≤ g := mod_cast hk
  simp only [innerRadius, outerRadius, sqDist, centreBetween, Nat.cast_add, Nat.cast_one] at h1 h2
  ring_nf at h1 h2
  have hu : |w.1 - 3 * ((k : ℝ) + 1)| ≤ 7 / 4 := abs_le_of_sq_le_sq (by nlinarith) (by norm_num)
  obtain ⟨hu1, hu2⟩ := abs_le.1 hu
  rcases l with _ | l
  · simp only [factor, h0, h3]
    nlinarith
  · simp only [factor, h0, h3]
    rcases lt_trichotomy (l : ℕ) k with hl | hl | hl
    · have : ((l : ℕ) : ℝ) + 1 ≤ k := mod_cast hl
      nlinarith
    · rw [hl]; nlinarith
    · have : (k : ℝ) + 1 ≤ (l : ℕ) := mod_cast hl
      nlinarith

/-- The height of the collar of the top face. -/
def topHeight (g : ℕ) (t : openUnitInterval) : ℝ :=
  1 / 2 + √(edge - level g * (1 - t)) / (2 * √edge)

/-- Near the boundary the top of the collar is above any height below one. -/
theorem exists_lt_topHeight (g : ℕ) {h : ℝ} (h0 : 0 < h) (h1 : h < 1) :
    ∃ t : openUnitInterval, ∀ s, t < s → h < topHeight g s := by
  have hL := (level_spec g).1
  have he := edge_pos
  have hq : 0 < 1 - (2 * h - 1) ^ 2 := by nlinarith
  refine ⟨⟨max (1 / 2) (1 - edge * (1 - (2 * h - 1) ^ 2) / level g),
    lt_max_of_lt_left (by norm_num), max_lt (by norm_num)
      (by linarith [div_pos (mul_pos he hq) hL])⟩,
    fun s hs => ?_⟩
  have hs' : 1 - edge * (1 - (2 * h - 1) ^ 2) / level g < s :=
    lt_of_le_of_lt (le_max_right _ _) hs
  rw [sub_lt_comm, lt_div_iff₀ hL] at hs'
  have hr : (2 * h - 1) ^ 2 * edge < edge - level g * (1 - s) := by nlinarith
  have h2 : |(2 * h - 1) * √edge| < √(edge - level g * (1 - s)) := by
    rw [← Real.sqrt_sq_eq_abs, mul_pow, Real.sq_sqrt he.le]
    exact Real.sqrt_lt_sqrt (by positivity) hr
  have h3 : 2 * h - 1 < √(edge - level g * (1 - s)) / √edge :=
    (lt_div_iff₀ (Real.sqrt_pos.2 he)).2 ((le_abs_self _).trans_lt h2)
  rw [topHeight, ← div_div, div_right_comm]
  linarith

/-- The lift of a point of the annulus is flat on the top face. -/
theorem incl_lift_annulus (hk : k < g) {w : ℝ × ℝ}
    (h1 : innerRadius k (k + 1) ^ 2 ≤ sqDist k (k + 1) w)
    (h2 : sqDist k (k + 1) w ≤ outerRadius k (k + 1) ^ 2) :
    incl (lift g true w) = !₂[w.1, w.2, √edge] := by
  have hf : ∀ l, 1 / 2 < factor g l !₂[w.1, w.2, 0] :=
    half_lt_factor_of_annulus hk h1 h2 (by simp) (by simp)
  rw [incl_lift true fun l => (one_half_pos.trans (hf l)).le, profile_eq_edge fun l => (hf l).le]
  simp [StandardSurface.sign]

/-- A point of the collar in the upper half over the annulus comes from the top face. -/
theorem collar_eq_of_annulus (hk : k < g) (x : Surface g) (s : openUnitInterval)
    (h1 : innerRadius k (k + 1) ^ 2 ≤
      sqDist k (k + 1) ((collar g (x, s)).1 0, (collar g (x, s)).1 1))
    (h2 : sqDist k (k + 1) ((collar g (x, s)).1 0, (collar g (x, s)).1 1) ≤
      outerRadius k (k + 1) ^ 2) (hz : 1 / 2 ≤ (collar g (x, s)).1 2) :
    (collar g (x, s)).1 2 = topHeight g s ∧
      x = lift g true ((collar g (x, s)).1 0, (collar g (x, s)).1 1) := by
  set q := (collar g (x, s)).1 with hq
  have hp : profile g q = edge :=
    profile_eq_edge fun l => (half_lt_factor_of_annulus hk h1 h2 rfl rfl l).le
  have hr := rounded_unsqueeze_collar g (x, s)
  rw [← hq, rounded, profile_unsqueeze, hp] at hr
  simp only [unsqueeze, hp, Matrix.cons_val, mul_pow, Real.sq_sqrt edge_pos.le] at hr
  have hz' : q 2 = topHeight g s := by
    have e : √(edge - level g * (1 - s)) = (2 * q 2 - 1) * √edge := by
      rw [← Real.sqrt_sq (mul_nonneg (show 0 ≤ 2 * q 2 - 1 by linarith) (Real.sqrt_nonneg edge)),
        mul_pow, Real.sq_sqrt edge_pos.le]
      congr 1
      linarith
    rw [topHeight, e, mul_div_mul_right _ _ (Real.sqrt_pos.2 edge_pos).ne']
    ring
  refine ⟨hz', ?_⟩
  set a := lift g true (q 0, q 1)
  have ha : incl a = !₂[q 0, q 1, √edge] := incl_lift_annulus hk h1 h2
  have e : collar g (a, s) = collar g (x, s) := Subtype.ext <| by
    rw [collar_top (half_lt_factor_of_annulus hk h1 h2 (by simp [ha]) (by simp [ha]))
      (by simp [ha]), ← hq, ha]
    ext i
    fin_cases i <;> simp [hz', topHeight]
  exact (congrArg Prod.fst (injective_collar g e)).symm

/-- Points near the boundary miss the slit. -/
theorem collar_mem_slitCompl (hk : k < g) {h : ℝ} (hh : 1 / 2 ≤ h) (x : Surface g)
    {s : openUnitInterval} (hs : h < topHeight g s) :
    (collar g (x, s)).1 ∈ slitCompl k h := by
  by_contra hc
  change ¬(_ ∨ _ ∨ _) at hc
  simp only [not_or, not_lt, not_not] at hc
  obtain ⟨hz, h1, h2⟩ := hc
  linarith [(collar_eq_of_annulus hk x s h1 h2 (hz ▸ hh)).1]

/-- Near the boundary the turn above a slit of the upper half is the collar of the twist. -/
theorem slitTurn_collar (hk : k < g) (n : ℤ) {h : ℝ} (hh : 1 / 2 ≤ h) (x : Surface g)
    {s : openUnitInterval} (hs : h < topHeight g s) :
    slitTurn k h n (collar g (x, s)).1 = (collar g (twistMap g k (k + 1) n x, s)).1 := by
  set q := (collar g (x, s)).1 with hq
  by_cases hc : h < q 2 ∧ innerRadius k (k + 1) ^ 2 < sqDist k (k + 1) (q 0, q 1) ∧
      sqDist k (k + 1) (q 0, q 1) < outerRadius k (k + 1) ^ 2
  · obtain ⟨hz, h1, h2⟩ := hc
    obtain ⟨hz', hx⟩ := collar_eq_of_annulus hk x s h1.le h2.le (by rw [← hq]; linarith)
    rw [← hq] at hx hz'
    set w := turn k (k + 1) n (q 0, q 1) with hw
    have hx2 : 0 < incl x 2 := by
      rw [hx, incl_lift_annulus hk h1.le h2.le]
      simpa using Real.sqrt_pos.2 edge_pos
    have hpl : plane x = (q 0, q 1) := by
      rw [plane, hx, incl_lift_annulus hk h1.le h2.le]
      simp
    have ha := incl_lift_annulus (g := g) hk (w := w) (by rw [sqDist_turn]; exact h1.le)
      (by rw [sqDist_turn]; exact h2.le)
    rw [slitTurn, if_pos hz, twistMap, if_pos hx2, hpl, ← hw,
      collar_top (half_lt_factor_of_annulus hk (w := w) (by rw [sqDist_turn]; exact h1.le)
        (by rw [sqDist_turn]; exact h2.le) (by simp [ha]) (by simp [ha])) (by simp [ha]),
      ha]
    ext i
    fin_cases i <;> simp [hz', topHeight]
  · have hq' : slitTurn k h n q = q := by
      by_cases hz : h < q 2
      · refine BHMVPlanar.slitTurn_eq_self ?_
        by_contra hn
        simp only [not_or, not_le] at hn
        exact hc ⟨hz, hn⟩
      · exact BHMVPlanar.slitTurn_of_le (not_lt.1 hz)
    rw [hq', twistMap_eq_self k.lt_succ_self n]
    by_contra hn
    simp only [not_or, not_le] at hn
    obtain ⟨hx2, h1, h2⟩ := hn
    have hf := half_lt_factor_of_annulus hk h1.le h2.le (q := incl x) rfl rfl
    have hxz : incl x 2 = √edge := by
      rw [← profile_eq_edge fun l => (hf l).le, ← StandardSurface.sq_height x,
        Real.sqrt_sq hx2.le]
    have e := collar_top hf hxz s
    rw [← hq] at e
    exact hc ⟨by rw [e]; simpa [topHeight] using hs, by rw [e]; simpa [plane] using h1,
      by rw [e]; simpa [plane] using h2⟩

end Canon.StandardCollar

end
