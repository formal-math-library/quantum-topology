/-
The part of a level set beside no triangle, carried to other heights and drops.
-/
import Canon.Trisection.Proofs.ChainMail.Ranking

/-!
# The part of a level set beside no triangle at other heights and drops

Multiplying the differences above the third greatest coordinate, between the third and the fourth
and below the fourth by three positive factors keeps the order of the coordinates and the simplex
of a point, and multiplies the height and the drop.  So the part of a level set of the height where
the drop is bounded does not depend on the two bounds, and neither do its rims at the triangles
and their meridional angles.

## Main definitions

* `HandleCalculus.ChainMail.regap`: the coordinates with the differences multiplied;
* `HandleCalculus.ChainMail.rescale`: the carried point of the part;
* `HandleCalculus.ChainMail.gapMap`: the carried point beside the barycentres.

## Main results

* `HandleCalculus.ChainMail.bijOn_gapMap`, `continuousOn_gapMap`;
* `HandleCalculus.ChainMail.gapMap_eq_zero_iff`, `gapMap_le_gapMap_iff`;
* `HandleCalculus.ChainMail.rim_gapMap_iff`, `triangleVector_gapMap`.
-/

open Set Function Topology
open Canon.CraneYetter (ranked height drop level corner triangleVector continuous_ranked
  continuous_drop exists_ranking ranked_eq_of_ranking le_ranked_iff ranked_le_iff drop_nonneg
  level_pos corner_pos three_mul_corner_add_level_lt_one triangleVector_smul_add)

noncomputable section

namespace HandleCalculus.ChainMail

variable {ι : Type*} [Fintype ι]

/-- The coordinates with the differences below the fourth greatest, between this and the third
and above the third multiplied by `ν`, `μ` and `η`. -/
def regap (ν μ η : ℝ) (x : ι → ℝ) (i : ι) : ℝ :=
  ν * min (x i) (ranked 3 x) + μ * max (min (x i) (ranked 2 x) - ranked 3 x) 0 +
    η * max (x i - ranked 2 x) 0

/-- The factor below the fourth coordinate keeping the sum one. -/
def lowFactor (h d h' d' : ℝ) (x : ι → ℝ) : ℝ :=
  (1 - h' - 3 * (d' / d * drop x)) / (1 - h - 3 * drop x)

/-- A point of height `h` and drop at most `d` carried to height `h'` and drop at most `d'`. -/
def rescale (h d h' d' : ℝ) (x : ι → ℝ) : ι → ℝ :=
  regap (lowFactor h d h' d' x) (d' / d) (h' / h) x

variable {ν μ η : ℝ} {x : ι → ℝ}

/-- The factors do not change the order. -/
theorem regap_le_regap (hν : 0 ≤ ν) (hμ : 0 ≤ μ) (hη : 0 ≤ η) {i j : ι} (hij : x i ≤ x j) :
    regap ν μ η x i ≤ regap ν μ η x j := by
  unfold regap
  gcongr

/-- The new coordinates are ranked as the old ones. -/
theorem ranked_regap (hι : 4 ≤ Fintype.card ι) (hν : 0 ≤ ν) (hμ : 0 ≤ μ) (hη : 0 ≤ η) :
    ranked 3 (regap ν μ η x) = ν * ranked 3 x ∧
      ranked 2 (regap ν μ η x) = ν * ranked 3 x + μ * drop x ∧
      height (regap ν μ η x) = η * height x ∧ drop (regap ν μ η x) = μ * drop x := by
  obtain ⟨p, hp, hanti, htop, hr⟩ := exists_ranking x hι
  have hq := fun j => ranked_eq_of_ranking (x := regap ν μ η x) hp
    (fun i k hik => regap_le_regap hν hμ hη (hanti hik))
    (fun u hu i => regap_le_regap hν hμ hη (htop u hu i)) j
  have e0 : ranked 0 x = x (p 0) := hr 0
  have e1 : ranked 1 x = x (p 1) := hr 1
  have e2 : ranked 2 x = x (p 2) := hr 2
  have e3 : ranked 3 x = x (p 3) := hr 3
  have f0 : ranked 0 (regap ν μ η x) = regap ν μ η x (p 0) := hq 0
  have f1 : ranked 1 (regap ν μ η x) = regap ν μ η x (p 1) := hq 1
  have f2 : ranked 2 (regap ν μ η x) = regap ν μ η x (p 2) := hq 2
  have f3 : ranked 3 (regap ν μ η x) = regap ν μ η x (p 3) := hq 3
  have h10 : x (p 1) ≤ x (p 0) := hanti (by decide)
  have h21 : x (p 2) ≤ x (p 1) := hanti (by decide)
  have h32 : x (p 3) ≤ x (p 2) := hanti (by decide)
  have g : ∀ t, x (p 2) ≤ x t →
      regap ν μ η x t = ν * x (p 3) + μ * (x (p 2) - x (p 3)) + η * (x t - x (p 2)) := fun t ht => by
    rw [regap, e2, e3, min_eq_right (h32.trans ht), min_eq_right ht,
      max_eq_left (sub_nonneg.2 h32), max_eq_left (sub_nonneg.2 ht)]
  have g3 : regap ν μ η x (p 3) = ν * x (p 3) := by
    rw [regap, e2, e3, min_self, min_eq_left h32, sub_self, max_self,
      max_eq_right (sub_nonpos.2 h32)]
    ring
  simp only [height, drop, f0, f1, f2, f3, e0, e1, e2, e3, g3, g _ le_rfl, g _ h21,
    g _ (h21.trans h10)]
  refine ⟨trivial, ?_, ?_, ?_⟩ <;> ring

/-- Multiplying by factors and by their inverses changes nothing. -/
theorem regap_regap (hι : 4 ≤ Fintype.card ι) (hν : 0 < ν) (hμ : 0 < μ) (hη : 0 < η) :
    regap ν⁻¹ μ⁻¹ η⁻¹ (regap ν μ η x) = x := by
  obtain ⟨e3, e2, -, -⟩ := ranked_regap (x := x) hι hν.le hμ.le hη.le
  have hd : drop x = ranked 2 x - ranked 3 x := rfl
  have h32 : ranked 3 x ≤ ranked 2 x := by linarith [drop_nonneg hι x]
  funext i
  rw [regap, e3, e2, hd]
  rcases le_total (x i) (ranked 3 x) with h | h
  · have hy : regap ν μ η x i = ν * x i := by
      rw [regap, min_eq_left h, min_eq_left (h.trans h32), max_eq_right (sub_nonpos.2 h),
        max_eq_right (sub_nonpos.2 (h.trans h32))]
      ring
    have h1 : ν * x i ≤ ν * ranked 3 x := mul_le_mul_of_nonneg_left h hν.le
    have h2 : ν * x i ≤ ν * ranked 3 x + μ * (ranked 2 x - ranked 3 x) := by
      nlinarith [mul_nonneg hμ.le (sub_nonneg.2 h32)]
    rw [hy, min_eq_left h1, min_eq_left h2, max_eq_right (sub_nonpos.2 h1),
      max_eq_right (sub_nonpos.2 h2)]
    field_simp
    ring
  rcases le_total (x i) (ranked 2 x) with h' | h'
  · have hy : regap ν μ η x i = ν * ranked 3 x + μ * (x i - ranked 3 x) := by
      rw [regap, min_eq_right h, min_eq_left h', max_eq_left (sub_nonneg.2 h),
        max_eq_right (sub_nonpos.2 h')]
      ring
    have h1 : ν * ranked 3 x ≤ regap ν μ η x i := by
      rw [hy]; nlinarith [mul_nonneg hμ.le (sub_nonneg.2 h)]
    have h2 : regap ν μ η x i ≤ ν * ranked 3 x + μ * (ranked 2 x - ranked 3 x) := by
      rw [hy]; nlinarith [mul_le_mul_of_nonneg_left h' hμ.le]
    rw [min_eq_right h1, min_eq_left h2, max_eq_left (sub_nonneg.2 h1),
      max_eq_right (sub_nonpos.2 h2), hy]
    field_simp
    ring
  · have hy : regap ν μ η x i =
        ν * ranked 3 x + μ * (ranked 2 x - ranked 3 x) + η * (x i - ranked 2 x) := by
      rw [regap, min_eq_right h, min_eq_right h', max_eq_left (sub_nonneg.2 h32),
        max_eq_left (sub_nonneg.2 h')]
    have h1 : ν * ranked 3 x ≤ ν * ranked 3 x + μ * (ranked 2 x - ranked 3 x) := by
      nlinarith [mul_nonneg hμ.le (sub_nonneg.2 h32)]
    have h2 : ν * ranked 3 x + μ * (ranked 2 x - ranked 3 x) ≤ regap ν μ η x i := by
      rw [hy]; nlinarith [mul_nonneg hη.le (sub_nonneg.2 h')]
    rw [min_eq_right (h1.trans h2), min_eq_right h2, max_eq_left (sub_nonneg.2 h1),
      max_eq_left (sub_nonneg.2 h2), hy]
    field_simp
    ring

/-- The parts below, between and above add up. -/
theorem sum_min_ranked (hι : 4 ≤ Fintype.card ι) (x : ι → ℝ) :
    ∑ i, min (x i) (ranked 3 x) = ∑ i, x i - height x - 3 * drop x := by
  classical
  obtain ⟨p, hp, hanti, htop, hr⟩ := exists_ranking x hι
  have e0 : ranked 0 x = x (p 0) := hr 0
  have e1 : ranked 1 x = x (p 1) := hr 1
  have e2 : ranked 2 x = x (p 2) := hr 2
  have e3 : ranked 3 x = x (p 3) := hr 3
  have hout : ∀ u, u ∉ Finset.univ.image p → x u - min (x u) (ranked 3 x) = 0 := fun u hu => by
    rw [min_eq_left (e3 ▸ htop u (fun ⟨j, hj⟩ =>
      hu (hj ▸ Finset.mem_image_of_mem p (Finset.mem_univ j))) 3), sub_self]
  have hin : ∀ j, x (p j) - min (x (p j)) (ranked 3 x) = x (p j) - x (p 3) := fun j => by
    rw [e3, min_eq_right (show x (p 3) ≤ x (p j) from hanti (Fin.le_last j))]
  have key : ∑ i, (x i - min (x i) (ranked 3 x)) = height x + 3 * drop x := by
    rw [← Finset.sum_subset (Finset.subset_univ _) fun u _ hu => hout u hu,
      Finset.sum_image fun _ _ _ _ h => hp h, Fin.sum_univ_four, hin, hin, hin, hin, height, drop,
      e0, e1, e2, e3]
    ring
  rw [Finset.sum_sub_distrib] at key
  linarith

section Simplex

variable {h d h' d' : ℝ} (hι : 4 ≤ Fintype.card ι) (hh : 0 < h) (hd : 0 < d)
  (hhd : h + 3 * d < 1) (hh' : 0 < h') (hd' : 0 < d') (hhd' : h' + 3 * d' < 1)

include hd hhd hd' hhd' in
/-- On the part the factor below is positive. -/
theorem lowFactor_pos (hdx : drop x ≤ d) : 0 < lowFactor h d h' d' x := by
  have h1 : d' / d * drop x ≤ d' := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hd]
    exact mul_le_mul_of_nonneg_left hdx hd'.le
  exact div_pos (by linarith) (by linarith)

include hι hh hd hhd hh' hd' hhd' in
/-- **The carried point.** It has height `h'`, drop at most `d'` and the same places of zeros. -/
theorem rescale_spec (hx : x ∈ stdSimplex ℝ ι) (hxh : height x = h) (hdx : drop x ≤ d) :
    rescale h d h' d' x ∈ stdSimplex ℝ ι ∧ height (rescale h d h' d' x) = h' ∧
      drop (rescale h d h' d' x) = d' / d * drop x ∧ drop (rescale h d h' d' x) ≤ d' ∧
      ∀ v, rescale h d h' d' x v = 0 ↔ x v = 0 := by
  have hν := lowFactor_pos (h := h) (h' := h') hd hhd hd' hhd' hdx
  have hμ : 0 < d' / d := div_pos hd' hd
  have hη : 0 < h' / h := div_pos hh' hh
  obtain ⟨e3, -, eh, ed⟩ := ranked_regap (x := x) hι hν.le hμ.le hη.le
  have h32 : ranked 3 x ≤ ranked 2 x := by
    have := drop_nonneg hι x
    rw [drop] at this
    linarith
  have h4 : 0 < ranked 3 x := by
    by_contra h4
    have := Finset.sum_nonpos fun i (_ : i ∈ (Finset.univ : Finset ι)) =>
      (min_le_right (x i) (ranked 3 x)).trans (not_lt.1 h4)
    rw [sum_min_ranked hι, hx.2, hxh] at this
    linarith
  have hzero : ∀ v, rescale h d h' d' x v = 0 ↔ x v = 0 := fun v => by
    refine ⟨fun hv => ?_, fun hv => ?_⟩
    · by_contra hne
      have hpos : 0 < x v := lt_of_le_of_ne (hx.1 v) (Ne.symm hne)
      rw [rescale, regap] at hv
      linarith [mul_pos hν (lt_min hpos h4), mul_nonneg hμ.le (le_max_right
        (min (x v) (ranked 2 x) - ranked 3 x) 0), mul_nonneg hη.le
        (le_max_right (x v - ranked 2 x) 0)]
    · rw [rescale, regap, hv, min_eq_left h4.le, min_eq_left (h4.le.trans h32),
        max_eq_right (by linarith), max_eq_right (by linarith)]
      ring
  have hsum : ∑ v, rescale h d h' d' x v = 1 := by
    have hs := sum_min_ranked hι (rescale h d h' d' x)
    rw [rescale] at hs ⊢
    have hlow : ∀ v, min (regap (lowFactor h d h' d' x) (d' / d) (h' / h) x v)
        (ranked 3 (regap (lowFactor h d h' d' x) (d' / d) (h' / h) x)) =
          lowFactor h d h' d' x * min (x v) (ranked 3 x) := fun v => by
      rw [e3]
      rcases le_total (x v) (ranked 3 x) with hv | hv
      · rw [regap, min_eq_left hv, min_eq_left (hv.trans h32), max_eq_right (sub_nonpos.2 hv),
          max_eq_right (sub_nonpos.2 (hv.trans h32))]
        simpa using mul_le_mul_of_nonneg_left hv hν.le
      · rw [min_eq_right hv, min_eq_right]
        rw [regap, min_eq_right hv]
        linarith [mul_nonneg hμ.le (le_max_right (min (x v) (ranked 2 x) - ranked 3 x) 0),
          mul_nonneg hη.le (le_max_right (x v - ranked 2 x) 0)]
    rw [Finset.sum_congr rfl fun v _ => hlow v, ← Finset.mul_sum, sum_min_ranked hι,
      hx.2, eh, ed, hxh, div_mul_cancel₀ h' hh.ne', lowFactor,
      div_mul_cancel₀ _ (by linarith : (1 : ℝ) - h - 3 * drop x ≠ 0)] at hs
    rw [lowFactor]
    linarith
  refine ⟨⟨fun v => ?_, hsum⟩, ?_, ed, ?_, hzero⟩
  · rw [rescale, regap]
    have := mul_nonneg hν.le (le_min (hx.1 v) h4.le)
    positivity
  · rw [rescale, eh, hxh, div_mul_cancel₀ h' hh.ne']
  · rw [rescale, ed, div_mul_eq_mul_div, div_le_iff₀ hd]
    exact mul_le_mul_of_nonneg_left hdx hd'.le

include hι hh hd hhd hh' hd' hhd' in
/-- Carrying back gives the point. -/
theorem rescale_rescale (hdx : drop x ≤ d) :
    rescale h' d' h d (rescale h d h' d' x) = x := by
  have hν := lowFactor_pos (h := h) (h' := h') hd hhd hd' hhd' hdx
  have hμ : 0 < d' / d := div_pos hd' hd
  have hη : 0 < h' / h := div_pos hh' hh
  obtain ⟨-, -, -, ed⟩ := ranked_regap (x := x) hι hν.le hμ.le hη.le
  have e1 : lowFactor h' d' h d (rescale h d h' d' x) = (lowFactor h d h' d' x)⁻¹ := by
    rw [lowFactor, rescale, ed, lowFactor, inv_div,
      show d / d' * (d' / d * drop x) = drop x by field_simp]
  rw [rescale, e1, ← inv_div d', ← inv_div h']
  exact regap_regap hι hν hμ hη

include hhd in
/-- The carried point depends continuously on the point. -/
theorem continuousOn_rescale :
    ContinuousOn (rescale h d h' d' : (ι → ℝ) → ι → ℝ) {x | drop x ≤ d} := by
  have hc : ContinuousOn (lowFactor h d h' d' : (ι → ℝ) → ℝ) {x | drop x ≤ d} :=
    ContinuousOn.div (by have := (continuous_drop : Continuous (drop : (ι → ℝ) → ℝ)); fun_prop)
      (by have := (continuous_drop : Continuous (drop : (ι → ℝ) → ℝ)); fun_prop)
      fun x (hx : drop x ≤ d) => by linarith
  have h2 := (continuous_ranked 2 : Continuous (ranked 2 : (ι → ℝ) → ℝ))
  have h3 := (continuous_ranked 3 : Continuous (ranked 3 : (ι → ℝ) → ℝ))
  refine continuousOn_pi.2 fun v => ?_
  simp only [rescale, regap]
  fun_prop

include hι hh hd hhd hh' hd' hhd' in
/-- The carried coordinates are in the same order. -/
theorem rescale_le_rescale_iff (hdx : drop x ≤ d) {i k : ι} :
    rescale h d h' d' x i ≤ rescale h d h' d' x k ↔ x i ≤ x k := by
  have hν := lowFactor_pos (h := h) (h' := h') hd hhd hd' hhd' hdx
  refine ⟨fun hik => ?_, fun hik =>
    regap_le_regap hν.le (div_pos hd' hd).le (div_pos hh' hh).le hik⟩
  have hd'x : drop (rescale h d h' d' x) ≤ d' := by
    obtain ⟨-, -, -, ed⟩ :=
      ranked_regap (x := x) hι hν.le (div_pos hd' hd).le (div_pos hh' hh).le
    rw [rescale, ed, div_mul_eq_mul_div, div_le_iff₀ hd]
    exact mul_le_mul_of_nonneg_left hdx hd'.le
  have hν' := lowFactor_pos (h := h') (h' := h) hd' hhd' hd hhd hd'x
  have := regap_le_regap hν'.le (div_pos hd hd').le (div_pos hh hh').le hik
  rwa [← rescale, rescale_rescale hι hh hd hhd hh' hd' hhd' hdx] at this

end Simplex

section Gap

/-- The point of height `level` and drop at most `corner` carried to height `l` and mean of the
three greatest less the fourth at most `c`. -/
def gapMap (l c : ℝ) : (ι → ℝ) → ι → ℝ := rescale level corner l (c - l / 3)

variable {l c : ℝ} (hι : 4 ≤ Fintype.card ι) (hl : 0 < l) (hlc : l < 3 * c) (hc : 3 * c < 1)

include hι hl hlc hc in
/-- The carried point has height `l`, the drop in proportion, and its mean of the three greatest
less the fourth is at most `c`. -/
theorem gapMap_spec (hx : x ∈ stdSimplex ℝ ι) (hxh : height x = level) (hdx : drop x ≤ corner) :
    gapMap l c x ∈ stdSimplex ℝ ι ∧ height (gapMap l c x) = l ∧
      topMean (gapMap l c x) = l / 3 + (c - l / 3) / corner * drop x ∧
      topMean (gapMap l c x) ≤ c := by
  obtain ⟨h1, h2, h3, h4, -⟩ := rescale_spec hι level_pos corner_pos
    (by linarith [three_mul_corner_add_level_lt_one]) hl (by linarith : 0 < c - l / 3)
    (by linarith) hx hxh hdx
  refine ⟨h1, h2, ?_, ?_⟩ <;> rw [topMean, gapMap, h2]
  · rw [h3]
  · linarith

include hι hl hlc hc in
/-- The carried point has the same places of zeros. -/
theorem gapMap_eq_zero_iff (hx : x ∈ stdSimplex ℝ ι) (hxh : height x = level)
    (hdx : drop x ≤ corner) (i : ι) : gapMap l c x i = 0 ↔ x i = 0 :=
  (rescale_spec hι level_pos corner_pos (by linarith [three_mul_corner_add_level_lt_one]) hl
    (by linarith : 0 < c - l / 3) (by linarith) hx hxh hdx).2.2.2.2 i

include hι hl hlc hc in
/-- The carried coordinates are in the same order. -/
theorem gapMap_le_gapMap_iff (hdx : drop x ≤ corner) {i k : ι} :
    gapMap l c x i ≤ gapMap l c x k ↔ x i ≤ x k :=
  rescale_le_rescale_iff hι level_pos corner_pos (by linarith [three_mul_corner_add_level_lt_one])
    hl (by linarith : 0 < c - l / 3) (by linarith) hdx

include hι hl hlc hc in
/-- **The part of the level set is carried onto that beside the barycentres.** -/
theorem bijOn_gapMap :
    BijOn (gapMap l c) {x ∈ stdSimplex ℝ ι | height x = level ∧ drop x ≤ corner}
      {x ∈ stdSimplex ℝ ι | height x = l ∧ topMean x ≤ c} := by
  have hd' : 0 < c - l / 3 := by linarith
  have hhd' : l + 3 * (c - l / 3) < 1 := by linarith
  have hcl : level + 3 * corner < 1 := by linarith [three_mul_corner_add_level_lt_one]
  refine InvOn.bijOn (f' := rescale l (c - l / 3) level corner) ⟨fun x hx => ?_, fun y hy => ?_⟩
    (fun x hx => ?_) fun y hy => ?_
  · exact rescale_rescale hι level_pos corner_pos hcl hl hd' hhd' hx.2.2
  · have : drop y ≤ c - l / 3 := by
      have := hy.2.2
      rw [topMean, hy.2.1] at this
      linarith
    exact rescale_rescale hι hl hd' hhd' level_pos corner_pos hcl this
  · obtain ⟨h1, h2, -, h4⟩ := gapMap_spec hι hl hlc hc hx.1 hx.2.1 hx.2.2
    exact ⟨h1, h2, h4⟩
  · have : drop y ≤ c - l / 3 := by
      have := hy.2.2
      rw [topMean, hy.2.1] at this
      linarith
    obtain ⟨h1, h2, -, h4, -⟩ :=
      rescale_spec hι hl hd' hhd' level_pos corner_pos hcl hy.1 hy.2.1 this
    exact ⟨h1, h2, h4⟩

/-- The carried point depends continuously on the point. -/
theorem continuousOn_gapMap :
    ContinuousOn (gapMap l c : (ι → ℝ) → ι → ℝ) {x | drop x ≤ corner} :=
  continuousOn_rescale (by linarith [three_mul_corner_add_level_lt_one])

include hι hl hlc hc in
/-- The mean of the three greatest less the fourth is `c` exactly where the drop is `corner`. -/
theorem topMean_gapMap_eq_iff (hx : x ∈ stdSimplex ℝ ι) (hxh : height x = level)
    (hdx : drop x ≤ corner) : topMean (gapMap l c x) = c ↔ drop x = corner := by
  rw [(gapMap_spec hι hl hlc hc hx hxh hdx).2.2.1]
  have hne : (c - l / 3) / corner ≠ 0 := (div_pos (by linarith) corner_pos).ne'
  constructor <;> intro h
  · exact mul_left_cancel₀ hne (by rw [div_mul_cancel₀ _ corner_pos.ne']; linarith)
  · rw [h, div_mul_cancel₀ _ corner_pos.ne']
    ring

include hι hl hlc hc in
/-- **The rims.** The points with three coordinates leading by `corner` are carried to those with
the same coordinates leading and mean less the fourth equal to `c`. -/
theorem rim_gapMap_iff (hx : x ∈ stdSimplex ℝ ι) (hxh : height x = level) (hdx : drop x ≤ corner)
    {s : Finset ι} (hs : s.card = 3) :
    (drop x = corner ∧ ∀ p ∈ s, ∀ v ∉ s, x v + corner ≤ x p) ↔
      topMean (gapMap l c x) = c ∧ ∀ p ∈ s, ∀ v ∉ s, gapMap l c x v < gapMap l c x p := by
  classical
  rw [topMean_gapMap_eq_iff hι hl hlc hc hx hxh hdx]
  have hlt : ∀ p v, gapMap l c x v < gapMap l c x p ↔ x v < x p := fun p v => by
    rw [← not_le, gapMap_le_gapMap_iff hι hl hlc hc hdx, not_le]
  simp only [hlt]
  refine and_congr_right fun he => ⟨fun h p hp v hv => by linarith [h p hp v hv, corner_pos],
    fun h p hp v hv => ?_⟩
  have h2 : ranked 2 x ≤ x p := (ranked_le_iff (by omega)).2 fun t ht => by
    by_cases hts : t ⊆ s
    · exact ⟨p, (Finset.eq_of_subset_of_card_le hts (by omega)).symm ▸ hp, le_rfl⟩
    · obtain ⟨w, hw, hws⟩ := Finset.not_subset.1 hts
      exact ⟨w, hw, (h p hp w hws).le⟩
  have h3 : x v ≤ ranked 3 x :=
    (le_ranked_iff hι).2 ⟨insert v s, by rw [Finset.card_insert_of_notMem hv, hs], fun i hi =>
      (Finset.mem_insert.1 hi).elim (fun e => (congrArg x e).ge) fun hi => (h i hi v hv).le⟩
  rw [drop] at he
  linarith

/-- At three vertices that lead the others the carried vector is proportional to that of the
point. -/
theorem triangleVector_gapMap (h32 : ranked 3 x ≤ ranked 2 x) {p : Fin 3 → ι}
    (hp : ∀ i, ranked 2 x ≤ x (p i)) :
    triangleVector p (gapMap l c x) = (l / level) • triangleVector p x := by
  set b : ℝ := lowFactor level corner l (c - l / 3) x * ranked 3 x +
    (c - l / 3) / corner * (ranked 2 x - ranked 3 x) - l / level * ranked 2 x
  rw [← triangleVector_smul_add (p := p) (x := x) (l / level) b]
  have e : ∀ i, gapMap l c x (p i) = l / level * x (p i) + b := fun i => by
    rw [gapMap, rescale, regap, min_eq_right (h32.trans (hp i)), min_eq_right (hp i),
      max_eq_left (sub_nonneg.2 h32), max_eq_left (sub_nonneg.2 (hp i))]
    simp only [b]
    ring
  simp only [triangleVector, e]

end Gap

end HandleCalculus.ChainMail

end
