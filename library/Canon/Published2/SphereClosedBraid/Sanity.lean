/-
Tests for the closure of a geometric braid in the 3-sphere.
-/
import Canon.Published2.SphereClosedBraid
import Canon.Braid.PlaneBraid
import Canon.Knot.AssociatedSphereLink
import Canon.Knot.SphereUnknot
import Canon.Knot.Torus.Witnesses.Carrier
import Canon.Lemmas.Braid.ClosedBraid.Closure

/-!
# Tests for `Published2.SphereClosedBraid.closedBraid`

* The pages: a point lies on the closed braid when its coordinate on its page lies on the braid at
  the time of the page. So the axis `z₁ = 0` is missed, and the closure of a geometric braid on
  `n` strands meets every page in `n` points.
* Examples: the closure of the braid with one strand is the great circle `z₂ = 0`, the unknot; a
  vertical strand beside it closes up to a parallel circle, and a strand with one full turn to the
  great circle `z₁ = z₂`; the closure of `n` strands that make the fraction `m / n` of a turn
  together is the torus link `T(m, n)`.
* For strands in the open unit disc the coordinate `z₂` can be used on the pages.
* The closed braids of the library in `ℝ³`: their links of the 3-sphere are closed braids of the
  same geometric braid, read in a coordinate of the half-planes at the axis.
-/

namespace Published2.SphereClosedBraid.Tests

open Real Set

variable {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}

variable (x) in
private theorem sum_sq : x.1 0 ^ 2 + x.1 1 ^ 2 + (x.1 2 ^ 2 + x.1 3 ^ 2) = 1 := by
  have h := x.2
  rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Real.sqrt_eq_one] at h
  simpa [Fin.sum_univ_four, add_assoc] using h

private theorem mem_iff {X : Set (ℂ × unitInterval)} :
    x ∈ closedBraid X ↔ ∃ p ∈ X, √(1 + ‖p.1‖ ^ 2) * x.1 0 = cos (2 * π * p.2) ∧
      √(1 + ‖p.1‖ ^ 2) * x.1 1 = sin (2 * π * p.2) ∧ √(1 + ‖p.1‖ ^ 2) * x.1 2 = p.1.re ∧
      √(1 + ‖p.1‖ ^ 2) * x.1 3 = p.1.im := by
  simp only [closedBraid, mem_ofPred_eq]
  refine exists_congr fun p => and_congr_right fun _ => ?_
  constructor
  · intro h
    exact ⟨congrArg (· 0) h, congrArg (· 1) h, congrArg (· 2) h, congrArg (· 3) h⟩
  · rintro ⟨h0, h1, h2, h3⟩
    ext i
    fin_cases i
    exacts [h0, h1, h2, h3]

/-- A point lies on the closed braid exactly when, for some time `t`, it lies on the page
`arg z₁ = 2πt` and its coordinate `z₂ / |z₁|` on this page lies on the braid at the time `t`. -/
theorem mem_closedBraid_iff {X : Set (ℂ × unitInterval)} :
    x ∈ closedBraid X ↔ ∃ r > 0, ∃ t : unitInterval, x.1 0 = r * cos (2 * π * t) ∧
      x.1 1 = r * sin (2 * π * t) ∧ ((⟨x.1 2 / r, x.1 3 / r⟩ : ℂ), t) ∈ X := by
  rw [mem_iff]
  constructor
  · rintro ⟨⟨w, t⟩, hp, h0, h1, h2, h3⟩
    have hs : 0 < √(1 + ‖w‖ ^ 2) := by positivity
    refine ⟨(√(1 + ‖w‖ ^ 2))⁻¹, inv_pos.2 hs, t, ?_, ?_, ?_⟩
    · rw [← h0, inv_mul_cancel_left₀ hs.ne']
    · rw [← h1, inv_mul_cancel_left₀ hs.ne']
    · convert hp using 2
      apply Complex.ext
      · simpa [mul_comm] using h2
      · simpa [mul_comm] using h3
  · rintro ⟨r, hr, t, h0, h1, hX⟩
    refine ⟨_, hX, ?_⟩
    have hsum := sum_sq x
    have hn : 1 + ‖(⟨x.1 2 / r, x.1 3 / r⟩ : ℂ)‖ ^ 2 = (r⁻¹) ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_mk]
      have h := cos_sq_add_sin_sq (2 * π * t)
      rw [h0, h1] at hsum
      field_simp
      nlinarith
    have hs : √(1 + ‖(⟨x.1 2 / r, x.1 3 / r⟩ : ℂ)‖ ^ 2) = r⁻¹ := by
      rw [hn, Real.sqrt_sq (inv_pos.2 hr).le]
    simp only [hs]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [h0, inv_mul_cancel_left₀ hr.ne']
    · rw [h1, inv_mul_cancel_left₀ hr.ne']
    · rw [inv_mul_eq_div]
    · rw [inv_mul_eq_div]

/-- A closed braid misses its axis `z₁ = 0`. -/
theorem closedBraid_disjoint_axis (X : Set (ℂ × unitInterval)) :
    Disjoint (closedBraid X) {x | x.1 0 = 0 ∧ x.1 1 = 0} := by
  rw [Set.disjoint_left]
  rintro x hx ⟨h0, h1⟩
  obtain ⟨r, hr, t, e0, e1, -⟩ := mem_closedBraid_iff.1 hx
  have := cos_sq_add_sin_sq (2 * π * t)
  rw [h0] at e0
  rw [h1] at e1
  have c0 : cos (2 * π * t) = 0 := by simpa [hr.ne'] using e0.symm
  have c1 : sin (2 * π * t) = 0 := by simpa [hr.ne'] using e1.symm
  simp [c0, c1] at this

/-- Every pair of real numbers is a point of the circle of its radius, at an angle `2πt` with
`0 ≤ t ≤ 1`. -/
private theorem exists_angle {a b r : ℝ} (hr : 0 < r) (h : a ^ 2 + b ^ 2 = r ^ 2) :
    ∃ t : unitInterval, a = r * cos (2 * π * t) ∧ b = r * sin (2 * π * t) := by
  set z : ℂ := ⟨a, b⟩ with hz
  have hn : ‖z‖ = r := by
    have : ‖z‖ ^ 2 = r ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, hz, Complex.normSq_mk, ← h]
      ring
    exact (sq_eq_sq₀ (norm_nonneg _) hr.le).1 this
  have hpi : (2 * π : ℝ) ≠ 0 := by positivity
  have key : 2 * π * Int.fract (z.arg / (2 * π)) =
      z.arg - (⌊z.arg / (2 * π)⌋ : ℤ) * (2 * π) := by
    rw [Int.fract]
    field_simp
  refine ⟨⟨Int.fract (z.arg / (2 * π)), Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, ?_, ?_⟩
  · rw [key, cos_sub_int_mul_two_pi, ← hn, Complex.norm_mul_cos_arg]
  · rw [key, sin_sub_int_mul_two_pi, ← hn, Complex.norm_mul_sin_arg]

/-- The closure of the geometric braid with one strand, at the origin, is the unknot: the great
circle `z₂ = 0`. -/
theorem closedBraid_one_strand : closedBraid {p | p.1 = 0} = Knot.sphereUnknot := by
  ext x
  rw [mem_closedBraid_iff]
  constructor
  · rintro ⟨r, hr, t, -, -, h⟩
    have h2 := congrArg Complex.re h
    have h3 := congrArg Complex.im h
    simp only [Complex.zero_re, Complex.zero_im, div_eq_zero_iff, hr.ne', or_false] at h2 h3
    exact ⟨h2, h3⟩
  · rintro ⟨h2, h3⟩
    have hs := sum_sq x
    rw [h2, h3] at hs
    obtain ⟨t, h0, h1⟩ := exists_angle (a := x.1 0) (b := x.1 1) one_pos (by linarith)
    refine ⟨1, one_pos, t, h0, h1, ?_⟩
    apply Complex.ext <;> simp [h2, h3]

/-- The vertical strand over the point `4 / 3` closes up to the circle `z₂ = 4 / 5`. -/
theorem closedBraid_vertical_strand :
    closedBraid {p | p.1 = 4 / 3} = {x | x.1 2 = 4 / 5 ∧ x.1 3 = 0} := by
  ext x
  have hs := sum_sq x
  rw [mem_closedBraid_iff]
  constructor
  · rintro ⟨r, hr, t, h0, h1, h⟩
    have h2 : x.1 2 / r = 4 / 3 := by simpa using congrArg Complex.re h
    have h3 : x.1 3 = 0 := by simpa [hr.ne'] using congrArg Complex.im h
    have e2 : x.1 2 = 4 / 3 * r := by rw [← h2, div_mul_cancel₀ _ hr.ne']
    have hr2 : r = 3 / 5 := by
      rw [h0, h1, e2, h3] at hs
      refine (sq_eq_sq₀ hr.le (by norm_num)).1 ?_
      linear_combination 9 / 25 * hs - 9 / 25 * r ^ 2 * cos_sq_add_sin_sq (2 * π * t)
    exact ⟨by rw [e2, hr2]; norm_num, h3⟩
  · rintro ⟨h2, h3⟩
    rw [h2, h3] at hs
    obtain ⟨t, h0, h1⟩ := exists_angle (a := x.1 0) (b := x.1 1) (r := 3 / 5) (by norm_num)
      (by linarith)
    refine ⟨3 / 5, by norm_num, t, h0, h1, ?_⟩
    apply Complex.ext
    · simp [h2]
      norm_num
    · simp [h3]

/-- One strand that makes a full counterclockwise turn closes up to the great circle `z₁ = z₂`. -/
theorem closedBraid_full_turn :
    closedBraid {p | p.1 = ⟨cos (2 * π * p.2), sin (2 * π * p.2)⟩} =
      {x | x.1 0 = x.1 2 ∧ x.1 1 = x.1 3} := by
  ext x
  have hs := sum_sq x
  rw [mem_closedBraid_iff]
  constructor
  · rintro ⟨r, hr, t, h0, h1, h⟩
    have h2 : x.1 2 / r = cos (2 * π * t) := congrArg Complex.re h
    have h3 : x.1 3 / r = sin (2 * π * t) := congrArg Complex.im h
    exact ⟨by rw [h0, ← h2, mul_div_cancel₀ _ hr.ne'], by rw [h1, ← h3, mul_div_cancel₀ _ hr.ne']⟩
  · rintro ⟨h2, h3⟩
    have hi : (√2)⁻¹ ^ 2 = (1 / 2 : ℝ) := by rw [inv_pow, Real.sq_sqrt (by norm_num), one_div]
    have hr : (0 : ℝ) < (√2)⁻¹ := by positivity
    rw [← h2, ← h3] at hs
    obtain ⟨t, h0, h1⟩ := exists_angle (a := x.1 0) (b := x.1 1) hr (by linarith)
    refine ⟨_, hr, t, h0, h1, ?_⟩
    apply Complex.ext
    · exact (div_eq_iff hr.ne').2 (by rw [← h2, h0, mul_comm])
    · exact (div_eq_iff hr.ne').2 (by rw [← h3, h1, mul_comm])

/-- The strands of a geometric braid are at the same points at all times of the same page. -/
private theorem range_eq_of_page {n : ℕ} {f : Fin n → unitInterval → ℂ}
    (hf : Braid.IsStrandFamily f) {s t : unitInterval} (hc : cos (2 * π * s) = cos (2 * π * t))
    (hs : sin (2 * π * s) = sin (2 * π * t)) :
    range (fun i => f i s) = range fun i => f i t := by
  obtain ⟨k, hk⟩ := Knot.cos_sin_eq_iff.1 ⟨hc, hs⟩
  have hpi : (0 : ℝ) < 2 * π := by positivity
  have hk' : (s : ℝ) - t = k := mul_left_cancel₀ hpi.ne' (by linear_combination hk)
  obtain ⟨s, hs0, hs1⟩ := s
  obtain ⟨t, ht0, ht1⟩ := t
  simp only at hk'
  have h1 : -1 ≤ k := by exact_mod_cast (by linarith : (-1 : ℝ) ≤ k)
  have h2 : k ≤ 1 := by exact_mod_cast (by linarith : (k : ℝ) ≤ 1)
  obtain rfl | rfl | rfl : k = -1 ∨ k = 0 ∨ k = 1 := by omega
  · obtain rfl : s = 0 := by push_cast at hk'; linarith
    obtain rfl : t = 1 := by push_cast at hk'; linarith
    exact hf.range_zero.trans hf.range_one.symm
  · obtain rfl : s = t := by push_cast at hk'; linarith
    rfl
  · obtain rfl : s = 1 := by push_cast at hk'; linarith
    obtain rfl : t = 0 := by push_cast at hk'; linarith
    exact hf.range_one.trans hf.range_zero.symm

/-- The closure of a geometric braid on `n` strands meets every page in `n` points. -/
theorem ncard_page {n : ℕ} (β : Braid.PlaneBraid n) (t : unitInterval) :
    (closedBraid β.carrier ∩
      {x | ∃ r > 0, x.1 0 = r * cos (2 * π * t) ∧ x.1 1 = r * sin (2 * π * t)}).ncard = n := by
  obtain ⟨f, hf, rfl⟩ := β.exists_eq_ofStrands
  have hc := cos_sq_add_sin_sq (2 * π * t)
  -- the points of the page, by their coordinate
  have hP : ∀ w : ℂ, (√(1 + ‖w‖ ^ 2))⁻¹ • !₂[cos (2 * π * t), sin (2 * π * t), w.re, w.im] ∈
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := by
    intro w
    have h : 0 < √(1 + ‖w‖ ^ 2) := by positivity
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_of_nonneg h.le, inv_mul_eq_one₀ h.ne',
      EuclideanSpace.norm_eq]
    congr 1
    simp only [Fin.sum_univ_four, norm_eq_abs, sq_abs, ← Complex.normSq_eq_norm_sq,
      Complex.normSq_apply]
    simp
    linarith
  have hS : closedBraid (Braid.PlaneBraid.ofStrands hf).carrier ∩
      {x | ∃ r > 0, x.1 0 = r * cos (2 * π * t) ∧ x.1 1 = r * sin (2 * π * t)} =
      range fun i => ⟨_, hP (f i t)⟩ := by
    ext x
    constructor
    · rintro ⟨hx, r, hr, e0, e1⟩
      obtain ⟨⟨w, s⟩, ⟨i, hi⟩, h0, h1, h2, h3⟩ := mem_iff.1 hx
      simp only at hi h0 h1 h2 h3
      have ha : 0 < √(1 + ‖w‖ ^ 2) := by positivity
      set a := √(1 + ‖w‖ ^ 2)
      have har : a * r = 1 := by
        have h := cos_sq_add_sin_sq (2 * π * s)
        rw [← h0, ← h1, e0, e1] at h
        have h' : (a * r) ^ 2 = 1 := by linear_combination h - (a * r) ^ 2 * hc
        exact (pow_eq_one_iff_of_nonneg (by positivity) two_ne_zero).1 h'
      have hcs : cos (2 * π * s) = cos (2 * π * t) := by
        rw [← h0, e0, ← mul_assoc, har, one_mul]
      have hsn : sin (2 * π * s) = sin (2 * π * t) := by
        rw [← h1, e1, ← mul_assoc, har, one_mul]
      obtain ⟨j, hj⟩ : w ∈ range fun i => f i t := range_eq_of_page hf hcs hsn ▸ ⟨i, hi⟩
      refine ⟨j, Subtype.ext ?_⟩
      simp only at hj
      simp only [hj]
      rw [inv_smul_eq_iff₀ ha.ne', ← hcs, ← hsn]
      ext k
      fin_cases k
      exacts [h0.symm, h1.symm, h2.symm, h3.symm]
    · rintro ⟨i, rfl⟩
      have ha : 0 < √(1 + ‖f i t‖ ^ 2) := by positivity
      exact ⟨⟨(f i t, t), ⟨i, rfl⟩, smul_inv_smul₀ ha.ne' _⟩, _, inv_pos.2 ha, rfl, rfl⟩
  have hinj : Function.Injective fun i => (⟨_, hP (f i t)⟩ : Metric.sphere _ _) := by
    intro i j hij
    have h : (√(1 + ‖f i t‖ ^ 2))⁻¹ • !₂[cos (2 * π * t), sin (2 * π * t), (f i t).re, (f i t).im] =
        (√(1 + ‖f j t‖ ^ 2))⁻¹ • !₂[cos (2 * π * t), sin (2 * π * t), (f j t).re, (f j t).im] :=
      congrArg Subtype.val hij
    have ha : 0 < (√(1 + ‖f i t‖ ^ 2))⁻¹ := by positivity
    set a := (√(1 + ‖f i t‖ ^ 2))⁻¹
    set b := (√(1 + ‖f j t‖ ^ 2))⁻¹
    have h0 : a * cos (2 * π * t) = b * cos (2 * π * t) := congrArg (· 0) h
    have h1 : a * sin (2 * π * t) = b * sin (2 * π * t) := congrArg (· 1) h
    have h2 : a * (f i t).re = b * (f j t).re := congrArg (· 2) h
    have h3 : a * (f i t).im = b * (f j t).im := congrArg (· 3) h
    have hab : a = b := by
      linear_combination cos (2 * π * t) * h0 + sin (2 * π * t) * h1 + (b - a) * hc
    rw [← hab] at h2 h3
    exact hf.injective t (Complex.ext (mul_left_cancel₀ ha.ne' h2) (mul_left_cancel₀ ha.ne' h3))
  rw [hS, ← Nat.card_coe_set_eq, Nat.card_range_of_injective hinj, Nat.card_fin]

/-- The closure of `n` strands that run once through the `n`-th roots of `e^{2πimt}` is the torus
link `T(m, n)`: together the strands make the fraction `m / n` of a full turn. -/
theorem closedBraid_roots (m : ℤ) {n : ℕ} (hn : 0 < n) :
    closedBraid {p | p.1 ^ n = Complex.exp (2 * π * m * p.2 * Complex.I)} =
      (Knot.torusLink m n).carrier := by
  have h2 : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs2 : (0 : ℝ) < √2 := by positivity
  have hexp : ∀ t : ℝ, (⟨cos (2 * π * t), sin (2 * π * t)⟩ : ℂ) ^ m =
      Complex.exp (2 * π * m * t * Complex.I) := by
    intro t
    have : (⟨cos (2 * π * t), sin (2 * π * t)⟩ : ℂ) = Complex.exp (2 * π * t * Complex.I) := by
      rw [← Complex.ofReal_ofNat, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
      exact Complex.ext (Complex.exp_ofReal_mul_I_re _).symm (Complex.exp_ofReal_mul_I_im _).symm
    rw [this, ← Complex.exp_int_mul]
    congr 1
    ring
  ext x
  rw [mem_closedBraid_iff, Knot.mem_carrier_torusLink_iff m n (.inr (by exact_mod_cast hn.ne')),
    zpow_natCast]
  have hs := sum_sq x
  constructor
  · rintro ⟨r, hr, t, h0, h1, hX⟩
    have hc := cos_sq_add_sin_sq (2 * π * t)
    have hw : ‖(⟨x.1 2 / r, x.1 3 / r⟩ : ℂ)‖ = 1 := by
      have h := congrArg norm (show _ ^ n = _ from hX)
      rw [norm_pow, ← hexp, norm_zpow] at h
      have hu : ‖(⟨cos (2 * π * t), sin (2 * π * t)⟩ : ℂ)‖ = 1 := by
        refine (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 ?_
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_mk]
        linarith
      rw [hu, one_zpow] at h
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hn.ne').1 h
    have hw2 : x.1 2 ^ 2 + x.1 3 ^ 2 = r ^ 2 := by
      have h : ‖(⟨x.1 2 / r, x.1 3 / r⟩ : ℂ)‖ ^ 2 = 1 := by rw [hw, one_pow]
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_mk] at h
      field_simp at h
      linarith
    have hz2 : x.1 0 ^ 2 + x.1 1 ^ 2 = r ^ 2 := by
      rw [h0, h1]
      linear_combination r ^ 2 * hc
    have hr2 : √2 * r = 1 := by
      refine (pow_eq_one_iff_of_nonneg (by positivity) two_ne_zero).1 ?_
      rw [mul_pow, h2]
      linarith
    have hr3 : ∀ y : ℝ, √2 * y = y / r := fun y => by
      rw [eq_div_iff hr.ne']
      linear_combination y * hr2
    refine ⟨by linarith, by linarith, ?_⟩
    rw [hr3 (x.1 2), hr3 (x.1 3), h0, h1, ← mul_assoc, ← mul_assoc, hr2, one_mul, one_mul, hexp]
    exact (show _ ^ n = _ from hX).symm
  · rintro ⟨h01, h23, h⟩
    obtain ⟨t, h0, h1⟩ := exists_angle (r := (√2)⁻¹) (by positivity)
      (show x.1 0 ^ 2 + x.1 1 ^ 2 = (√2)⁻¹ ^ 2 by rw [h01, inv_pow, h2, one_div])
    refine ⟨(√2)⁻¹, by positivity, t, h0, h1, ?_⟩
    rw [h0, h1, mul_inv_cancel_left₀ hs2.ne', mul_inv_cancel_left₀ hs2.ne', hexp] at h
    change _ ^ n = _
    rw [div_inv_eq_mul, div_inv_eq_mul, mul_comm _ √2, mul_comm _ √2, ← h]

/-- In the coordinate `z₂` of the pages: the closure of the strands `f k / √(1 - |f k|²)`, for
strands `f k` in the open unit disc, is the set of the points with `z₂ = f k t` for some `k` on the
page `arg z₁ = 2πt`. -/
theorem mem_closedBraid_disc {ι : Type*} {f : ι → unitInterval → ℂ} (hf : ∀ k t, ‖f k t‖ < 1) :
    x ∈ closedBraid {p | ∃ k, p.1 = f k p.2 / √(1 - ‖f k p.2‖ ^ 2)} ↔
      ∃ (k : ι) (t : unitInterval), (⟨x.1 2, x.1 3⟩ : ℂ) = f k t ∧
        ∃ r > 0, x.1 0 = r * cos (2 * π * t) ∧ x.1 1 = r * sin (2 * π * t) := by
  have hs := sum_sq x
  have hdiv : ∀ r : ℝ, (⟨x.1 2 / r, x.1 3 / r⟩ : ℂ) = (⟨x.1 2, x.1 3⟩ : ℂ) / r := fun r => by
    apply Complex.ext <;> simp
  have hn : ‖(⟨x.1 2, x.1 3⟩ : ℂ)‖ ^ 2 = x.1 2 ^ 2 + x.1 3 ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_mk]
    ring
  -- on the page, the radius is determined by `z₂`
  have hr : ∀ (r : ℝ) (t : unitInterval), 0 < r → x.1 0 = r * cos (2 * π * t) →
      x.1 1 = r * sin (2 * π * t) → √(1 - ‖(⟨x.1 2, x.1 3⟩ : ℂ)‖ ^ 2) = r := by
    intro r t hr h0 h1
    rw [hn, ← Real.sqrt_sq hr.le]
    congr 1
    rw [h0, h1] at hs
    linear_combination r ^ 2 * cos_sq_add_sin_sq (2 * π * t) - hs
  rw [mem_closedBraid_iff]
  constructor
  · rintro ⟨r, hr0, t, h0, h1, k, hk⟩
    refine ⟨k, t, ?_, r, hr0, h0, h1⟩
    simp only at hk
    have hz : ‖(⟨x.1 2, x.1 3⟩ : ℂ)‖ ^ 2 = 1 - r ^ 2 := by
      rw [hn]
      rw [h0, h1] at hs
      linear_combination hs - r ^ 2 * cos_sq_add_sin_sq (2 * π * t)
    have ha : 0 < 1 - ‖f k t‖ ^ 2 := by nlinarith [hf k t, norm_nonneg (f k t)]
    have hrf : √(1 - ‖f k t‖ ^ 2) = r := by
      have h := congrArg (‖·‖ ^ 2) (hdiv r ▸ hk)
      simp only [norm_div, div_pow, Complex.norm_real, norm_eq_abs, sq_abs,
        Real.sq_sqrt ha.le, hz] at h
      rw [← Real.sqrt_sq hr0.le]
      congr 1
      field_simp at h
      linarith
    rw [hdiv, hrf] at hk
    exact (div_left_inj' (Complex.ofReal_ne_zero.2 hr0.ne')).1 hk
  · rintro ⟨k, t, hk, r, hr0, h0, h1⟩
    refine ⟨r, hr0, t, h0, h1, k, ?_⟩
    rw [hdiv, ← hk, hr r t hr0 h0 h1]

/-- The closed braid of a word in `ℝ³` gives, under the inverse stereographic projection, the
closed braid of the same geometric braid, with the coordinate `(h + (ρ² + h² - 1) i / 2) / ρ` of
the half-planes at the axis, where `ρ` is the distance from the axis and `h` the height. -/
theorem carrier_associatedSphereLink {n m : ℕ} {w : List (Fin (n - 1) × Bool)}
    {L : Knot.Link (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin 3))) (EuclideanSpace ℝ (Fin 3)) m}
    (h : Braid.IsClosedBraid w L) :
    L.associatedSphereLink.carrier = closedBraid {q | ∃ p ∈ Braid.geometricBraid w,
      (q.2 : ℝ) = 1 - p 2 ∧ q.1 = ⟨-p 1 / (n - p 0),
        ((n - p 0) ^ 2 + p 1 ^ 2 - 1) / (2 * (n - p 0))⟩} := by
  have hL : ∀ x, x ∈ L.associatedSphereLink.carrier ↔ ∃ y ∈ L.carrier,
      (x : EuclideanSpace ℝ (Fin 4)) =
        (‖y‖ ^ 2 + 1)⁻¹ • !₂[2 * y 0, 2 * y 1, 2 * y 2, ‖y‖ ^ 2 - 1] := by
    intro x
    have hL := Classical.choose_spec L.exists_sphere_apply_eq
    rw [Knot.Link.mem_carrier]
    constructor
    · rintro ⟨i, t, rfl⟩
      exact ⟨L i t, Knot.Link.mem_carrier.2 ⟨i, t, rfl⟩, hL i t⟩
    · rintro ⟨y, hy, hx⟩
      obtain ⟨i, t, rfl⟩ := Knot.Link.mem_carrier.1 hy
      exact ⟨i, t, Subtype.ext ((hL i t).trans hx.symm)⟩
  have hpos : ∀ p ∈ Braid.geometricBraid w, 0 < n - p 0 ∧ 0 ≤ 1 - p 2 ∧ 1 - p 2 ≤ 1 := by
    rintro p ⟨k, s, hs0, hs1, rfl⟩
    have := (Braid.strand_re_mem w k (w.length * s)).2
    refine ⟨?_, ?_, ?_⟩ <;> simp <;> linarith
  have hnorm : ∀ a b θ : ℝ, ‖(!₂[a * cos θ, a * sin θ, b] : EuclideanSpace ℝ (Fin 3))‖ ^ 2 =
      a ^ 2 + b ^ 2 := by
    intro a b θ
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp only [norm_eq_abs, sq_abs]
    simp
    linear_combination a ^ 2 * cos_sq_add_sin_sq θ
  ext x
  rw [hL, h.carrier_eq_image_geometricBraid, mem_closedBraid_iff]
  constructor
  · rintro ⟨-, ⟨p, hp, rfl⟩, hx⟩
    obtain ⟨hρ, ht0, ht1⟩ := hpos p hp
    rw [hnorm] at hx
    have hN : 0 < ((n : ℝ) - p 0) ^ 2 + (-p 1) ^ 2 + 1 := by positivity
    refine ⟨2 * (n - p 0) / (((n : ℝ) - p 0) ^ 2 + (-p 1) ^ 2 + 1), by positivity,
      ⟨1 - p 2, ht0, ht1⟩, ?_, ?_, p, hp, rfl, ?_⟩
    · rw [hx]
      simp
      ring
    · rw [hx]
      simp
      ring
    · rw [hx]
      apply Complex.ext
      · simp
        field_simp
      · simp
        field_simp
  · rintro ⟨r, hr, ⟨t, ht⟩, h0, h1, p, hp, rfl, hw⟩
    obtain ⟨hρ, -⟩ := hpos p hp
    refine ⟨_, ⟨p, hp, rfl⟩, ?_⟩
    rw [hnorm]
    have hs := sum_sq x
    have e2 : x.1 2 = r * (-p 1 / (n - p 0)) :=
      (mul_div_cancel₀ _ hr.ne').symm.trans (congrArg (r * ·.re) hw)
    have e3 : x.1 3 = r * (((n - p 0) ^ 2 + p 1 ^ 2 - 1) / (2 * (n - p 0))) :=
      (mul_div_cancel₀ _ hr.ne').symm.trans (congrArg (r * ·.im) hw)
    set ρ : ℝ := n - p 0
    have hN : 0 < ρ ^ 2 + (-p 1) ^ 2 + 1 := by positivity
    have hr' : r * (ρ ^ 2 + (-p 1) ^ 2 + 1) / (2 * ρ) = 1 := by
      refine (pow_eq_one_iff_of_nonneg (by positivity) two_ne_zero).1 ?_
      rw [h0, h1, e2, e3] at hs
      have hc := cos_sq_add_sin_sq (2 * π * (1 - p 2))
      rw [show (r * cos (2 * π * (1 - p 2))) ^ 2 + (r * sin (2 * π * (1 - p 2))) ^ 2 = r ^ 2 by
        linear_combination r ^ 2 * hc] at hs
      refine Eq.trans ?_ hs
      field_simp
      ring
    have hr2 : r = (ρ ^ 2 + (-p 1) ^ 2 + 1)⁻¹ * (2 * ρ) := by
      field_simp at hr' ⊢
      linarith
    change (x : EuclideanSpace ℝ (Fin 4)) = (ρ ^ 2 + (-p 1) ^ 2 + 1)⁻¹ •
      !₂[2 * (ρ * cos (2 * π * (1 - p 2))), 2 * (ρ * sin (2 * π * (1 - p 2))), 2 * -p 1,
        ρ ^ 2 + (-p 1) ^ 2 - 1]
    have e0 : x.1 0 = r * cos (2 * π * (1 - p 2)) := h0
    have e1 : x.1 1 = r * sin (2 * π * (1 - p 2)) := h1
    rw [hr2] at e0 e1 e2 e3
    ext k
    fin_cases k
    · exact e0.trans (by simp [mul_assoc])
    · exact e1.trans (by simp [mul_assoc])
    · exact e2.trans (by simp; field_simp)
    · exact e3.trans (by simp; field_simp)

end Published2.SphereClosedBraid.Tests
