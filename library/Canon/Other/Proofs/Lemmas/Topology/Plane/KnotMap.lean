import Canon.Other.Proofs.Lemmas.Manifold.Surface.Orientation
import Mathlib.Analysis.Complex.Basic

/-!
# Piecewise affine changes of one coordinate of the plane

Two lists of knots in `[0, 1]`, depending continuously on a parameter and with coincidences at the
same places, give for each value of the parameter an increasing piecewise affine change of
variable that carries the one list to the other and is the identity outside `[0, 1]`. Used on
either coordinate of the plane with the other as parameter it is a homeomorphism onto the plane
that preserves orientation.

## Main results

* `Canon.IsKnotPair.knotShift_knot`: knots go to knots.
* `Canon.IsKnotPair.isPlaneOrientationPreservingAt_shiftRe`,
  `Canon.IsKnotPair.isPlaneOrientationPreservingAt_shiftIm`: orientation.
-/

open Set Filter Topology Function

noncomputable section

namespace Canon

/-- The part of the interval `[a, b]` lying left of `x`, as a fraction; `0` for a degenerate
interval. -/
def segmentFraction (a b x : ℝ) : ℝ :=
  max 0 (min 1 ((x - a) / (b - a)))

theorem segmentFraction_mem (a b x : ℝ) : segmentFraction a b x ∈ Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

theorem segmentFraction_of_le {a b x : ℝ} (hab : a ≤ b) (hx : x ≤ a) :
    segmentFraction a b x = 0 :=
  max_eq_left ((min_le_right _ _).trans
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 hx) (sub_nonneg.2 hab)))

theorem segmentFraction_of_ge {a b x : ℝ} (hab : a < b) (hx : b ≤ x) :
    segmentFraction a b x = 1 := by
  rw [segmentFraction, min_eq_left ((one_le_div (sub_pos.2 hab)).2 (by linarith))]
  exact max_eq_right zero_le_one

theorem segmentFraction_monotone {a b : ℝ} (hab : a ≤ b) : Monotone (segmentFraction a b) :=
  fun _ _ h => max_le_max le_rfl (min_le_min le_rfl
    (div_le_div_of_nonneg_right (sub_le_sub_right h _) (sub_nonneg.2 hab)))

/-- Two lists of `n + 1` knots with parameter: from `0` to `1`, increasing weakly, with the same
coincidences. -/
structure IsKnotPair {α : Type*} [TopologicalSpace α] (n : ℕ) (s t : ℕ → α → ℝ) : Prop where
  /-- The first knots are continuous. -/
  continuous_left : ∀ j, j ≤ n → Continuous (s j)
  /-- The second knots are continuous. -/
  continuous_right : ∀ j, j ≤ n → Continuous (t j)
  /-- Both lists start at `0`. -/
  first : ∀ y, s 0 y = 0 ∧ t 0 y = 0
  /-- Both lists end at `1`. -/
  last : ∀ y, s n y = 1 ∧ t n y = 1
  /-- Neighbours are in order, and coincide in both lists or in neither. -/
  step : ∀ j, j < n → ∀ y, (s j y < s (j + 1) y ∧ t j y < t (j + 1) y) ∨
    (s j y = s (j + 1) y ∧ t j y = t (j + 1) y)

/-- The change of variable of two lists of knots. -/
def knotShift {α : Type*} (n : ℕ) (s t : ℕ → α → ℝ) (y : α) (x : ℝ) : ℝ :=
  min x 0 + max (x - 1) 0 +
    ∑ j ∈ Finset.range n, (t (j + 1) y - t j y) * segmentFraction (s j y) (s (j + 1) y) x

variable {α : Type*} [TopologicalSpace α] {n : ℕ} {s t : ℕ → α → ℝ}

namespace IsKnotPair

variable (h : IsKnotPair n s t)
include h

theorem left_le (y : α) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ n) : s i y ≤ s j y := by
  induction j, hij using Nat.le_induction with
  | base => rfl
  | succ j _ ih =>
    refine (ih (by omega)).trans ?_
    rcases h.step j (by omega) y with h' | h'
    · exact h'.1.le
    · exact h'.1.le

theorem left_mem (y : α) {j : ℕ} (hj : j ≤ n) : s j y ∈ Icc (0 : ℝ) 1 :=
  ⟨(h.first y).1 ▸ h.left_le y (Nat.zero_le j) hj, (h.last y).1 ▸ h.left_le y hj le_rfl⟩

/-- Knots go to knots. -/
theorem knotShift_knot (y : α) {j : ℕ} (hj : j ≤ n) : knotShift n s t y (s j y) = t j y := by
  obtain ⟨h0, h1⟩ := h.left_mem y hj
  rw [knotShift, min_eq_right h0, max_eq_right (by linarith), zero_add, zero_add]
  have hterm : ∀ i ∈ Finset.range n,
      (t (i + 1) y - t i y) * segmentFraction (s i y) (s (i + 1) y) (s j y) =
        if i < j then t (i + 1) y - t i y else 0 := by
    intro i hi
    rw [Finset.mem_range] at hi
    split_ifs with hij
    · rcases h.step i hi y with h' | h'
      · rw [segmentFraction_of_ge h'.1 (h.left_le y hij hj), mul_one]
      · rw [h'.2, sub_self, zero_mul]
    · rw [segmentFraction_of_le (h.left_le y (Nat.le_succ i) hi) (h.left_le y (not_lt.1 hij) hi.le),
        mul_zero]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter,
    show (Finset.range n).filter (· < j) = Finset.range j by ext i; simp; omega,
    Finset.sum_range_sub (fun i => t i y), (h.first y).2, sub_zero]

/-- The change of variable is strictly increasing. -/
theorem knotShift_strictMono (y : α) : StrictMono (knotShift n s t y) := by
  intro x x' hx
  have hle : ∀ j ∈ Finset.range n,
      (t (j + 1) y - t j y) * segmentFraction (s j y) (s (j + 1) y) x ≤
        (t (j + 1) y - t j y) * segmentFraction (s j y) (s (j + 1) y) x' := by
    intro j hj
    rw [Finset.mem_range] at hj
    rcases h.step j hj y with h' | h'
    · exact mul_le_mul_of_nonneg_left (segmentFraction_monotone h'.1.le hx.le)
        (sub_nonneg.2 h'.2.le)
    · rw [h'.2, sub_self, zero_mul, zero_mul]
  have hsum := Finset.sum_le_sum hle
  unfold knotShift
  rcases lt_or_ge x 0 with h0 | h0
  · have : min x 0 < min x' 0 := lt_min (by rwa [min_eq_left h0.le]) (by rwa [min_eq_left h0.le])
    linarith [max_le_max (sub_le_sub_right hx.le 1) (le_refl (0 : ℝ))]
  rw [min_eq_right h0, min_eq_right (h0.trans hx.le)]
  rcases le_or_gt 1 x with h1 | h1
  · rw [max_eq_left (sub_nonneg.2 h1), max_eq_left (by linarith : (0 : ℝ) ≤ x' - 1)]
    linarith
  -- some interval of knots has `x` in it
  have hn : x < s n y := (h.last y).1.symm ▸ h1
  classical
  obtain ⟨hlt, hmin⟩ := And.intro (Nat.find_spec (p := fun j => x < s j y) ⟨n, hn⟩)
    fun m => Nat.find_min (p := fun j => x < s j y) ⟨n, hn⟩ (m := m)
  generalize hj : Nat.find (p := fun j => x < s j y) ⟨n, hn⟩ = j at hlt hmin
  have hjn : j ≤ n := hj ▸ Nat.find_min' _ hn
  cases j with
  | zero => exact absurd ((h.first y).1 ▸ hlt) (not_lt.2 h0)
  | succ i =>
    have hi : s i y ≤ x := not_lt.1 (hmin i (Nat.lt_succ_self i))
    rcases h.step i (by omega) y with h' | h'
    swap
    · exact absurd (h'.1 ▸ hi) (not_le.2 hlt)
    have hstrict : ∑ j ∈ Finset.range n,
        (t (j + 1) y - t j y) * segmentFraction (s j y) (s (j + 1) y) x <
        ∑ j ∈ Finset.range n, (t (j + 1) y - t j y) * segmentFraction (s j y) (s (j + 1) y) x' := by
      refine Finset.sum_lt_sum hle ⟨i, Finset.mem_range.2 (by omega),
        mul_lt_mul_of_pos_left ?_ (sub_pos.2 h'.2)⟩
      have hd : 0 < s (i + 1) y - s i y := sub_pos.2 h'.1
      rw [segmentFraction, segmentFraction,
        min_eq_right ((div_le_one hd).2 (by linarith)),
        max_eq_right (div_nonneg (sub_nonneg.2 hi) hd.le)]
      refine lt_max_of_lt_right (lt_min ((div_lt_one hd).2 (by linarith)) ?_)
      exact div_lt_div_of_pos_right (by linarith) hd
    linarith [max_le_max (sub_le_sub_right hx.le 1) (le_refl (0 : ℝ))]

/-- The change of variable depends continuously on both variables. -/
theorem continuous_knotShift : Continuous fun p : α × ℝ => knotShift n s t p.1 p.2 := by
  unfold knotShift
  refine ((continuous_snd.min continuous_const).add
    ((continuous_snd.sub continuous_const).max continuous_const)).add
    (continuous_finsetSum _ fun j hj => ?_)
  rw [Finset.mem_range] at hj
  have cs : Continuous fun p : α × ℝ => s (j + 1) p.1 - s j p.1 :=
    ((h.continuous_left _ hj).comp continuous_fst).sub
      ((h.continuous_left _ hj.le).comp continuous_fst)
  have ct : Continuous fun p : α × ℝ => t (j + 1) p.1 - t j p.1 :=
    ((h.continuous_right _ hj).comp continuous_fst).sub
      ((h.continuous_right _ hj.le).comp continuous_fst)
  refine continuous_iff_continuousAt.2 fun p => ?_
  rcases h.step j hj p.1 with h' | h'
  · refine ct.continuousAt.mul ?_
    unfold segmentFraction
    exact continuous_const.continuousAt.max (continuous_const.continuousAt.min
      ((continuous_snd.sub ((h.continuous_left _ hj.le).comp continuous_fst)).continuousAt.div
        cs.continuousAt (sub_ne_zero.2 h'.1.ne')))
  · have h0 : t (j + 1) p.1 - t j p.1 = 0 := by rw [h'.2, sub_self]
    rw [ContinuousAt, h0, zero_mul]
    refine squeeze_zero_norm (a := fun q : α × ℝ => |t (j + 1) q.1 - t j q.1|) (fun q => ?_) ?_
    · obtain ⟨h1, h2⟩ := segmentFraction_mem (s j q.1) (s (j + 1) q.1) q.2
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg h1]
      exact mul_le_of_le_one_right (abs_nonneg _) h2
    · simpa [h0] using ct.abs.tendsto p

theorem continuous_knotShift_apply (y : α) : Continuous (knotShift n s t y) :=
  h.continuous_knotShift.comp (Continuous.prodMk_right y)

/-- The change of variable carries `[0, 1]` onto itself. -/
theorem knotShift_image (y : α) : knotShift n s t y '' Icc 0 1 = Icc 0 1 := by
  have h0 := h.knotShift_knot y (Nat.zero_le n)
  have h1 := h.knotShift_knot y le_rfl
  rw [(h.first y).1, (h.first y).2] at h0
  rw [(h.last y).1, (h.last y).2] at h1
  rw [(h.continuous_knotShift_apply y).continuousOn.image_Icc_of_monotoneOn zero_le_one
    ((h.knotShift_strictMono y).monotone.monotoneOn _), h0, h1]

/-- Mixing with the identity keeps the change of variable strictly increasing. -/
theorem strictMono_mix (y : α) {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) :
    StrictMono fun x => (1 - τ) * x + τ * knotShift n s t y x := fun a b hab => by
  have := h.knotShift_strictMono y hab
  rcases hτ.1.eq_or_lt with rfl | h0
  · simpa using hab
  · nlinarith [hτ.2]

omit h in
/-- Shifting the real part, with the imaginary part as parameter. -/
theorem isPlaneOrientationPreservingAt_shiftRe {s t : ℕ → ℝ → ℝ}
    (h : IsKnotPair n s t) (p : ℂ) :
    IsPlaneOrientationPreservingAt (fun z => ⟨knotShift n s t z.im z.re, z.im⟩) p := by
  refine isPlaneOrientationPreservingAt_of_isotopy
    (fun τ z => ⟨(1 - τ) * z.re + τ * knotShift n s t z.im z.re, z.im⟩) ?_ ?_ ?_ ?_ p
  · have : Continuous fun q : ℝ × ℂ => knotShift n s t q.2.im q.2.re :=
      h.continuous_knotShift.comp ((Complex.continuous_im.comp continuous_snd).prodMk
        (Complex.continuous_re.comp continuous_snd))
    exact Complex.equivRealProdCLM.symm.continuous.comp
      ((((continuous_const.sub continuous_fst).mul (Complex.continuous_re.comp continuous_snd)).add
        (continuous_fst.mul this)).prodMk (Complex.continuous_im.comp continuous_snd))
  · intro τ hτ a b e
    simp only [Complex.ext_iff] at e
    obtain ⟨hre, him⟩ := e
    rw [him] at hre
    exact Complex.ext ((h.strictMono_mix b.im hτ).injective hre) him
  · funext z
    simp
  · funext z
    simp

omit h in
/-- Shifting the imaginary part, with the real part as parameter. -/
theorem isPlaneOrientationPreservingAt_shiftIm {s t : ℕ → ℝ → ℝ}
    (h : IsKnotPair n s t) (p : ℂ) :
    IsPlaneOrientationPreservingAt (fun z => ⟨z.re, knotShift n s t z.re z.im⟩) p := by
  refine isPlaneOrientationPreservingAt_of_isotopy
    (fun τ z => ⟨z.re, (1 - τ) * z.im + τ * knotShift n s t z.re z.im⟩) ?_ ?_ ?_ ?_ p
  · have : Continuous fun q : ℝ × ℂ => knotShift n s t q.2.re q.2.im :=
      h.continuous_knotShift.comp ((Complex.continuous_re.comp continuous_snd).prodMk
        (Complex.continuous_im.comp continuous_snd))
    exact Complex.equivRealProdCLM.symm.continuous.comp
      ((Complex.continuous_re.comp continuous_snd).prodMk
      (((continuous_const.sub continuous_fst).mul (Complex.continuous_im.comp continuous_snd)).add
        (continuous_fst.mul this)))
  · intro τ hτ a b e
    simp only [Complex.ext_iff] at e
    obtain ⟨hre, him⟩ := e
    rw [hre] at him
    exact Complex.ext hre ((h.strictMono_mix b.re hτ).injective him)
  · funext z
    simp
  · funext z
    simp

end IsKnotPair

/-- The piecewise affine function through the values `v j` at the increasing nodes `L j`, `j ≤ m`,
constant before the first and after the last. -/
def nodeInterp (L : ℕ → ℝ) (m : ℕ) (v : ℕ → ℝ) (x : ℝ) : ℝ :=
  v 0 + ∑ j ∈ Finset.range m, (v (j + 1) - v j) * segmentFraction (L j) (L (j + 1)) x

theorem continuous_nodeInterp (L : ℕ → ℝ) (m : ℕ) (v : ℕ → ℝ) :
    Continuous (nodeInterp L m v) := by
  unfold nodeInterp segmentFraction
  fun_prop

/-- The interpolation of a difference is the difference of the interpolations. -/
theorem nodeInterp_sub (L : ℕ → ℝ) (m : ℕ) (v w : ℕ → ℝ) (x : ℝ) :
    nodeInterp L m (fun i => v i - w i) x = nodeInterp L m v x - nodeInterp L m w x := by
  have h : ∀ j, (v (j + 1) - w (j + 1) - (v j - w j)) * segmentFraction (L j) (L (j + 1)) x =
      (v (j + 1) - v j) * segmentFraction (L j) (L (j + 1)) x -
        (w (j + 1) - w j) * segmentFraction (L j) (L (j + 1)) x := fun j => by ring
  simp only [nodeInterp, h, Finset.sum_sub_distrib]
  ring

section Nodes

variable {L : ℕ → ℝ} {m : ℕ}

/-- Between two nodes the interpolation mixes the two values. -/
theorem nodeInterp_of_mem (hL : ∀ j < m, L j < L (j + 1)) (v : ℕ → ℝ) {i : ℕ} (hi : i < m) {x : ℝ}
    (hx : x ∈ Icc (L i) (L (i + 1))) :
    nodeInterp L m v x = v i + (v (i + 1) - v i) * ((x - L i) / (L (i + 1) - L i)) := by
  have hmono : ∀ a b, a ≤ b → b ≤ m → L a ≤ L b := fun a b hab hb => by
    induction b, hab using Nat.le_induction with
    | base => rfl
    | succ b _ ih => exact (ih (by omega)).trans (hL b (by omega)).le
  have hterm : ∀ j ∈ Finset.range m,
      (v (j + 1) - v j) * segmentFraction (L j) (L (j + 1)) x =
        (if j < i then v (j + 1) - v j else 0) +
          if j = i then (v (i + 1) - v i) * ((x - L i) / (L (i + 1) - L i)) else 0 := by
    intro j hj
    rw [Finset.mem_range] at hj
    rcases lt_trichotomy j i with h | rfl | h
    · rw [segmentFraction_of_ge (hL j hj) ((hmono _ _ h hi.le).trans hx.1), if_pos h,
        if_neg h.ne, mul_one, add_zero]
    · rw [if_neg (lt_irrefl _), if_pos rfl, zero_add, segmentFraction,
        min_eq_right ((div_le_one (sub_pos.2 (hL j hj))).2 (by linarith [hx.2])),
        max_eq_right (div_nonneg (sub_nonneg.2 hx.1) (sub_pos.2 (hL j hj)).le)]
    · rw [segmentFraction_of_le (hL j hj).le (hx.2.trans (hmono _ _ h hj.le)),
        if_neg (not_lt.2 h.le), if_neg h.ne', mul_zero, add_zero]
  rw [nodeInterp, Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.sum_filter,
    show (Finset.range m).filter (· < i) = Finset.range i by ext j; simp; omega,
    Finset.sum_range_sub (fun j => v j), Finset.sum_ite_eq', if_pos (Finset.mem_range.2 hi)]
  ring

/-- At each point the interpolations are one convex combination of two neighbouring values. -/
theorem exists_nodeInterp_eq (hm : 0 < m) (hL : ∀ j < m, L j < L (j + 1)) (x : ℝ) :
    ∃ i < m, ∃ c ∈ Icc (0 : ℝ) 1, ∀ v,
      nodeInterp L m v x = (1 - c) * v i + c * v (i + 1) := by
  rcases le_or_gt (L m) x with hm' | hm'
  · refine ⟨m - 1, by omega, 1, right_mem_Icc.2 zero_le_one, fun v => ?_⟩
    rw [Nat.sub_add_cancel hm, sub_self, zero_mul, zero_add, one_mul, nodeInterp]
    have : ∀ j ∈ Finset.range m, (v (j + 1) - v j) * segmentFraction (L j) (L (j + 1)) x =
        v (j + 1) - v j := fun j hj => by
      rw [Finset.mem_range] at hj
      have hle : ∀ b, j + 1 ≤ b → b ≤ m → L (j + 1) ≤ L b := fun b hb => by
        induction b, hb using Nat.le_induction with
        | base => exact fun _ => le_rfl
        | succ b _ ih => exact fun hb => (ih (by omega)).trans (hL b (by omega)).le
      rw [segmentFraction_of_ge (hL j hj) ((hle m hj le_rfl).trans hm'), mul_one]
    rw [Finset.sum_congr rfl this, Finset.sum_range_sub (fun j => v j)]
    ring
  rcases le_or_gt (L 0) x with h0 | h0
  · classical
    obtain ⟨hlt, hmin⟩ := And.intro (Nat.find_spec (p := fun j => x < L j) ⟨m, hm'⟩)
      fun k => Nat.find_min (p := fun j => x < L j) ⟨m, hm'⟩ (m := k)
    generalize hj : Nat.find (p := fun j => x < L j) ⟨m, hm'⟩ = j at hlt hmin
    have hjm : j ≤ m := hj ▸ Nat.find_min' _ hm'
    cases j with
    | zero => exact absurd hlt (not_lt.2 h0)
    | succ i =>
      have hi : L i ≤ x := not_lt.1 (hmin i (Nat.lt_succ_self i))
      have hd := sub_pos.2 (hL i (by omega))
      refine ⟨i, by omega, (x - L i) / (L (i + 1) - L i),
        ⟨div_nonneg (sub_nonneg.2 hi) hd.le, (div_le_one hd).2 (by linarith)⟩, fun v => ?_⟩
      rw [nodeInterp_of_mem hL v (by omega) ⟨hi, hlt.le⟩]
      ring
  · refine ⟨0, hm, 0, left_mem_Icc.2 zero_le_one, fun v => ?_⟩
    rw [sub_zero, one_mul, zero_mul, add_zero, nodeInterp, Finset.sum_eq_zero, add_zero]
    intro j hj
    rw [Finset.mem_range] at hj
    have hle : ∀ b, b ≤ j → L 0 ≤ L b := fun b hb => by
      induction b with
      | zero => rfl
      | succ b ih => exact (ih (by omega)).trans (hL b (by omega)).le
    rw [segmentFraction_of_le (hL j hj).le (h0.le.trans (hle j le_rfl)), mul_zero]

/-- Where the values are affine in the nodes the interpolation is affine. -/
theorem nodeInterp_affine (hL : ∀ j < m, L j < L (j + 1)) {v : ℕ → ℝ} {a b : ℕ}
    (hab : a < b) (hb : b ≤ m) {p q : ℝ} (hv : ∀ i, a ≤ i → i ≤ b → v i = p + q * L i) {x : ℝ}
    (hx : x ∈ Icc (L a) (L b)) : nodeInterp L m v x = p + q * x := by
  induction b, hab using Nat.le_induction with
  | base =>
    rw [nodeInterp_of_mem hL v hb hx, hv a le_rfl (Nat.le_succ a),
      hv (a + 1) (Nat.le_succ a) le_rfl]
    have hd : L (a + 1) - L a ≠ 0 := sub_ne_zero.2 (hL a hb).ne'
    field_simp
    ring
  | succ b hab ih =>
    rcases le_total x (L b) with h | h
    · exact ih (by omega) (fun i h1 h2 => hv i h1 (by omega)) ⟨hx.1, h⟩
    · rw [nodeInterp_of_mem hL v (by omega : b < m) ⟨h, hx.2⟩, hv b (by omega) (Nat.le_succ b),
        hv (b + 1) (by omega) le_rfl]
      have hd : L (b + 1) - L b ≠ 0 := sub_ne_zero.2 (hL b (by omega)).ne'
      field_simp
      ring

/-- At a node the interpolation takes its value. -/
theorem nodeInterp_node (hm : 0 < m) (hL : ∀ j < m, L j < L (j + 1)) (v : ℕ → ℝ) {i : ℕ}
    (hi : i ≤ m) : nodeInterp L m v (L i) = v i := by
  rcases hi.lt_or_eq with h | rfl
  · rw [nodeInterp_of_mem hL v h (left_mem_Icc.2 (hL i h).le), sub_self, zero_div, mul_zero,
      add_zero]
  · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' hm
    rw [nodeInterp_of_mem hL v (Nat.lt_succ_self i) (right_mem_Icc.2
      (hL i (Nat.lt_succ_self i)).le),
      div_self (sub_ne_zero.2 (hL i (Nat.lt_succ_self i)).ne')]
    ring

/-- Lists of values at the nodes with the same coincidences give two lists of knots. -/
theorem isKnotPair_nodeInterp (hm : 0 < m) (hL : ∀ j < m, L j < L (j + 1)) {n : ℕ}
    {v w : ℕ → ℕ → ℝ} (h0 : ∀ i ≤ m, v 0 i = 0 ∧ w 0 i = 0)
    (h1 : ∀ i ≤ m, v n i = 1 ∧ w n i = 1)
    (hstep : ∀ j < n, ∀ i ≤ m, (v j i < v (j + 1) i ∧ w j i < w (j + 1) i) ∨
      (v j i = v (j + 1) i ∧ w j i = w (j + 1) i)) :
    IsKnotPair n (fun j => nodeInterp L m (v j)) fun j => nodeInterp L m (w j) := by
  refine ⟨fun j _ => continuous_nodeInterp _ _ _, fun j _ => continuous_nodeInterp _ _ _,
    fun x => ?_, fun x => ?_, fun j hj x => ?_⟩
  all_goals obtain ⟨i, hi, c, hc, he⟩ := exists_nodeInterp_eq hm hL x
  all_goals simp only [he]
  · simp [h0 i hi.le, h0 (i + 1) hi]
  · rw [(h1 i hi.le).1, (h1 i hi.le).2, (h1 (i + 1) hi).1, (h1 (i + 1) hi).2]
    constructor <;> ring
  · have weighted : ∀ {a a' b b' : ℝ}, a < b → a' ≤ b' → c < 1 →
        (1 - c) * a + c * a' < (1 - c) * b + c * b' := fun ha ha' hc1 => by nlinarith [hc.1]
    have weighted' : ∀ {a a' b b' : ℝ}, a ≤ b → a' < b' → 0 < c →
        (1 - c) * a + c * a' < (1 - c) * b + c * b' := fun ha ha' hc1 => by nlinarith [hc.2]
    rcases hstep j hj i hi.le with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;>
      rcases hstep j hj (i + 1) hi with ⟨b1, b2⟩ | ⟨b1, b2⟩
    · rcases hc.2.lt_or_eq with hc1 | rfl
      · exact Or.inl ⟨weighted a1 b1.le hc1, weighted a2 b2.le hc1⟩
      · exact Or.inl ⟨weighted' a1.le b1 one_pos, weighted' a2.le b2 one_pos⟩
    · rcases hc.2.lt_or_eq with hc1 | rfl
      · exact Or.inl ⟨weighted a1 b1.le hc1, weighted a2 b2.le hc1⟩
      · exact Or.inr ⟨by simp [b1], by simp [b2]⟩
    · rcases hc.1.lt_or_eq with hc1 | rfl
      · exact Or.inl ⟨weighted' a1.le b1 hc1, weighted' a2.le b2 hc1⟩
      · exact Or.inr ⟨by simp [a1], by simp [a2]⟩
    · exact Or.inr ⟨by rw [a1, b1], by rw [a2, b2]⟩

end Nodes

namespace IsKnotPair

variable {y : α}

/-- Where the two lists agree the change of variable fixes `[0, 1]`. -/
theorem knotShift_of_eq (h : IsKnotPair n s t) (he : ∀ j ≤ n, s j y = t j y) {x : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) : knotShift n s t y x = x := by
  have key : ∀ j ≤ n, ∑ i ∈ Finset.range j,
      (t (i + 1) y - t i y) * segmentFraction (s i y) (s (i + 1) y) x = min x (s j y) := by
    intro j hj
    induction j with
    | zero => simp [(h.first y).1, hx.1]
    | succ j ih =>
      rw [Finset.sum_range_succ, ih (by omega), ← he j (by omega), ← he (j + 1) hj]
      rcases h.step j (by omega) y with h' | h'
      · rcases le_or_gt x (s j y) with hxs | hxs
        · rw [segmentFraction_of_le h'.1.le hxs, mul_zero, add_zero, min_eq_left hxs,
            min_eq_left (hxs.trans h'.1.le)]
        rcases le_or_gt (s (j + 1) y) x with hxs' | hxs'
        · rw [segmentFraction_of_ge h'.1 hxs', mul_one, min_eq_right hxs.le, min_eq_right hxs']
          ring
        · rw [min_eq_right hxs.le, min_eq_left hxs'.le, segmentFraction,
            min_eq_right ((div_le_one (sub_pos.2 h'.1)).2 (by linarith)),
            max_eq_right (div_nonneg (by linarith) (sub_pos.2 h'.1).le),
            mul_div_cancel₀ _ (sub_pos.2 h'.1).ne']
          ring
      · rw [h'.1, sub_self, zero_mul, add_zero]
  rw [knotShift, key n le_rfl, (h.last y).1, min_eq_right hx.1, min_eq_left hx.2,
    max_eq_right (by linarith [hx.2])]
  ring

end IsKnotPair

end Canon
