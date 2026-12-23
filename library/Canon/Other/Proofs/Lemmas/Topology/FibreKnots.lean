import Canon.Other.Proofs.Lemmas.Topology.Plane.KnotMap
import Mathlib.Topology.Order.IntermediateValue

/-!
# Changes of a line in a fibre

The root of a family of increasing functions of one variable depends continuously on the
parameter. So two lists of knots with the same coincidences, depending on a parameter, give a
homeomorphism of the product with the line which moves only the fibre coordinate, carries knots to
knots and is the identity outside the interval of the knots.

## Main results

* `Canon.exists_continuous_zero`: continuous roots;
* `Canon.IsKnotPair.exists_fibreShift`: the homeomorphism of knots in an interval `[a, b]`.
-/

noncomputable section

open Set Filter Topology Function

namespace Canon

variable {α : Type*} [TopologicalSpace α]

/-- The root of a family of increasing functions with roots is continuous. -/
theorem exists_continuous_zero {F : α → ℝ → ℝ} (hF : ∀ t, Continuous fun x => F x t)
    (hmono : ∀ x, StrictMono (F x)) (hroot : ∀ x, ∃ t, F x t = 0) :
    ∃ r : α → ℝ, Continuous r ∧
      ∀ x t, (F x t < 0 ↔ t < r x) ∧ (F x t = 0 ↔ t = r x) ∧ (0 < F x t ↔ r x < t) := by
  choose r hr using hroot
  have key : ∀ x t, (F x t < 0 ↔ t < r x) ∧ (F x t = 0 ↔ t = r x) ∧ (0 < F x t ↔ r x < t) :=
    fun x t => by
      rw [← hr x]
      exact ⟨(hmono x).lt_iff_lt, (hmono x).injective.eq_iff, (hmono x).lt_iff_lt⟩
  refine ⟨r, continuous_iff_continuousAt.2 fun x =>
      tendsto_order.2 ⟨fun c hc => ?_, fun c hc => ?_⟩,
    key⟩
  · exact ((isOpen_lt (hF c) continuous_const).eventually_mem ((key x c).1.2 hc)).mono
      fun y hy => (key y c).1.1 hy
  · exact ((isOpen_lt continuous_const (hF c)).eventually_mem ((key x c).2.2.2 hc)).mono
      fun y hy => (key y c).2.2.1 hy

/-- Knots in `[a, b]` with the same coincidences in both lists give a fibrewise homeomorphism,
increasing in each fibre, carrying knots to knots, keeping what is outside `(a, b)` and keeping
every fibre in which the lists agree; in two fibres with the same knots it is the same. -/
theorem IsKnotPair.exists_fibreShift {n : ℕ} {s t : ℕ → α → ℝ} {a b : ℝ} (hab : a < b)
    (h : IsKnotPair n (fun j y => (s j y - a) / (b - a)) fun j y => (t j y - a) / (b - a)) :
    ∃ L : α × ℝ ≃ₜ α × ℝ, (∀ p, (L p).1 = p.1) ∧
      (∀ y, StrictMono fun x => (L (y, x)).2) ∧ (∀ y, ∀ j ≤ n, (L (y, s j y)).2 = t j y) ∧
      (∀ p : α × ℝ, p.2 ≤ a ∨ b ≤ p.2 → L p = p) ∧
      (∀ y, (∀ j ≤ n, s j y = t j y) → ∀ x, L (y, x) = (y, x)) ∧
      ∀ y y', (∀ j ≤ n, s j y = s j y' ∧ t j y = t j y') →
        ∀ x, (L (y, x)).2 = (L (y', x)).2 := by
  have hd : 0 < b - a := sub_pos.2 hab
  set S : ℕ → α → ℝ := fun j y => (s j y - a) / (b - a)
  set T : ℕ → α → ℝ := fun j y => (t j y - a) / (b - a)
  set g : α → ℝ → ℝ := fun y x => a + (b - a) * knotShift n S T y ((x - a) / (b - a))
  have hmono : ∀ y, StrictMono (g y) := fun y x x' hx =>
    add_lt_add_right (mul_lt_mul_of_pos_left
      (h.knotShift_strictMono y (div_lt_div_of_pos_right (by linarith) hd)) hd) a
  have hout : ∀ y x, x ≤ a ∨ b ≤ x → g y x = x := fun y x hx => by
    have e0 : ∀ z, z ≤ 0 ∨ 1 ≤ z → knotShift n S T y z = z := fun z hz => by
      have hsum : ∀ w, knotShift n S T y w - (min w 0 + max (w - 1) 0) =
          ∑ j ∈ Finset.range n, (T (j + 1) y - T j y) * segmentFraction (S j y) (S (j + 1) y) w :=
        fun w => by rw [knotShift]; ring
      have hle : ∀ j, j < n → S j y ≤ S (j + 1) y := fun j hj => h.left_le y (Nat.le_succ j) hj
      rcases hz with hz | hz
      · rw [knotShift, min_eq_left hz, max_eq_right (by linarith), Finset.sum_eq_zero, add_zero,
          add_zero]
        intro j hj
        rw [segmentFraction_of_le (hle j (Finset.mem_range.1 hj))
          (hz.trans (h.left_mem y (Finset.mem_range.1 hj).le).1), mul_zero]
      · have h1 := h.knotShift_knot y le_rfl
        rw [show S n y = 1 from (h.last y).1, show T n y = 1 from (h.last y).2] at h1
        have key : ∀ j ∈ Finset.range n,
            (T (j + 1) y - T j y) * segmentFraction (S j y) (S (j + 1) y) z =
              (T (j + 1) y - T j y) * segmentFraction (S j y) (S (j + 1) y) 1 := fun j hj => by
          have hj' := Finset.mem_range.1 hj
          rcases h.step j hj' y with h' | h'
          · rw [segmentFraction_of_ge h'.1 ((h.left_mem y hj').2.trans hz),
              segmentFraction_of_ge h'.1 (h.left_mem y hj').2]
          · rw [show T (j + 1) y - T j y = 0 by simp [h'.2], zero_mul, zero_mul]
        have h2 := hsum z
        rw [Finset.sum_congr rfl key, ← hsum 1, h1, min_eq_right (by linarith),
          max_eq_left (by linarith)] at h2
        norm_num at h2
        linarith
    simp only [g]
    rw [e0 _ (hx.imp (fun hx => div_nonpos_of_nonpos_of_nonneg (by linarith) hd.le)
      fun hx => (one_le_div hd).2 (by linarith))]
    field_simp
    ring
  have hc : Continuous fun p : α × ℝ => g p.1 p.2 :=
    continuous_const.add (continuous_const.mul (h.continuous_knotShift.comp
      (continuous_fst.prodMk ((continuous_snd.sub continuous_const).div_const _))))
  have hsurj : ∀ y, Surjective (g y) := fun y => by
    refine (hc.comp (Continuous.prodMk_right y)).surjective ?_ ?_
    · exact tendsto_id.congr' ((eventually_ge_atTop b).mono fun x hx => (hout y x (.inr hx)).symm)
    · exact tendsto_id.congr' ((eventually_le_atBot a).mono fun x hx => (hout y x (.inl hx)).symm)
  obtain ⟨r, hr, hroot⟩ := exists_continuous_zero (α := α × ℝ) (F := fun p x => g p.1 x - p.2)
    (fun x => ((hc.comp (continuous_fst.prodMk continuous_const))).sub continuous_snd)
    (fun p _ _ hx => sub_lt_sub_right (hmono p.1 hx) _)
    fun p => let ⟨x, hx⟩ := hsurj p.1 p.2; ⟨x, sub_eq_zero.2 hx⟩
  let L : α × ℝ ≃ₜ α × ℝ :=
    { toFun := fun p => (p.1, g p.1 p.2)
      invFun := fun p => (p.1, r p)
      left_inv := fun p => by
        simp only
        rw [← (hroot (p.1, g p.1 p.2) p.2).2.1.1 (sub_self _)]
      right_inv := fun p => by
        simp only
        rw [sub_eq_zero.1 ((hroot p (r p)).2.1.2 rfl)]
      continuous_toFun := continuous_fst.prodMk hc
      continuous_invFun := continuous_fst.prodMk hr }
  refine ⟨L, fun _ => rfl, hmono, fun y j hj => ?_, fun p hp => Prod.ext rfl (hout _ _ hp),
    fun y he x => ?_, fun y y' he x => ?_⟩
  · show g y (s j y) = t j y
    simp only [g]
    rw [show (s j y - a) / (b - a) = S j y from rfl, h.knotShift_knot y hj,
      mul_div_cancel₀ _ hd.ne']
    ring
  · refine Prod.ext rfl ?_
    rcases le_or_gt x a with hx | hx
    · exact hout y x (.inl hx)
    rcases le_or_gt b x with hx' | hx'
    · exact hout y x (.inr hx')
    show g y x = x
    simp only [g]
    rw [h.knotShift_of_eq (fun j hj => by simp [S, T, he j hj])
      ⟨div_nonneg (by linarith) hd.le, (div_le_one hd).2 (by linarith)⟩, mul_div_cancel₀ _ hd.ne']
    ring
  · show g y x = g y' x
    simp only [g, knotShift]
    rw [Finset.sum_congr rfl fun j hj => ?_]
    have hj' := Finset.mem_range.1 hj
    simp [S, T, he j hj'.le, he (j + 1) hj']

end Canon
