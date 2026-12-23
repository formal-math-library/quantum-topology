import Canon.Topology.Knot.Kontsevich.TwoLoop
import Canon.Topology.Knot.Kontsevich.Morse.MorseKnot.Sanity

noncomputable section

namespace ParametrizedKnot

/-- A chord whose two endpoints both run downwards counts `2`. -/
theorem descendingCount_both (f : ParametrizedKnot) (θ θ' : ℝ) (h : deriv f.height θ < 0)
    (h' : deriv f.height θ' < 0) : f.descendingCount ![(θ, θ')] = 2 := by
  simp [descendingCount, h, h']

/-- An ascending endpoint and a critical endpoint count `0`. -/
theorem descendingCount_ascending_critical (f : ParametrizedKnot) (θ θ' : ℝ)
    (h : 0 < deriv f.height θ) (h' : deriv f.height θ' = 0) :
    f.descendingCount ![(θ, θ')] = 0 := by
  simp [descendingCount, h.not_gt, h']

/-- `(-1)^{#P↓}` is the sign `∏_j s(θ_j) s(θ'_j)` in the weight `pairingWeight` of `P`. -/
theorem neg_one_pow_descendingCount (f : ParametrizedKnot) {m : ℕ} (P : Fin m → ℝ × ℝ) :
    (-1 : ℂ) ^ f.descendingCount P = ∏ j, (if deriv f.height (P j).1 < 0 then -1 else 1) *
      (if deriv f.height (P j).2 < 0 then -1 else 1) := by
  rw [descendingCount, ← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [pow_add]
  split_ifs <;> simp

section DescendingCountExamples

open Real

/-- Along the trefoil `t = sin 3θ` the height has derivative `3 cos 3θ`. -/
theorem deriv_height_trefoil (θ : ℝ) : deriv trefoil.height θ = 3 * cos (3 * θ) := by
  have h : HasDerivAt trefoil.height (3 * cos (3 * θ)) θ := by
    rw [height_trefoil]
    convert ((hasDerivAt_id' (x := θ)).const_mul 3).sin using 1
    ring
  exact h.deriv

/-- On the trefoil the level `t = 0` meets the knot at `θ = kπ/3`; at `θ = π/3` and `θ = π` the
knot runs downwards, so the chord joining these two points has `#P↓ = 2`. -/
theorem descendingCount_trefoil_both : trefoil.descendingCount ![(π / 3, π)] = 2 := by
  have h1 : deriv trefoil.height (π / 3) < 0 := by
    rw [deriv_height_trefoil, show 3 * (π / 3) = π by ring, cos_pi]
    norm_num
  have h2 : deriv trefoil.height π < 0 := by
    rw [deriv_height_trefoil, show 3 * π = π + 2 * π by ring, cos_add_two_pi, cos_pi]
    norm_num
  simp [descendingCount, h1, h2]

/-- The chord of the trefoil at level `t = 0` joining `θ = 0`, where the knot runs upwards, to
`θ = π/3`, where it runs downwards, has `#P↓ = 1`. -/
theorem descendingCount_trefoil_mixed : trefoil.descendingCount ![(0, π / 3)] = 1 := by
  have h1 : ¬ deriv trefoil.height 0 < 0 := by
    rw [deriv_height_trefoil, mul_zero, cos_zero]
    norm_num
  have h2 : deriv trefoil.height (π / 3) < 0 := by
    rw [deriv_height_trefoil, show 3 * (π / 3) = π by ring, cos_pi]
    norm_num
  simp [descendingCount, h1, h2]

/-- An upward point and a maximum of the trefoil (`θ = 0` and `θ = π/6`) count `0`: a critical
point is not a descending point. -/
theorem descendingCount_trefoil_ascending_critical :
    trefoil.descendingCount ![(0, π / 6)] = 0 := by
  have h1 : ¬ deriv trefoil.height 0 < 0 := by
    rw [deriv_height_trefoil, mul_zero, cos_zero]
    norm_num
  have h2 : ¬ deriv trefoil.height (π / 6) < 0 := by
    rw [deriv_height_trefoil, show 3 * (π / 6) = π / 2 by ring, cos_pi_div_two]
    norm_num
  simp [descendingCount, h1, h2]

/-- Two chords on the trefoil, at the levels `t = 0` and `t = 1/2`: the points of parameters `0`
and `π/3` have the height `0`, those of parameters `π/18` and `5π/18` the height `1/2`. -/
theorem height_trefoil_chords_two :
    trefoil.height 0 = 0 ∧ trefoil.height (π / 3) = 0 ∧
      trefoil.height (π / 18) = 1 / 2 ∧ trefoil.height (5 * π / 18) = 1 / 2 := by
  simp only [height_trefoil]
  refine ⟨by simp, ?_, ?_, ?_⟩
  · rw [show 3 * (π / 3) = π by ring, sin_pi]
  · rw [show 3 * (π / 18) = π / 6 by ring, sin_pi_div_six]
  · rw [show 3 * (5 * π / 18) = π - π / 6 by ring, sin_pi_sub, sin_pi_div_six]

/-- That pairing has `#P↓ = 2`: on each of its two chords one endpoint runs upwards and the other
downwards. -/
theorem descendingCount_trefoil_two :
    trefoil.descendingCount ![(0, π / 3), (π / 18, 5 * π / 18)] = 2 := by
  have hπ := pi_pos
  have h1 : ¬ deriv trefoil.height 0 < 0 := by
    rw [deriv_height_trefoil, mul_zero, cos_zero]
    norm_num
  have h2 : deriv trefoil.height (π / 3) < 0 := by
    rw [deriv_height_trefoil, show 3 * (π / 3) = π by ring, cos_pi]
    norm_num
  have h3 : ¬ deriv trefoil.height (π / 18) < 0 := by
    rw [deriv_height_trefoil, show 3 * (π / 18) = π / 6 by ring, cos_pi_div_six, not_lt]
    positivity
  have h4 : deriv trefoil.height (5 * π / 18) < 0 := by
    rw [deriv_height_trefoil, show 3 * (5 * π / 18) = π - π / 6 by ring, cos_pi_sub,
      cos_pi_div_six]
    have := sqrt_pos.2 (show (0 : ℝ) < 3 by norm_num)
    linarith
  simp [descendingCount, Fin.sum_univ_two, h1, h2, h3, h4]

/-- The pairs are unordered: exchanging the two points of every chord does not change `#P↓`. -/
theorem descendingCount_swap (f : ParametrizedKnot) {m : ℕ} (P : Fin m → ℝ × ℝ) :
    f.descendingCount (fun j => (P j).swap) = f.descendingCount P := by
  simp only [descendingCount, Prod.fst_swap, Prod.snd_swap]
  exact Finset.sum_congr rfl fun j _ => add_comm _ _

/-- Renumbering the chords does not change `#P↓`. -/
theorem descendingCount_comp_perm (f : ParametrizedKnot) {m : ℕ} (P : Fin m → ℝ × ℝ)
    (σ : Equiv.Perm (Fin m)) : f.descendingCount (P ∘ σ) = f.descendingCount P := by
  simp only [descendingCount, Function.comp_apply]
  exact Equiv.sum_comp σ fun j => (if deriv f.height (P j).1 < 0 then 1 else 0) +
    if deriv f.height (P j).2 < 0 then 1 else 0

/-- `#P↓` is at most the number `2m` of endpoints. -/
theorem descendingCount_le (f : ParametrizedKnot) {m : ℕ} (P : Fin m → ℝ × ℝ) :
    f.descendingCount P ≤ 2 * m := by
  calc f.descendingCount P ≤ ∑ _j : Fin m, 2 := Finset.sum_le_sum fun j _ => by
        split_ifs <;> norm_num
    _ = 2 * m := by simp [mul_comm]

/-- `#P↓` is the number of endpoints, among the `2m` listed ones, at which the height decreases. -/
theorem descendingCount_eq_card (f : ParametrizedKnot) {m : ℕ} (P : Fin m → ℝ × ℝ) :
    f.descendingCount P = Nat.card {x : Fin m × Bool //
      deriv f.height (if x.2 then (P x.1).1 else (P x.1).2) < 0} := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter, Fintype.sum_prod_type,
    descendingCount]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Fintype.sum_bool]
  simp

/-- The flat circle has no descending point: `#P↓ = 0` for every family of chords. -/
theorem descendingCount_standardCircle {m : ℕ} (P : Fin m → ℝ × ℝ) :
    standardCircle.descendingCount P = 0 := by
  simp [descendingCount, height_standardCircle]

end DescendingCountExamples

end ParametrizedKnot
