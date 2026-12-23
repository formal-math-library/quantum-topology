import Canon.Published2.PolynomialTrefoil
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Topology.Maps.Proper.CompactlyGenerated
import Mathlib.Tactic.LinearCombination

/-!
# Tests for the polynomial trefoil

Seen from above the curve has three crossings, and along the curve under- and overcrossings
alternate. So its diagram is the standard diagram of a trefoil.
-/

namespace Published2.PolynomialTrefoilSanity

open scoped ContDiff

/-- The curve is smooth. -/
theorem contDiff_polynomialTrefoil : ContDiff ℝ ∞ polynomialTrefoil := by
  refine contDiff_euclidean.2 fun i => ?_
  fin_cases i
  · exact (contDiff_id.pow 3).sub (contDiff_const.mul contDiff_id)
  · exact (contDiff_id.pow 4).sub (contDiff_const.mul (contDiff_id.pow 2))
  · exact (contDiff_id.pow 5).sub (contDiff_const.mul contDiff_id)

/-- The velocity of the curve. -/
theorem deriv_polynomialTrefoil (t : ℝ) :
    deriv polynomialTrefoil t = !₂[3 * t ^ 2 - 3, 4 * t ^ 3 - 8 * t, 5 * t ^ 4 - 10] := by
  have hd (i : Fin 3) :
      HasDerivAt (fun s => polynomialTrefoil s i) (deriv polynomialTrefoil t i) t :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt t
      (contDiff_polynomialTrefoil.differentiable (by simp) t).hasDerivAt
  ext i
  fin_cases i
  · exact ((hd 0).unique ((hasDerivAt_pow 3 t).sub ((hasDerivAt_id t).const_mul 3))).trans
      (by simp)
  · exact ((hd 1).unique ((hasDerivAt_pow 4 t).sub ((hasDerivAt_pow 2 t).const_mul 4))).trans
      (by simp; ring)
  · exact ((hd 2).unique ((hasDerivAt_pow 5 t).sub ((hasDerivAt_id t).const_mul 10))).trans
      (by simp)

/-- The velocity vanishes nowhere. -/
theorem deriv_polynomialTrefoil_ne_zero (t : ℝ) : deriv polynomialTrefoil t ≠ 0 := by
  intro h
  rw [deriv_polynomialTrefoil] at h
  have h0 : 3 * t ^ 2 - 3 = 0 := congrArg (· 0) h
  have h1 : 4 * t ^ 3 - 8 * t = 0 := congrArg (· 1) h
  have h2 : t ^ 2 = 1 := by linarith
  have h3 : 4 * (t ^ 2) ^ 2 - 8 * t ^ 2 = 0 := by linear_combination t * h1
  rw [h2] at h3
  norm_num at h3

/-- Seen from above the curve has three crossings. -/
theorem crossing_iff {s t : ℝ} (h : s < t) :
    polynomialTrefoil s 0 = polynomialTrefoil t 0 ∧ polynomialTrefoil s 1 = polynomialTrefoil t 1 ↔
      s = -((√6 + √2) / 2) ∧ t = (√6 - √2) / 2 ∨ s = -√3 ∧ t = √3 ∨
        s = -((√6 - √2) / 2) ∧ t = (√6 + √2) / 2 := by
  have h2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h6 : √6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have hx : polynomialTrefoil s 0 = polynomialTrefoil t 0 ↔ s ^ 2 + s * t + t ^ 2 = 3 := by
    show s ^ 3 - 3 * s = t ^ 3 - 3 * t ↔ _
    exact ⟨fun e => mul_left_cancel₀ (sub_ne_zero.2 h.ne) (by linear_combination e),
      fun e => by linear_combination (s - t) * e⟩
  have hy : polynomialTrefoil s 1 = polynomialTrefoil t 1 ↔ s + t = 0 ∨ s ^ 2 + t ^ 2 = 4 := by
    show s ^ 4 - 4 * s ^ 2 = t ^ 4 - 4 * t ^ 2 ↔ _
    rw [← sub_eq_zero (a := s ^ 2 + t ^ 2), ← mul_eq_zero]
    exact ⟨fun e => mul_left_cancel₀ (sub_ne_zero.2 h.ne) (by linear_combination e),
      fun e => by linear_combination (s - t) * e⟩
  rw [hx, hy]
  constructor
  · rintro ⟨e, h0 | h4⟩
    · have ht : t = √3 := (sq_eq_sq₀ (by linarith) (Real.sqrt_nonneg 3)).1
        (by linear_combination e - s * h0 - h3)
      exact Or.inr (Or.inl ⟨by linarith, ht⟩)
    · have hd : t - s = √6 := (sq_eq_sq₀ (by linarith) (Real.sqrt_nonneg 6)).1
        (by linear_combination 3 * h4 - 2 * e - h6)
      rcases sq_eq_sq_iff_eq_or_eq_neg.1 (show (s + t) ^ 2 = √2 ^ 2 by
        linear_combination 2 * e - h4 - h2) with hs | hs
      · exact Or.inr (Or.inr ⟨by linarith, by linarith⟩)
      · exact Or.inl ⟨by linarith, by linarith⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact ⟨by linear_combination (h6 + 3 * h2) / 4, Or.inr (by linear_combination (h6 + h2) / 2)⟩
    · exact ⟨by linear_combination h3, Or.inl (by ring)⟩
    · exact ⟨by linear_combination (h6 + 3 * h2) / 4, Or.inr (by linear_combination (h6 + h2) / 2)⟩

/-- Along the curve undercrossings and overcrossings alternate: at the three crossings the later
point is above, below and above the earlier one. -/
theorem height_crossing :
    polynomialTrefoil ((√6 - √2) / 2) 2 - polynomialTrefoil (-((√6 + √2) / 2)) 2 = √6 ∧
      polynomialTrefoil (√3) 2 - polynomialTrefoil (-√3) 2 = -2 * √3 ∧
      polynomialTrefoil ((√6 + √2) / 2) 2 - polynomialTrefoil (-((√6 - √2) / 2)) 2 = √6 := by
  have h2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h6 : √6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have hz (t : ℝ) : polynomialTrefoil t 2 = t ^ 5 - 10 * t := rfl
  simp only [hz]
  refine ⟨?_, by linear_combination 2 * √3 * (√3 ^ 2 + 3) * h3, ?_⟩
  all_goals linear_combination (√6 * (√6 ^ 2 + 6 + 10 * √2 ^ 2) * h6 +
    √6 * (60 + 5 * (√2 ^ 2 + 2)) * h2) / 16

/-- The crossings are positive: the velocities above and below, seen from above, form a positive
basis of the plane. -/
theorem crossing_pos : ∀ p ∈ [((√6 - √2) / 2, -((√6 + √2) / 2)), (-√3, √3),
    ((√6 + √2) / 2, -((√6 - √2) / 2))],
    0 < deriv polynomialTrefoil p.1 0 * deriv polynomialTrefoil p.2 1 -
      deriv polynomialTrefoil p.1 1 * deriv polynomialTrefoil p.2 0 := by
  have h2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h6 : √6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have hd (s t : ℝ) : deriv polynomialTrefoil s 0 * deriv polynomialTrefoil t 1 -
      deriv polynomialTrefoil s 1 * deriv polynomialTrefoil t 0 =
      (3 * s ^ 2 - 3) * (4 * t ^ 3 - 8 * t) - (4 * s ^ 3 - 8 * s) * (3 * t ^ 2 - 3) := by
    rw [deriv_polynomialTrefoil, deriv_polynomialTrefoil]
    rfl
  have key {s t : ℝ} (h : s * t = -1) (h' : s ^ 2 + t ^ 2 = 4) : (3 * s ^ 2 - 3) *
      (4 * t ^ 3 - 8 * t) - (4 * s ^ 3 - 8 * s) * (3 * t ^ 2 - 3) = 24 * (s - t) := by
    linear_combination 12 * (t - s) * (s * t) * h - 12 * (t - s) * h'
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true, hd]
  refine ⟨?_, ?_, ?_⟩
  · rw [key (by linear_combination (h2 - h6) / 4) (by linear_combination (h2 + h6) / 2)]
    ring_nf
    positivity
  · refine lt_of_lt_of_eq (by positivity : 0 < 48 * √3) ?_
    linear_combination -24 * √3 ^ 3 * h3
  · rw [key (by linear_combination (h2 - h6) / 4) (by linear_combination (h2 + h6) / 2)]
    ring_nf
    positivity

/-- The curve has no double point. -/
theorem polynomialTrefoil_injective : Function.Injective polynomialTrefoil := by
  have key {s t : ℝ} (h : s < t) : polynomialTrefoil s ≠ polynomialTrefoil t := fun e => by
    have h6 : 0 < √6 := by positivity
    have h3 : 0 < √3 := by positivity
    obtain ⟨h1, h2, h4⟩ := height_crossing
    have hz : polynomialTrefoil s 2 = polynomialTrefoil t 2 := congrArg (· 2) e
    rcases (crossing_iff h).1 ⟨congrArg (· 0) e, congrArg (· 1) e⟩ with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> linarith
  intro s t e
  rcases lt_trichotomy s t with h | h | h
  exacts [absurd e (key h), h, absurd e.symm (key h)]

/-- The curve leaves every bounded set at both ends, so it is a closed subset of the space. -/
theorem isClosedEmbedding_polynomialTrefoil : Topology.IsClosedEmbedding polynomialTrefoil := by
  have hp : IsProperMap polynomialTrefoil := by
    refine isProperMap_iff_tendsto_cocompact.2 ⟨contDiff_polynomialTrefoil.continuous, ?_⟩
    rw [← Metric.cobounded_eq_cocompact, ← Metric.cobounded_eq_cocompact,
      ← tendsto_norm_atTop_iff_cobounded]
    refine Filter.tendsto_atTop_mono (fun t => ?_)
      (Filter.tendsto_atTop_add_const_right _ (-2) tendsto_norm_cobounded_atTop)
    refine le_trans ?_ (PiLp.norm_apply_le (polynomialTrefoil t) 0)
    show ‖t‖ + -2 ≤ ‖t ^ 3 - 3 * t‖
    rw [show t ^ 3 - 3 * t = t * (t ^ 2 - 3) by ring, norm_mul]
    rcases le_total 2 ‖t‖ with h | h
    · have h1 : 1 ≤ ‖t ^ 2 - 3‖ := by
        refine le_trans ?_ (le_abs_self _)
        rw [← sq_abs, ← Real.norm_eq_abs]
        nlinarith
      nlinarith [norm_nonneg t]
    · exact le_trans (by linarith) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  exact .of_continuous_injective_isClosedMap contDiff_polynomialTrefoil.continuous
    polynomialTrefoil_injective hp.isClosedMap

end Published2.PolynomialTrefoilSanity
