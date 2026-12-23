import Canon.TangleGeneral.Higher.Proofs.Birth.AcrossScale
import Canon.TangleGeneral.Higher.Proofs.Birth.AlongSet

/-!
# The scales of the contraction along the axis

The labels of a contracted member come from points of the member with the part across the axis
scaled by a factor, which may differ from `1` only while the scale along the axis is `1`.  So at
times given at the vertices the factor falls from `1` to `0` over the first half and the scale
over the second.  The contracted family depends on the centres and scales at the parameters alone.

## Main definitions

* `TangleGeneral.Higher.alongFactor w`, `alongScale w`: the factors and the scales.

## Main results

* `TangleGeneral.Higher.alongScale_eq_one_or_alongFactor_eq_zero`: one moves at a time.
* `TangleGeneral.Higher.alongScale_pushforward`, `alongFactor_pushforward`: naturality.
* `TangleGeneral.Higher.alongSet_congr`: dependence on the values at the parameters.
-/

open Set HigherBord
open scoped ContDiff

noncomputable section

namespace TangleGeneral.Higher

variable {l m : ℕ}

/-- The factors across the axis at the times `w`. -/
def alongFactor (w : Fin (l + 1) → ℝ) : (Fin (l + 1) → ℝ) → ℝ :=
  acrossScale fun i ↦ 2 * w i

/-- The scales along the axis at the times `w`. -/
def alongScale (w : Fin (l + 1) → ℝ) : (Fin (l + 1) → ℝ) → ℝ :=
  acrossScale fun i ↦ 2 * w i - 1

/-- **The factor moves only at scale `1`.** -/
theorem alongScale_eq_one_or_alongFactor_eq_zero (w : Fin (l + 1) → ℝ) (s : ExtSimplex l) :
    alongScale w s.1 = 1 ∨ alongFactor w s.1 = 0 := by
  simp only [alongScale, alongFactor, acrossScale, mul_sub, mul_one, Finset.sum_sub_distrib, s.2,
    mul_left_comm _ (2 : ℝ), ← Finset.mul_sum]
  rcases le_total (2 * ∑ i, s.1 i * w i) 1 with h | h
  · exact Or.inl (by simp [Real.smoothTransition.zero_of_nonpos (sub_nonpos.2 h)])
  · exact Or.inr (by simp [Real.smoothTransition.one_of_one_le h])

/-- **The factors commute with maps of vertices.** -/
theorem alongFactor_pushforward (w : Fin (l + 1) → ℝ) (f : Fin (m + 1) → Fin (l + 1)) :
    alongFactor (w ∘ f) = alongFactor w ∘ ExtSimplex.pushforward f :=
  acrossScale_pushforward (fun i ↦ 2 * w i) f

/-- **So do the scales.** -/
theorem alongScale_pushforward (w : Fin (l + 1) → ℝ) (f : Fin (m + 1) → Fin (l + 1)) :
    alongScale (w ∘ f) = alongScale w ∘ ExtSimplex.pushforward f :=
  acrossScale_pushforward (fun i ↦ 2 * w i - 1) f

/-- At the times `0` both are `1`. -/
theorem alongScale_zero (s : ExtSimplex l) :
    alongScale (fun _ ↦ 0) s.1 = 1 ∧ alongFactor (fun _ ↦ 0) s.1 = 1 := by
  constructor <;>
    simp [alongScale, alongFactor, acrossScale, s.2,
      Real.smoothTransition.zero_of_nonpos (show (-1 : ℝ) ≤ 0 by norm_num),
      Real.smoothTransition.zero]

/-- **At the times `1` the scale along the axis is `0`.** -/
theorem alongScale_one (s : ExtSimplex l) : alongScale (fun _ ↦ 1) s.1 = 0 := by
  have e : (fun _ : Fin (l + 1) ↦ (2 : ℝ) * 1 - 1) = fun _ ↦ 1 := by norm_num
  rw [alongScale, e, acrossScale_one]

variable {k n : ℕ} {p : Fin (n + 1)} {K' : Fin (k + (n + 1)) → ℕ}
  {J : ∀ i, IntSimplex (K' i) l} {ζ ζ' T T' : (Fin (l + 1) → ℝ) → ℝ}

/-- **The contracted family depends on the values at the parameters alone.** -/
theorem alongSet_congr (M : Set (Total 0 (k + (n + 1)) l))
    (hζ : ∀ s : ExtSimplex l, ζ s.1 = ζ' s.1) (hT : ∀ s : ExtSimplex l, T s.1 = T' s.1) :
    alongSet p M ζ T J = alongSet p M ζ' T' J :=
  Set.ext fun z ↦ by simp [alongSet, hζ, hT]

end TangleGeneral.Higher
