import Canon.Lemmas.Links2.Morse.Unfolding
import Canon.Published2.BirthDeath.Unfolding
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Tests for the standard birth–death family

For `s > 0` the function has no critical point, for `s = 0` the origin is the only one and is
degenerate, and for `s < 0` there are exactly two, on the axis of the first coordinate: they are
non-degenerate, and their indices are `k` and `k + 1`.  In one variable the family is `x³/3 - t x`
up to the scale of `x` and of the parameter.
-/

namespace Published2.BirthDeath.UnfoldingSanity

open scoped Manifold ContDiff

variable {n k : ℕ}

/-- A family in three variables. -/
theorem unfolding_two_one (s x y z : ℝ) :
    unfolding 2 1 s !₂[x, y, z] = x ^ 3 + s * x - y ^ 2 + z ^ 2 := by
  simp [unfolding, Fin.sum_univ_two]
  ring

/-- In one variable the family is `x³/3 - t x`, up to the scale. -/
theorem unfolding_zero (x t : ℝ) : ∃ c : ℝ, 0 < c ∧
    x ^ 3 / 3 - t * x = unfolding 0 0 (-(c * t)) (WithLp.toLp 2 fun _ => x / c) := by
  refine ⟨3 ^ (3⁻¹ : ℝ), by positivity, ?_⟩
  have h : ((3 : ℝ) ^ (3⁻¹ : ℝ)) ^ 3 = 3 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  have h0 : (3 : ℝ) ^ (3⁻¹ : ℝ) ≠ 0 := by positivity
  simp only [unfolding, div_pow, h, Finset.univ_eq_empty, Finset.sum_empty, add_zero]
  field_simp
  ring

/-- The family is smooth in the variables and the parameter together. -/
theorem contDiff_unfolding : ContDiff ℝ ∞
    fun q : ℝ × EuclideanSpace ℝ (Fin (n + 1)) => unfolding n k q.1 q.2 :=
  BirthDeath.contDiff_unfolding

/-- The critical points of the members of the family. -/
theorem isCriticalPoint_unfolding_iff {s : ℝ} {x : EuclideanSpace ℝ (Fin (n + 1))} :
    Manifold.IsCriticalPoint (𝓡 (n + 1)) (unfolding n k s) x ↔
      3 * x 0 ^ 2 + s = 0 ∧ ∀ i : Fin n, x i.succ = 0 :=
  BirthDeath.isCriticalPoint_unfolding_iff

/-- For a positive parameter there is no critical point. -/
theorem not_isCriticalPoint_unfolding {s : ℝ} (hs : 0 < s) (x : EuclideanSpace ℝ (Fin (n + 1))) :
    ¬ Manifold.IsCriticalPoint (𝓡 (n + 1)) (unfolding n k s) x :=
  BirthDeath.not_isCriticalPoint_unfolding hs x

/-- For the parameter `0` the origin is the only critical point. -/
theorem isCriticalPoint_unfolding_zero_iff {x : EuclideanSpace ℝ (Fin (n + 1))} :
    Manifold.IsCriticalPoint (𝓡 (n + 1)) (unfolding n k 0) x ↔ x = 0 :=
  BirthDeath.isCriticalPoint_unfolding_zero_iff

/-- It is degenerate. -/
theorem not_isNondegenerateCriticalPointB_unfolding_zero :
    ¬ Manifold.IsNondegenerateCriticalPointB (𝓡 (n + 1)) (unfolding n k 0) 0 :=
  BirthDeath.not_isNondegenerateCriticalPointB_unfolding_zero

/-- For the negative parameter `-3 r²` there are exactly two critical points, at the distance `r`
from the origin on the first axis. -/
theorem isCriticalPoint_unfolding_neg_iff {r : ℝ} {x : EuclideanSpace ℝ (Fin (n + 1))} :
    Manifold.IsCriticalPoint (𝓡 (n + 1)) (unfolding n k (-(3 * r ^ 2))) x ↔
      x = EuclideanSpace.single 0 r ∨ x = EuclideanSpace.single 0 (-r) :=
  BirthDeath.isCriticalPoint_unfolding_neg_iff

/-- Both are non-degenerate. -/
theorem isNondegenerateCriticalPointB_unfolding {s : ℝ} (hs : s ≠ 0)
    {x : EuclideanSpace ℝ (Fin (n + 1))}
    (hx : Manifold.IsCriticalPoint (𝓡 (n + 1)) (unfolding n k s) x) :
    Manifold.IsNondegenerateCriticalPointB (𝓡 (n + 1)) (unfolding n k s) x :=
  BirthDeath.isNondegenerateCriticalPointB_unfolding hs hx

/-- The point with the smaller value has the index `k`. -/
theorem morseIndexB_unfolding (hk : k ≤ n) (s : ℝ) {r : ℝ} (hr : 0 < r) :
    Manifold.morseIndexB (𝓡 (n + 1)) (unfolding n k s) (EuclideanSpace.single 0 r) = k :=
  BirthDeath.morseIndexB_unfolding hk s hr

/-- The point with the larger value has the index `k + 1`. -/
theorem morseIndexB_unfolding_neg (hk : k ≤ n) (s : ℝ) {r : ℝ} (hr : 0 < r) :
    Manifold.morseIndexB (𝓡 (n + 1)) (unfolding n k s) (EuclideanSpace.single 0 (-r)) = k + 1 :=
  BirthDeath.morseIndexB_unfolding_neg hk s hr

end Published2.BirthDeath.UnfoldingSanity
