import Canon.Skein.Curves
import Canon.Skein.Surfaces
import Mathlib.Analysis.InnerProductSpace.PiL2

namespace Canon.Skein

/-- [Bullock–Przytycki §5.1, Lemma 5.3 (cited in-text as ⸢Lemma 3⸣)] An elementary
vector-length lemma: for `v1, v2, w1, w2 ∈ ℝⁿ` with `v1 + w1 = v2 + w2` and `v1 ≠ v2`, one of
`v1 + w2` or `v2 + w1` is strictly longer (Euclidean norm) than `v1 + w1`. -/
theorem norm_lt_norm_add_of_add_eq_add_of_ne {n : ℕ}
    (v1 v2 w1 w2 : EuclideanSpace ℝ (Fin n)) (h : v1 + w1 = v2 + w2) (hv : v1 ≠ v2) :
    ‖v1 + w1‖ < ‖v1 + w2‖ ∨ ‖v1 + w1‖ < ‖v2 + w1‖ := by
  sorry

end Canon.Skein
