/-
Framed string tangles in a ball.
-/
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.TangentCone.Defs
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Framed string tangles in a ball

A string tangle is a tangle without closed components: finitely many disjoint arcs that run through
a ball from boundary to boundary.  It is framed if every string carries a parallel string, which is
given by a field of vectors along it.

## Main definition

* `Published2.StringTangle B k`: the framed `k`-string tangles in the ball `B`.
-/

open Set
open scoped ContDiff

namespace Published2

/-- A **framed `k`-string tangle** in the ball `B` of `ℝ³`: `k` disjoint smooth arcs in `B`, each
with a field of vectors along it that is nowhere tangent to the arc.  The arcs meet the boundary of
`B` only in their ends; there they cross it, and the vectors of the field are tangent to it.

See more: standard textbooks
Convention: the arcs are oriented and parametrised by `[0, 1]`; the ball may have edges, away from the ends, and may be any set with a tangent half-space at each end. -/
structure StringTangle (B : Set (EuclideanSpace ℝ (Fin 3))) (k : ℕ) where
  /-- The strings, of which only the parts at the parameters in `[0, 1]` matter. -/
  string : Fin k → ℝ → EuclideanSpace ℝ (Fin 3)
  /-- The vectors along the strings. -/
  framing : Fin k → ℝ → EuclideanSpace ℝ (Fin 3)
  contDiff_string : ∀ i, ContDiff ℝ ∞ (string i)
  contDiff_framing : ∀ i, ContDiff ℝ ∞ (framing i)
  string_injective : ∀ i j, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
    string i s = string j t → i = j ∧ s = t
  linearIndependent : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1,
    LinearIndependent ℝ ![deriv (string i) t, framing i t]
  string_mem_interior : ∀ i, ∀ t ∈ Ioo (0 : ℝ) 1, string i t ∈ interior B
  string_mem : ∀ i, ∀ t ∈ ({0, 1} : Set ℝ), string i t ∈ B
  transverse : ∀ i, ∀ t ∈ ({0, 1} : Set ℝ), ∃ l : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ,
    posTangentConeAt B (string i t) = {w | 0 ≤ l w} ∧ l (deriv (string i) t) ≠ 0 ∧
      l (framing i t) = 0

end Published2
