import Canon.TangleGeneral.Values.Proofs.ForcedUnits.PlaneGrid
import Canon.Lemmas.Bordism.Higher.IntSimplex
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Graphs and fixed intervals in the plane

The graph of a family of smooth heights over the space direction is a family of paths.  Intervals
with given ends are a constant family, and a smooth weight runs from zero to one along an edge.

## Main definitions

* `TangleGeneral.Values.fixedIntervals`: intervals with given ends.
* `TangleGeneral.Values.edgeWeight`: the weight along an edge.
* `TangleGeneral.Values.graphPath`: the graph of heights.
-/

open CategoryTheory HigherBord
open scoped ContDiff

noncomputable section

namespace TangleGeneral.Values

variable {l n : ℕ}

/-- A constant family of intervals with the given ends. -/
def fixedIntervals (lo hi : Fin (n + 1) → ℝ) (h : ∀ i, lo i < hi i) (hlo : Monotone lo)
    (hhi : Monotone hi) (l : ℕ) : IntSimplex n l where
  a i _ := lo i
  b i _ := hi i
  smooth_a _ := ExtSimplex.isSmooth_const _
  smooth_b _ := ExtSimplex.isSmooth_const _
  lt i _ := h i
  a_mono _ _ hij _ := hlo hij
  b_mono _ _ hij _ := hhi hij

/-- The weight of the far vertex of an edge, made smooth between zero and one. -/
def edgeWeight (x : Fin 2 → ℝ) : ℝ :=
  Real.smoothTransition (x 1)

/-- It is smooth. -/
theorem contDiff_edgeWeight : ContDiff ℝ ∞ edgeWeight :=
  Real.smoothTransition.contDiff.comp (contDiff_apply ℝ ℝ 1)

/-- It lies between zero and one. -/
theorem edgeWeight_mem (x : Fin 2 → ℝ) : 0 ≤ edgeWeight x ∧ edgeWeight x ≤ 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

/-- Its values at the two vertices. -/
theorem edgeWeight_vertex :
    edgeWeight (ExtSimplex.vertex (0 : Fin 2)).1 = 0 ∧
      edgeWeight (ExtSimplex.vertex (1 : Fin 2)).1 = 1 := by
  constructor <;> simp [edgeWeight, ExtSimplex.vertex]

/-- **The paths along the graphs of smooth heights.** -/
def graphPath (F : ℝ × (Fin (l + 1) → ℝ) → ℝ) (hF : ContDiff ℝ ∞ F) : PlanePath l where
  point q := (q.1, F q)
  smooth := contDiff_fst.prodMk hF

variable {F : ℝ × (Fin (l + 1) → ℝ) → ℝ} {hF : ContDiff ℝ ∞ F}

/-- A point of a graph. -/
@[simp]
theorem graphPath_point (q : ℝ × (Fin (l + 1) → ℝ)) : (graphPath F hF).point q = (q.1, F q) :=
  rfl

/-- The velocity of a graph. -/
theorem velocity_graphPath {τ : ℝ} {s : Fin (l + 1) → ℝ} {v : ℝ}
    (h : HasDerivAt (fun x ↦ F (x, s)) v τ) : (graphPath F hF).velocity (τ, s) = (1, v) :=
  PlanePath.velocity_eq _ ((hasDerivAt_id τ).prodMk h)

end TangleGeneral.Values

end
