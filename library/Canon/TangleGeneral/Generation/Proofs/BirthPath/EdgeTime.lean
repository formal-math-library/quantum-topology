import Canon.Bordism.Higher.PBord
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# The time along an edge of parameters

The time of a path along an edge is the smooth step of the barycentric weight of its end, so it
commutes with pullbacks and is zero or one over either end.

## Main definitions

* `TangleGeneral.Generation.edgeTime`: the smooth time along an edge.

## Main results

* `TangleGeneral.Generation.edgeTime_comp`, `edgeTime_const`: pullbacks and ends.
-/

open CategoryTheory Simplicial HigherBord
open scoped ContDiff

noncomputable section

namespace TangleGeneral.Generation

/-- The linear time along an edge: the weight of its second end. -/
def edgeWeight (l : SimplexCategory) (φ : l ⟶ ⦋1⦌) (σ : Fin (l.len + 1) → ℝ) : ℝ :=
  ExtSimplex.pushforward φ.toOrderHom σ 1

/-- The smooth time along an edge, between zero and one. -/
def edgeTime (l : SimplexCategory) (φ : l ⟶ ⦋1⦌) (σ : Fin (l.len + 1) → ℝ) : ℝ :=
  Real.smoothTransition (edgeWeight l φ σ)

/-- It is smooth. -/
theorem contDiff_edgeTime (l : SimplexCategory) (φ : l ⟶ ⦋1⦌) : ContDiff ℝ ∞ (edgeTime l φ) :=
  Real.smoothTransition.contDiff.comp
    ((contDiff_apply ℝ ℝ 1).comp (ExtSimplex.pushforward φ.toOrderHom).contDiff)

/-- Times commute with maps of simplices. -/
theorem edgeTime_comp {l l' : SimplexCategory} (θ : l' ⟶ l) (φ : l ⟶ ⦋1⦌)
    (s : ExtSimplex l'.len) :
    edgeTime l' (θ ≫ φ) s.1 = edgeTime l φ (ExtSimplex.map θ.toOrderHom s).1 := by
  have h := congrArg Subtype.val
    (ExtSimplex.map_comp (⇑θ.toOrderHom) (⇑φ.toOrderHom) s)
  exact congrArg Real.smoothTransition (congrFun h 1)

/-- At a constant edge the time is the end. -/
theorem edgeTime_const (l : SimplexCategory) (b : Fin 2) (s : ExtSimplex l.len) :
    edgeTime l (SimplexCategory.const l ⦋1⦌ b) s.1 = (b : ℝ) := by
  have h : edgeWeight l (SimplexCategory.const l ⦋1⦌ b) s.1 = (b : ℝ) := by
    have hs := s.2
    fin_cases b <;>
      simp [edgeWeight, ExtSimplex.pushforward, hs]
  rw [edgeTime, h]
  fin_cases b <;> simp

end TangleGeneral.Generation
