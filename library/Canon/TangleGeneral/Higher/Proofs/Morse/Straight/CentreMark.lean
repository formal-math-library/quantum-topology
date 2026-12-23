import Canon.TangleGeneral.Higher.Proofs.Morse.Straight.CentreRows
import Canon.TangleGeneral.Higher.Proofs.Morse.Straight.StagedMark

/-!
# The rows of marks at the centres of saddles

Where marks at the centres of a saddle graph are matched with some rows, these rows are unique, so
they are chosen continuously and naturally in the simplex.

## Main definitions

* `TangleGeneral.Higher.SaddleGraph.centreRows`: the rows.

## Main results

* `TangleGeneral.Higher.SaddleGraph.isMatchedMark_centreRows`: they are matched.
* `TangleGeneral.Higher.SaddleGraph.continuous_centreRows`: they are continuous.
* `TangleGeneral.Higher.SaddleGraph.centreRows_spatial`: they are natural.
-/

open Matrix Set Function HigherBord
open scoped ContDiff

noncomputable section

-- The second derivative is valued in a space of linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace TangleGeneral.Higher.SaddleGraph

variable {k n j l m : ℕ} (Γ : SaddleGraph k n j l) (hj : j ≤ n) (w : ExtSimplex l → Mark k n)

/-- A mark matched at the centre. -/
def IsMatchedAt (s : ExtSimplex l) (β : Matrix (Fin j) (Fin (n + 1)) ℝ) : Prop :=
  IsMatchedMark hj (scaledRows hj (w s).2.2 (Γ.rowsMatrix hj s)) β (Γ.hessianMatrix s)
    (Γ.planeMatrix s + Γ.tiltMatrix s) (w s)

open Classical in
/-- **The rows of the marks at the centres.** -/
def centreRows (s : ExtSimplex l) : Matrix (Fin j) (Fin (n + 1)) ℝ :=
  if h : ∃ β, Γ.IsMatchedAt hj w s β then h.choose else 0

/-- **They are matched** where the marks are. -/
theorem isMatchedMark_centreRows {s : ExtSimplex l} (h : ∃ β, Γ.IsMatchedAt hj w s β) :
    Γ.IsMatchedAt hj w s (Γ.centreRows hj w s) := by
  rw [centreRows, dif_pos h]
  exact h.choose_spec

/-- The coordinates read the tangent planes at the centres. -/
theorem coordMatrix_mul_tangent (s : ExtSimplex l) :
    Γ.coordMatrix s * (Γ.planeMatrix s + Γ.tiltMatrix s) = 1 := by
  rw [Matrix.mul_add, coordMatrix_mul_planeMatrix, coordMatrix_mul_tiltMatrix, add_zero]

/-- **They are continuous.** -/
theorem continuous_centreRows (hw : Continuous w) (h : ∀ s, ∃ β, Γ.IsMatchedAt hj w s β) :
    Continuous (Γ.centreRows hj w) :=
  continuous_rows_of_isMatchedMark
    (continuous_entries (M := Γ.hessianMatrix) fun _ _ ↦
      ((Γ.contDiff_hessian_zero.clm_apply contDiff_const).clm_apply contDiff_const :))
    ((continuous_entries Γ.contDiff_planeMatrix).add
      (continuous_entries (M := Γ.tiltMatrix) fun i _ ↦ by
        simp only [tiltMatrix, LinearMap.toMatrix'_apply]
        exact (contDiff_pi.1 (Γ.contDiff_restSlope_zero.clm_apply contDiff_const) i :)))
    (continuous_entries Γ.contDiff_coordMatrix) hw Γ.coordMatrix_mul_tangent
    fun s ↦ Γ.isMatchedMark_centreRows hj w (h s)

/-- **They commute with maps of vertices.** -/
theorem centreRows_spatial (f : Fin (m + 1) → Fin (l + 1)) :
    (Γ.spatial f).centreRows hj (w ∘ ExtSimplex.map f) =
      Γ.centreRows hj w ∘ ExtSimplex.map f :=
  rfl

end TangleGeneral.Higher.SaddleGraph
