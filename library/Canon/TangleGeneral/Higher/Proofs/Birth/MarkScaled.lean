import Canon.TangleGeneral.Higher.Proofs.Birth.MarkStage

/-!
# The marks allowed after magnifying the last time

Carrying marks by a matrix commutes with straight lines of marks.  So where the height is magnified
across the axis at a point and the velocities follow a change of the last time, the marks carried
with them are allowed with the magnified second derivatives, and so are the segments of marks.

## Main results

* `TangleGeneral.Higher.Mark.pushMatrix_lineMark`: carrying commutes with straight lines.
* `TangleGeneral.Higher.IsBirthChart.mem_markValueSet_pushed`: the carried marks.
* `TangleGeneral.Higher.IsBirthChart.mem_segmentValueSet_pushed`: **the carried segments.**
-/

open Set Function Matrix HigherBord CobordismGeneral
open CobordismGeneral.Generation (Coord)
open scoped ContDiff Matrix

noncomputable section

-- The third derivative is valued in a space of iterated linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace TangleGeneral.Higher

variable {k n l : ℕ}

/-- **Carrying marks commutes with straight lines.** -/
theorem Mark.pushMatrix_lineMark (M : Matrix (Fin (k + (n + 1))) (Fin (k + (n + 1))) ℝ)
    (w w' : Mark k n) (t : ℝ) :
    (lineMark w w' t).pushMatrix M = lineMark (w.pushMatrix M) (w'.pushMatrix M) t := by
  refine Prod.ext (funext fun a ↦ ?_) (Prod.ext (Subtype.ext ?_) rfl)
  · simp only [Mark.pushMatrix, lineMark]
    split_ifs <;> simp [Matrix.add_vecMul, Matrix.smul_vecMul]
  · simp only [Mark.pushMatrix, lineMark, InnerProduct.pushMatrix]
    split_ifs <;> simp [Matrix.mul_add, Matrix.add_mul]

variable {p : Fin (n + 1)} {K K' : Fin (k + (n + 1)) → ℕ} {ι : Type*}
  {A : ι → Matrix (Fin (k + n)) (Fin (k + n)) ℝ} {j : ℕ}
  {σ : PBordSimplex 0 (n + 1) (k + (n + 1)) K l} {σ' : PBordSimplex 0 (n + 1) (k + (n + 1)) K' l}
  {s : ExtSimplex l} {D D' : Set ((Fin (n + 1) → ℝ) × (Fin 1 → ℝ))}
  {ψ ψ' : (Fin (n + 1) → ℝ) × (Fin 1 → ℝ) → Fin (k + (n + 1)) → ℝ}
  {G G' : (Fin (n + 1) → ℝ) × (Fin 1 → ℝ) → ℝ} {sg sg' : ℝ × (Fin 1 → ℝ) → Fin (n + 1) → ℝ}
  (g : IsBirthChart (l := 0) p (memberOverPoint σ.M s) D ψ G sg)
  (g' : IsBirthChart (l := 0) p (memberOverPoint σ'.M s) D' ψ' G' sg') (hn : 1 ≤ n)
  (hc : HasMemberCharts σ p) {X : ℝ} (hX : (Pi.single p X, pointParam) ∈ D)
  (hX' : (Pi.single p X, pointParam) ∈ D')
  {M : Matrix (Fin (k + (n + 1))) (Fin (k + (n + 1))) ℝ} (hM : IsUnit M)
  (hkeep : ∀ z i, i ≠ Fin.last (k + n) → (M *ᵥ z) i = z i)
  (hV : ∀ u, sheetVelocity ψ' (Pi.single p X, pointParam) u =
    M *ᵥ sheetVelocity ψ (Pi.single p X, pointParam) u) {m : ℝ} (hm : 0 < m)
  (hH : ∀ u v, fderiv ℝ (fderiv ℝ fun y ↦ G' (y, pointParam)) (Pi.single p X) u v -
      deriv (deriv (axisRestriction (fun y ↦ G' (y, pointParam)) p)) X * (u p * v p) =
    m * (fderiv ℝ (fderiv ℝ fun y ↦ G (y, pointParam)) (Pi.single p X) u v -
      deriv (deriv (axisRestriction (fun y ↦ G (y, pointParam)) p)) X * (u p * v p)))
include g g' hn hc hX hX' hM hkeep hV hm hH

/-- **The carried marks are allowed** with the magnified second derivatives. -/
theorem IsBirthChart.mem_markValueSet_pushed {c : ℝ} {μ : Mark k n}
    (h : (((s, X), c / m), μ) ∈ markValueSet p (IsPairClass A j) σ) :
    (((s, X), c), μ.pushMatrix M) ∈ markValueSet p (IsPairClass A j) σ' := by
  refine ⟨univ, D', ψ', G', sg', isOpen_univ, by simpa using g', hX', ?_⟩
  refine (g.hasAxisValueAt_member hn hc hX h).of_pushed hM hkeep hV hm (fun u v ↦ ?_) fun b hb ↦ ?_
  · have he : m * (c / m) = c := by field_simp
    linear_combination (hH u v) - (u p * v p) * he
  · exact mul_pos (pos_of_mul_pos_left hb ((g.isAxisFunction _).third X).le)
      ((g'.isAxisFunction _).third X)

/-- **So are the carried segments.** -/
theorem IsBirthChart.mem_segmentValueSet_pushed {c : ℝ} {ζ ζ' : ExtSimplex l → ℝ}
    {μ μ' ν ν' : ExtSimplex l → Mark k n} (hζ : ζ s = X) (hζ' : ζ' s = X)
    (hν : ν s = (μ s).pushMatrix M) (hν' : ν' s = (μ' s).pushMatrix M)
    (h : (s, c / m) ∈ segmentValueSet p (IsPairClass A j) σ ζ μ μ') :
    (s, c) ∈ segmentValueSet p (IsPairClass A j) σ' ζ' ν ν' := fun r hr ↦ by
  have h' := h r hr
  simp only [hζ, mul_div_assoc'] at h'
  show (((s, ζ' s), r.2 * c), _) ∈ _
  rw [hζ', hν, hν', ← Mark.pushMatrix_lineMark]
  exact g.mem_markValueSet_pushed g' hn hc hX hX' hM hkeep hV hm hH h'

end TangleGeneral.Higher

end
