import Canon.TangleGeneral.Higher.Proofs.Birth.LegDualStart

/-!
# The profile at the start of a move of framings at a leg descends

The profile at the start of the ends at the normalised end of a frame is the standard cubic over
the factor of the weight along the axis, which descends at the origin.

## Main results

* `TangleGeneral.Higher.exists_deriv_startProfile_legDualEnds_neg`: **it descends.**
-/

open Matrix HigherBord HigherTangle
open CobordismLow.Sites (pairProfile hasDerivAt_pairProfile)

noncomputable section

-- The model forms are valued in spaces of matrices, as in the file of the path.
set_option maxSynthPendingDepth 3

namespace TangleGeneral.Higher

variable {k n i l : ℕ} {ι : Type} [Fintype ι] (ax : Fin (k + n)) (hi : i + 1 ≤ n)
  (A : ι → Matrix (Fin (k + n)) (Fin (k + n)) ℝ) {K : Fin (k + (n + 1)) → ℕ}
  (σ : PBordSimplex 0 (n + 1) (k + (n + 1)) K l) (D : ExtSimplex l → BirthPoint k n)
  (g : ℝ × (Fin (l + 1) → ℝ) → ℝ) (μ : ExtSimplex l → ℝ)

/-- **The profile at the start descends** at the origin. -/
theorem exists_deriv_startProfile_legDualEnds_neg (M : (Fin (l + 1) → ℝ) → ℝ)
    (endProfile : ℝ × (Fin (l + 1) → ℝ) → ℝ)
    (endFraming : (Fin (l + 1) → ℝ) → Matrix (Fin (k + n)) (Fin (i + 1)) ℝ)
    (endProduct : (Fin (l + 1) → ℝ) → Matrix (Fin (k + n)) (Fin (k + n)) ℝ)
    (endScale endFactor : (Fin (l + 1) → ℝ) → ℝ) (u : Fin (l + 1) → ℝ) :
    ∃ X, deriv (fun X ↦ (legDualEnds ax hi A σ D g μ M endProfile endFraming endProduct endScale
      endFactor).startProfile (X, u)) X < 0 := by
  refine ⟨0, ?_⟩
  set c := halfWeightFactor (dataWeights D u) ax.castSucc
  have hc : 0 < c := Real.exp_pos _
  have h : HasDerivAt (fun X : ℝ ↦ pairProfile 0 (X / c))
      ((3 * (0 / c) ^ 2 / 2 - 3 * (1 - 2 * 0) / 2) * (1 / c)) 0 :=
    HasDerivAt.comp (h := fun X : ℝ ↦ X / c) (0 : ℝ) (hasDerivAt_pairProfile 0 (0 / c))
      ((hasDerivAt_id (0 : ℝ)).div_const c)
  show deriv (fun X : ℝ ↦ pairProfile 0 (X / c)) 0 < 0
  rw [h.deriv, zero_div]
  have := one_div_pos.2 hc
  nlinarith

end TangleGeneral.Higher
