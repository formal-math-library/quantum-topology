import Canon.Other.Proofs.Lemmas.TQFT.Surface.OneCriticalPointModels
import Canon.Other.Proofs.Lemmas.TQFT.Surface.SaddleComparison

/-!
# Bordisms with one critical point are models

A bordism with a standard function with one critical point is, up to diffeomorphisms of the ends,
a disc or pants, either way round, beside cylinders.

## Main results

* `isModelHom_of_oneCriticalPoint`.
-/

open Set Filter Function CategoryTheory
open scoped Manifold ContDiff Topology

noncomputable section

namespace Canon.TQFT

variable {X Y : ClosedOrientedManifold 1} {W : Bordism X Y} {f : W.carrier → ℝ} {z : W.carrier}
  {k : ℝ}

/-- The signs at the one critical point of a standard function add up to `2`, `-2` or `0`. -/
theorem HasSignSum.cases (hf : IsStandardMorse W f)
    (hcrit : {w | IsCriticalPoint (collarModel 1) f w} = {z}) (hk : HasSignSum W f z k) :
    k = 2 ∨ k = -2 ∨ k = 0 := by
  obtain ⟨σ, τ, r₀, hσ, hτ, hr₀, hB⟩ := exists_criticalBox hf (z := z)
    fun w => Set.ext_iff.1 hcrit w
  have h := (hB r₀ ⟨hr₀, le_rfl⟩).some.sign_add_eq hcrit hk
  rcases hσ with rfl | rfl <;> rcases hτ with rfl | rfl <;> norm_num at h <;> simp [← h]

/-- A bordism with one critical point is a model beside cylinders. -/
theorem isModelHom_of_oneCriticalPoint (hf : IsStandardMorse W f)
    (hcrit : {w | IsCriticalPoint (collarModel 1) f w} = {z}) :
    IsModelHom (Bord.homMk (X := ⟨X⟩) (Y := ⟨Y⟩) W) := by
  refine isModelHom_of_comparison (fun hf hc hk => ⟨?_, ?_, ?_⟩) ?_ hf hcrit
  · rintro rfl; exact componentCount_of_min hf hc hk
  · rintro rfl; exact componentCount_of_max hf hc hk
  · rintro rfl; exact componentCount_of_saddle hf hc hk
  · intro X Y X' Y' W W' f f' z z' k hf hc hf' hc' hk hk' hX hY
    rcases hk.cases hf hc with rfl | rfl | rfl
    · exact exists_comparison_of_min hf hc hk hf' hc' hk' hX
    · exact exists_comparison_of_max hf hc hk hf' hc' hk' hY
    · exact exists_comparison_of_saddle hf hc hk hf' hc' hk' hX hY

end Canon.TQFT
