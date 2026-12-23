import Canon.Other.Proofs.Lemmas.TQFT.Surface.ExtremumFrame
import Canon.Other.Proofs.Lemmas.TQFT.Surface.StandardModels
import Canon.Other.Proofs.Lemmas.TQFT.Surface.FrameExtend
import Canon.Other.Proofs.Lemmas.TQFT.Surface.ModelShape

/-!
# Bordisms with a single extremum

A standard function whose one critical point is an extremum determines the bordism, up to
diffeomorphisms of the ends, by the circles at the end on the side of the other values. Comparing
with a disc beside cylinders, the other end has one circle more.

## Main results

* `exists_comparison_of_min`, `exists_comparison_of_max`: the comparisons;
* `componentCount_of_min`, `componentCount_of_max`: the numbers of circles.
-/

open Set Filter Function Metric CategoryTheory
open scoped Manifold ContDiff Topology

noncomputable section

namespace Canon.TQFT

open Canon.Manifold

variable {X Y X' Y' : ClosedOrientedManifold 1} {W : Bordism X Y} {W' : Bordism X' Y'}
  {f : W.carrier → ℝ} {f' : W'.carrier → ℝ} {z : W.carrier} {z' : W'.carrier} {k : ℝ}

/-- A box at the one critical point has the signs of the point. -/
theorem CriticalBox.sign_add_eq {r σ τ : ℝ} (B : CriticalBox W f r σ τ)
    (hcrit : {w | IsCriticalPoint (collarModel 1) f w} = {z}) (hk : HasSignSum W f z k) :
    σ + τ = k := by
  have hz : B.centre = z := hcrit.le ((B.critical_iff _).2 rfl)
  refine hk r B.chart σ τ B.pos B.sign₁ B.sign₂ (B.chart_zero.trans hz) B.isLocalDiffeomorphOn
    fun q hq => ?_
  rw [B.apply_chart q hq, hz, signedSquares]
  ring

/-- At an extremum the signs of small boxes are those of the point. -/
theorem exists_extremumBox (hf : IsStandardMorse W f)
    (hcrit : {w | IsCriticalPoint (collarModel 1) f w} = {z}) {e : ℝ} (he : e = 1 ∨ e = -1)
    (hk : HasSignSum W f z (2 * e)) :
    ∃ r₀ > 0, ∀ r ∈ Ioc 0 r₀, Nonempty (CriticalBox W f r e e) := by
  obtain ⟨σ, τ, r₀, hσ, hτ, hr₀, hB⟩ := exists_criticalBox hf (z := z)
    fun w => Set.ext_iff.1 hcrit w
  have h := (hB r₀ ⟨hr₀, le_rfl⟩).some.sign_add_eq hcrit hk
  refine ⟨r₀, hr₀, fun r hr => ?_⟩
  obtain ⟨rfl, rfl⟩ : σ = e ∧ τ = e := by
    rcases he with rfl | rfl <;> rcases hσ with rfl | rfl <;> rcases hτ with rfl | rfl <;>
      constructor <;> linarith
  exact hB r hr

/-- Two bordisms with one minimum and as many incoming circles differ by diffeomorphisms of the
ends. -/
theorem exists_comparison_of_min (hf : IsStandardMorse W f)
    (hcrit : {w | IsCriticalPoint (collarModel 1) f w} = {z}) (hk : HasSignSum W f z 2)
    (hf' : IsStandardMorse W' f')
    (hcrit' : {w | IsCriticalPoint (collarModel 1) f' w} = {z'}) (hk' : HasSignSum W' f' z' 2)
    (hX : componentCount X.carrier = componentCount X'.carrier) :
    ∃ (σ₀ : X.carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ X'.carrier) (hσ₀ : IsOrientationPreserving
        X.orientation X'.orientation σ₀) (σ₁ : Y'.carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ Y.carrier)
      (hσ₁ : IsOrientationPreserving Y'.orientation Y.orientation σ₁),
      Bord.homMk (X := ⟨X⟩) (Y := ⟨Y⟩) W =
        Bord.ofDiffeomorph (X := ⟨X⟩) (Y := ⟨X'⟩) σ₀ hσ₀ ≫
          Bord.homMk (X := ⟨X'⟩) (Y := ⟨Y'⟩) W' ≫
            Bord.ofDiffeomorph (X := ⟨Y'⟩) (Y := ⟨Y⟩) σ₁ hσ₁ := by
  obtain ⟨r, hr, hB⟩ := exists_extremumBox hf hcrit (.inl rfl) (by rwa [mul_one])
  obtain ⟨r', hr', hB'⟩ := exists_extremumBox hf' hcrit' (.inl rfl) (by rwa [mul_one])
  obtain ⟨B⟩ := hB (min r r') ⟨lt_min hr hr', min_le_left _ _⟩
  obtain ⟨B'⟩ := hB' (min r r') ⟨lt_min hr hr', min_le_right _ _⟩
  obtain ⟨η, hη, F, hF⟩ := B.exists_frame_min
  obtain ⟨η', hη', F', hF'⟩ := B'.exists_frame_min
  obtain ⟨s, hs⟩ := exists_diffeomorph_of_componentCount_eq hX
  exact (ThinFrame.matches_of_noOverlap (hF.restrict (min_le_left η η'))
    (hF'.restrict (min_le_right η η')) hs).exists_comparison (lt_min hη hη')

/-- Two bordisms with one maximum and as many outgoing circles differ by diffeomorphisms of the
ends. -/
theorem exists_comparison_of_max (hf : IsStandardMorse W f)
    (hcrit : {w | IsCriticalPoint (collarModel 1) f w} = {z}) (hk : HasSignSum W f z (-2))
    (hf' : IsStandardMorse W' f')
    (hcrit' : {w | IsCriticalPoint (collarModel 1) f' w} = {z'}) (hk' : HasSignSum W' f' z' (-2))
    (hY : componentCount Y.carrier = componentCount Y'.carrier) :
    ∃ (σ₀ : X.carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ X'.carrier) (hσ₀ : IsOrientationPreserving
        X.orientation X'.orientation σ₀) (σ₁ : Y'.carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ Y.carrier)
      (hσ₁ : IsOrientationPreserving Y'.orientation Y.orientation σ₁),
      Bord.homMk (X := ⟨X⟩) (Y := ⟨Y⟩) W =
        Bord.ofDiffeomorph (X := ⟨X⟩) (Y := ⟨X'⟩) σ₀ hσ₀ ≫
          Bord.homMk (X := ⟨X'⟩) (Y := ⟨Y'⟩) W' ≫
            Bord.ofDiffeomorph (X := ⟨Y'⟩) (Y := ⟨Y⟩) σ₁ hσ₁ := by
  have h2 : (2 : ℝ) * -1 = -2 := by norm_num
  obtain ⟨r, hr, hB⟩ := exists_extremumBox hf hcrit (.inr rfl) (by rwa [h2])
  obtain ⟨r', hr', hB'⟩ := exists_extremumBox hf' hcrit' (.inr rfl) (by rwa [h2])
  obtain ⟨B⟩ := hB (min r r') ⟨lt_min hr hr', min_le_left _ _⟩
  obtain ⟨B'⟩ := hB' (min r r') ⟨lt_min hr hr', min_le_right _ _⟩
  obtain ⟨η, hη, F, hF⟩ := B.exists_frame_max
  obtain ⟨η', hη', F', hF'⟩ := B'.exists_frame_max
  obtain ⟨s, hs⟩ := exists_diffeomorph_of_componentCount_eq hY
  exact (ThinFrame.matches_of_noOverlap (hF.restrict (min_le_left η η'))
    (hF'.restrict (min_le_right η η')) hs).exists_comparison (lt_min hη hη')

/-- Past a minimum there is one circle more. -/
theorem componentCount_of_min (hf : IsStandardMorse W f)
    (hcrit : {w | IsCriticalPoint (collarModel 1) f w} = {z}) (hk : HasSignSum W f z 2) :
    componentCount Y.carrier = componentCount X.carrier + 1 := by
  obtain ⟨g, w, hg, hgc, hgk⟩ := exists_standard_discFrom X
  obtain ⟨σ₀, -, σ₁, -⟩ := exists_comparison_of_min hf hcrit hk hg hgc hgk
    ((Labelling.componentCount_sum _ _).trans (by rw [componentCount_empty, add_zero])).symm
  rw [← Labelling.componentCount_eq σ₁.toHomeomorph]
  exact (Labelling.componentCount_sum _ _).trans (by rw [componentCount_circle])

/-- Before a maximum there is one circle more. -/
theorem componentCount_of_max (hf : IsStandardMorse W f)
    (hcrit : {w | IsCriticalPoint (collarModel 1) f w} = {z}) (hk : HasSignSum W f z (-2)) :
    componentCount X.carrier = componentCount Y.carrier + 1 := by
  obtain ⟨g, w, hg, hgc, hgk⟩ := exists_standard_discTo Y
  obtain ⟨σ₀, -, σ₁, -⟩ := exists_comparison_of_max hf hcrit hk hg hgc hgk
    ((Labelling.componentCount_sum _ _).trans (by rw [componentCount_empty, add_zero])).symm
  rw [Labelling.componentCount_eq σ₀.toHomeomorph]
  exact (Labelling.componentCount_sum _ _).trans (by rw [componentCount_circle])

end Canon.TQFT
