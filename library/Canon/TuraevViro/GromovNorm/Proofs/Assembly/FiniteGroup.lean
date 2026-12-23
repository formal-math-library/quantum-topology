/-
Closed manifolds with finite fundamental group are Seifert fibred, given elliptisation.
-/
import Canon.Lemmas.Manifold3.SeifertFibred.Regime
import Canon.Lemmas.Manifold3.SeifertFibred.SphericalSpaceForm
import Canon.Manifold.Orientation.ModelChange
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup

/-!
# Finite fundamental group

Elliptisation makes a closed orientable manifold with finite fundamental group a spherical space
form, and these are Seifert fibred.

## Main results

* `TuraevViro.Assembly.nonempty_seifertFibration_of_finite_of_elliptisation`
-/

noncomputable section

open scoped Manifold ContDiff

namespace TuraevViro.Assembly

/-- Given elliptisation, closed orientable manifolds with finite fundamental group are Seifert
fibred. -/
theorem nonempty_seifertFibration_of_finite_of_elliptisation
    (hell : ∀ (N : Type) [TopologicalSpace N] [T2Space N] [CompactSpace N] [ConnectedSpace N]
      [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N],
      Manifold.IsOrientableB (𝓡 3) N → ∀ x : N, Finite (FundamentalGroup N x) →
        Riemannian.IsSphericalSpaceForm 3 N)
    (N : Type) [TopologicalSpace N] [T2Space N] [SecondCountableTopology N] [CompactSpace N]
    [ConnectedSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
    (hN : Manifold.IsOrientableB (𝓡 3) N) (x : N) (hx : Finite (FundamentalGroup N x)) :
    Nonempty (Manifold3.SeifertFibration N) := by
  have : IsManifold (𝓡 3) 1 N := .of_le (n := ∞) (by simp)
  obtain ⟨o⟩ := id hN
  have horientable := (Manifold3.IsOrientableManifold.of_isOrientable
    (M := Manifold.OverHalfSpace 3 N) ⟨Manifold.OverHalfSpace.orientation 3 o⟩).of_homeomorph
      (Manifold.ModelChange.homeomorph _ N _).symm
  exact Manifold3.nonempty_seifertFibration_of_isSphericalSpaceForm horientable (hell N hN x hx)

end TuraevViro.Assembly

end
