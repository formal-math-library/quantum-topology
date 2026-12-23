import Canon.Other.Proofs.Lemmas.TQFT.Surface.PotentialExamples.Frobenius
import Canon.Other.Proofs.Lemmas.TQFT.Surface.Isotopy
import Canon.Other.Proofs.Lemmas.TQFT.Surface.RelationsFromExamples

/-!
# The Frobenius laws of the pants

A sphere with four holes, two incoming, cut by two Morse functions gives the two equations between
a split followed by a merge and a merge followed by a split.

## Main results

* `pantsMulHom_frobenius`.
-/

open Set CategoryTheory MonoidalCategory
open scoped Manifold ContDiff

noncomputable section

namespace Canon.TQFT

/-- A split followed by a merge with a third circle, on either side, is a merge followed by a
split. -/
theorem pantsMulHom_frobenius
    (hmodel : ∀ {X Y : ClosedOrientedManifold 1} {W : Bordism X Y} {f : W.carrier → ℝ}
      {z : W.carrier}, IsStandardMorse W f → {w | IsCriticalPoint (collarModel 1) f w} = {z} →
        IsModelHom (Bord.homMk (X := ⟨X⟩) (Y := ⟨Y⟩) W)) :
    (Bord.circle ◁ pantsComulHom) ≫ (α_ _ _ _).inv ≫ (pantsMulHom ▷ Bord.circle) =
        pantsMulHom ≫ pantsComulHom ∧
      (pantsComulHom ▷ Bord.circle) ≫ (α_ _ _ _).hom ≫ (Bord.circle ◁ pantsMulHom) =
        pantsMulHom ≫ pantsComulHom := by
  obtain ⟨W, f₁, f₂, t₁, t₂, S, K, ⟨hf₁, -, -, ⟨x₁, x₂, hc₁, h₁, h₂⟩, hs₁⟩,
    ⟨hf₂, -, -, ⟨y₁, y₂, hc₂, k₁, k₂⟩, hs₂⟩, ⟨hS, hSt, hmeet⟩, hKc, ⟨U, hU, hKU⟩, hK⟩ :=
    exists_frobenius_functions
  refine frobenius_of_example hmodel hf₁ hc₁ h₁ h₂ (fun z hz ↦ (hs₁ z hz).1)
    (fun z hz ↦ (hs₁ z hz).2) hS hSt (fun x ↦ ?_) hf₂ hc₂ k₁ k₂ (fun z hz ↦ (hs₂ z hz).1)
    (fun z hz ↦ (hs₂ z hz).2) hKc (hKU ▸ inter_subset_left) ⟨U, hU, hKU⟩ (hK 1).1 (hK 1).2
  obtain ⟨i, z, rfl⟩ := exists_circlePowerIncl x
  obtain ⟨u, hu⟩ := hmeet i
  exact ⟨_, by rw [connectedComponent_circlePowerIncl]; exact mem_range_self u, hu⟩

end Canon.TQFT
