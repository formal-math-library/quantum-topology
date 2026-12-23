import Canon.Other.Proofs.Lemmas.TQFT.Surface.PotentialExamples.Symmetric
import Canon.Other.Proofs.Lemmas.TQFT.Surface.RelationsFromExamples

/-!
# Associativity and coassociativity of the pants

The symmetric disc with three holes at the cube roots of unity gives associativity of the pair of
pants, and read backwards coassociativity of the reversed pair of pants.

## Main results

* `pantsMulHom_assoc`, `pantsComulHom_assoc`.
-/

open Set Function Topology CategoryTheory MonoidalCategory
open scoped Manifold ContDiff

noncomputable section

namespace Canon.TQFT

/-- A shift of three circles by one, done twice, moves the first circle. -/
theorem connectedComponent_shift_shift_ne
    {ρ : (circlePower 3).manifold.carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ (circlePower 3).manifold.carrier}
    (h : ∀ i u, ρ (circlePowerIncl 3 i u) ∈ range (circlePowerIncl 3 (i + 1))) :
    connectedComponent (ρ (ρ (circlePowerIncl 3 0 1))) ≠
      connectedComponent (circlePowerIncl 3 0 1) := by
  obtain ⟨u, hu⟩ := h 0 1
  obtain ⟨v, hv⟩ := h (0 + 1) u
  rw [← hu, ← hv, connectedComponent_circlePowerIncl, connectedComponent_circlePowerIncl]
  intro e
  obtain ⟨w, hw⟩ := e.subset (mem_range_self v)
  have := congrArg (circleIndex 3) hw
  rw [circleIndex_incl, circleIndex_incl] at this
  exact absurd this (by decide)

variable (hmodel : ∀ {X Y : ClosedOrientedManifold 1} {W : Bordism X Y} {f : W.carrier → ℝ}
  {z : W.carrier}, IsStandardMorse W f → {w | IsCriticalPoint (collarModel 1) f w} = {z} →
    IsModelHom (Bord.homMk (X := ⟨X⟩) (Y := ⟨Y⟩) W))

include hmodel in
/-- The pair of pants is associative. -/
theorem pantsMulHom_assoc :
    (pantsMulHom ▷ Bord.circle) ≫ pantsMulHom =
      (α_ Bord.circle Bord.circle Bord.circle).hom ≫ (Bord.circle ◁ pantsMulHom) ≫ pantsMulHom := by
  obtain ⟨W, f, t, ρ, hρ, hf, -, -, ⟨x₁, x₂, hc, h₁, h₂⟩, hsad, hsh, hsym⟩ :=
    exists_symmetric_three_one
  exact mul_assoc_of_example hmodel hf hc h₁ h₂ (fun z hz ↦ (hsad z hz).1)
    (fun z hz ↦ (hsad z hz).2) (hρ := hρ) hsym (connectedComponent_shift_shift_ne hsh)

include hmodel in
/-- The reversed pair of pants is coassociative. -/
theorem pantsComulHom_assoc :
    pantsComulHom ≫ (pantsComulHom ▷ Bord.circle) ≫
        (α_ Bord.circle Bord.circle Bord.circle).hom =
      pantsComulHom ≫ (Bord.circle ◁ pantsComulHom) := by
  obtain ⟨W, f, t, ρ, hρ, hf, -, -, ⟨x₁, x₂, hc, h₁, h₂⟩, hsad, hsh, hsym⟩ :=
    exists_symmetric_one_three
  exact comul_assoc_of_example hmodel hf hc h₁ h₂ (fun z hz ↦ (hsad z hz).1)
    (fun z hz ↦ (hsad z hz).2) (hρ := hρ) hsym (connectedComponent_shift_shift_ne hsh)

end Canon.TQFT
