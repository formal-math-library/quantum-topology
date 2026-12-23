import Canon.Subfactor.ADE.Proofs.ArmPhase
import Canon.Subfactor.ADE.Proofs.BaseLeaf
import Canon.Subfactor.ADE.Proofs.GraphIndex

/-!
# The base of the principal graphs `E₆` and `E₈`

The base of the principal graph is an end. A short arm between two longer ones is excluded, and
`30` does not divide `3 * 4`, so in `E₆` and `E₈` the base is the end of the longest arm.

## Main results

* `Subfactor.isomorphic_dynkinTypeE_of_underlyingIsomorphic`: the position of the base.
-/

open PointedGraph

universe u v

namespace Subfactor

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {N M : VonNeumannAlgebra H} {V : Type v} {Γ : PointedGraph V}

/-- A principal graph with the underlying graph `E₆` or `E₈` is that diagram pointed at the end
of its longest arm. -/
theorem isomorphic_dynkinTypeE_of_underlyingIsomorphic
    (hΓ : VonNeumannAlgebra.IsPrincipalGraph N M Γ) {n : ℕ} (hn : n = 6 ∨ n = 8)
    (hu : Γ.UnderlyingIsomorphic (dynkinTypeE n)) : Γ.Isomorphic (dynkinTypeE n) := by
  rcases hn with rfl | rfl
  · have h' : Γ.UnderlyingIsomorphic (threeArmTree 2 2 1) := hu
    have hlt := ArmAngle.typeE6.jonesIndex_lt_four hΓ h'
    rcases isomorphic_threeArm_of_leaf h' (by omega) (walkCount_two_base_eq_one hΓ hlt) with
      h1 | h1 | ⟨-, h1⟩
    · exact h1
    · exact h1
    · exact absurd h1 (not_isomorphic_threeArmTree_one hΓ hlt le_rfl le_rfl)
  · have h' : Γ.UnderlyingIsomorphic (threeArmTree 4 2 1) := hu
    have hlt := ArmAngle.typeE8.jonesIndex_lt_four hΓ h'
    rcases isomorphic_threeArm_of_leaf h' (by omega) (walkCount_two_base_eq_one hΓ hlt) with
      h1 | h1 | ⟨-, h1⟩
    · exact h1
    · have hdvd := dvd_of_isomorphic_threeArmTree hΓ (h := 30) (by omega) (by omega) (by omega)
        (by simpa [ArmAngle.typeE8] using ArmAngle.typeE8.jonesIndex_eq hΓ h') h1
      omega
    · exact absurd h1 (not_isomorphic_threeArmTree_one hΓ hlt (by omega) le_rfl)

end Subfactor
