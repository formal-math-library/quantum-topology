/-
The virtual dimension of the Seiberg-Witten moduli spaces.
-/
import Canon.Lemmas.Manifold.SpincFour.CurvatureForm
import Canon.Lemmas.SeibergWitten.Four.Slice.Index
import Canon.Manifold.ChernSquare
import Canon.SeibergWitten.Four.Moduli.Proofs.HarmonicCount

/-!
# The virtual dimension

If the Dirac operator of a connection has complex index `(c₁(L)² - σ) / 8`, the linearised
equations on the slice have index `d + 1` for the integer `d` with
`4 d + 2 χ + 3 σ = c₁(L)²`; the quotient by the constant gauge transformations takes one away.

## Main results

* `Manifold.SpincStructureFour.DeterminantConnection.exists_virtualDimension`
-/

open AlgebraicTopology Module
open scoped Manifold ContDiff

noncomputable section

namespace Manifold.SpincStructureFour.DeterminantConnection

variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ConnectedSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin 4)) X] [IsManifold (𝓡 4) ∞ X]
  {g : Bundle.ContMDiffRiemannianMetric (𝓡 4) ∞ (EuclideanSpace ℝ (Fin 4))
    (fun x : X => TangentSpace (𝓡 4) x)}
  {o : Orientation (𝓡 4) X} {S : SpincStructureFour g o}

/-- **The virtual dimension**: there is an integer `d` with `4 d = c₁(L)² - 2 χ - 3 σ` for every
connection such that the linearised equations on the slice have index `d + 1`, given the index
of the Dirac operator. -/
theorem exists_virtualDimension (A : DeterminantConnection S)
    (hind : ∀ q, A.lineConnection.IsChernSquare o q →
      (A.diracPlus.index : ℝ) = (q - (signature 1 o : ℝ)) / 8) :
    ∃ d : ℤ, (∀ B : DeterminantConnection S, B.lineConnection.IsChernSquare o
        (4 * (d : ℝ) + 2 * (eulerCharacteristic X : ℝ) + 3 * (signature 1 o : ℝ))) ∧
      ∀ (ξ : (x : X) → TangentSpace (𝓡 4) x [⋀^Fin 2]→L[ℝ] ℝ) (hξ : IsSmoothForm (𝓡 4) ξ)
        (hsd : IsSelfDual g o ξ),
        (finrank ℝ ↥(LinearMap.ker A.sliceOperator ⊓
            LinearMap.range (A.sliceEquation hξ hsd).P) : ℤ) -
          finrank ℝ ↥(LinearMap.ker A.sliceOperator ⊓
            LinearMap.range (A.sliceEquation hξ hsd).Q) = d + 1 := by
  refine ⟨2 * A.diracPlus.index + finrank ℝ (harmonicForms g o 1) -
    finrank ℝ (closedSelfDualForms g o) - 1, fun B => ?_, fun ξ hξ hsd => ?_⟩
  · set q := (4 * Real.pi ^ 2)⁻¹ * integral (𝓡 4) o (wedgeForms A.curvature A.curvature)
    have hq : A.lineConnection.IsChernSquare o q := (A.isChernSquare_iff q).2 rfl
    have hi := hind q hq
    have hχ : (eulerCharacteristic X : ℝ) + (signature 1 o : ℝ) =
        2 * (1 - (finrank ℝ (harmonicForms g o 1) : ℝ) +
          (finrank ℝ (closedSelfDualForms g o) : ℝ)) := by
      exact_mod_cast eulerCharacteristic_add_signature_eq_harmonic g o
    rw [A.isChernSquare_congr B]
    convert hq using 1
    push_cast
    linarith
  · rw [A.index_sliceEquation hξ hsd]
    ring

end Manifold.SpincStructureFour.DeterminantConnection
