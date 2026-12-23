/-
Harmonic forms count the Euler characteristic plus the signature.
-/
import Canon.Lemmas.Manifold.CircleLattice.FirstBetti
import Canon.Lemmas.Manifold.SelfDualForms.Split
import Canon.SeibergWitten.Four.Moduli.Proofs.EulerSignature

/-!
# Harmonic forms and `χ + σ`

On a closed connected oriented Riemannian four-manifold the harmonic one-forms have the dimension
`b₁` and the closed self-dual two-forms the dimension `b⁺`, so
`χ + σ = 2 (1 - dim ℋ¹ + dim ℋ⁺)`: the form part of the index that gives the dimension of the
Seiberg–Witten moduli spaces.

## Main results

* `Manifold.eulerCharacteristic_add_signature_eq_harmonic`
-/

open AlgebraicTopology Module
open scoped Manifold ContDiff

noncomputable section

namespace Manifold

variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ConnectedSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin 4)) X] [IsManifold (𝓡 4) ∞ X]

/-- **`χ + σ = 2 (1 - dim ℋ¹ + dim ℋ⁺)`** on a closed connected oriented Riemannian
four-manifold, with `ℋ¹` the harmonic one-forms and `ℋ⁺` the closed self-dual two-forms. -/
theorem eulerCharacteristic_add_signature_eq_harmonic
    (g : Bundle.ContMDiffRiemannianMetric (𝓡 4) ∞ (EuclideanSpace ℝ (Fin 4))
      (fun x : X => TangentSpace (𝓡 4) x))
    (o : Orientation (𝓡 4) X) :
    eulerCharacteristic X + Manifold.signature 1 o =
      2 * (1 - (finrank ℝ (harmonicForms g o 1) : ℤ) +
        (finrank ℝ (closedSelfDualForms g o) : ℤ)) := by
  let M : BordismB.ClosedOrientedManifold (2 + 2) := { carrier := X, orientation := o }
  have : ConnectedSpace M.carrier := ‹ConnectedSpace X›
  have : IsManifold (𝓡 4) 1 X := IsManifold.of_le (n := ∞) (by simp)
  obtain ⟨β, hβ⟩ := BordismB.ClosedOrientedManifold.exists_isCupPairing_real M
  obtain ⟨N, hN⟩ := exists_isHomologyFinite_of_compactSpace (𝓡 4) X
  have := hN.1 1
  have hdual : ∀ (H : Type) [AddCommGroup H] [Module ℤ H] [Module.Finite ℤ H],
      finrank ℤ (H →+ ℤ) = finrank ℤ H := fun H _ i _ => by
    obtain rfl : i = AddCommGroup.toIntModule H := Subsingleton.elim _ _
    exact (addMonoidHomLequivInt ℤ).finrank_eq.trans
      (BordismB.ClosedOrientedManifold.finrank_dual_int H)
  have hb1 : finrank ℝ (harmonicForms g o 1) = (bettiNumber 1 X).toNat := by
    rw [(harmonicFormsEquivDeRham g o 1).finrank_eq,
      (finite_finrank_deRhamCohomology_one (𝓡 4) X).2, toNat_bettiNumber]
    exact hdual _
  have hE : finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 2 * 1 + 2 * 1 := finrank_euclideanSpace_fin
  have hs : IsSignature 1 o (Manifold.signature 1 o) := by
    rw [Manifold.signature, dif_pos hE]
    exact Exists.choose_spec _
  obtain ⟨z, R, hz, hR, -⟩ := isSignature_iff_exists_sigPos_sub_sigNeg.1 hs
  have hbp : sigPos β.toQuadraticMap = finrank ℝ (closedSelfDualForms g o) :=
    (BordismB.ClosedOrientedManifold.equivalent_toQuadraticMap hβ hz hR).sigPos_eq.symm.trans
      (sigPos_eq_finrank_closedSelfDualForms g o hz hR)
  rw [hb1, ← hbp]
  have hsum := BordismB.ClosedOrientedManifold.eulerCharacteristic_add_signature hβ
  exact hsum

end Manifold
