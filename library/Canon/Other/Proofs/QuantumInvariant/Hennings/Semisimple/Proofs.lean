import Canon.Other.Proofs.Lemmas.QuantumInvariant.Hennings.SemisimpleComparison
import Canon.Other.Proofs.Category.Modular.Basic
import Canon.Other.Proofs.HopfAlgebra.Factorizable
import Canon.Other.Proofs.HopfAlgebra.Integral
import Canon.Other.Proofs.HopfAlgebra.ModuleCategory.Braided
import Canon.Other.Proofs.HopfAlgebra.ModuleCategory.Semisimple
import Canon.Other.Proofs.Manifold.Oriented
import Canon.Other.Proofs.Manifold.SingularHomology
import Canon.Other.Proofs.QuantumInvariant.Hennings.Basic
import Canon.Other.Proofs.QuantumInvariant.RTInvariant

/-!
# Hennings and Reshetikhin–Turaev invariants of a semisimple Hopf algebra: proof
-/

noncomputable section

open CategoryTheory
open scoped TensorProduct

namespace Canon

/-- For a semisimple factorizable ribbon Hopf algebra the Hennings invariant is `a · b ^ β₁` times
the Reshetikhin–Turaev invariant.

Route: the category is modular (`IsFactorizable.isModularCategory`) and the integral is a multiple
`c` of the Kirby colour (`IsFactorizable.leftIntegral_eq_smul_sum_balancedCharacter`). So the bead
evaluation of a labelled diagram is `c ^ m` times the colouring sum
(`SlicedTangle.IsComponentLabelled.pow_mul_sum_eval`), the integrals of `v` and `v⁻¹` are `c` times
the Gauss sums, whose product is `D ^ 2` (`gaussSum_mul_gaussSumInv`), and
`m = β₁ + σ₊ + σ₋` (`IsSurgeryPresentation.toNat_bettiNumber_add_sigma`), which gives `a = D` and
`b = c * D`. Presentations exist (`ClosedOrientedManifold.exists_isPresentedBy`); two have one
normalised evaluation by invariance under slides (`IsBandSlide.adInvariantEvaluation_eq`) and
Kirby's theorem (`IsSurgeryPresentation.areOrientedHomeomorphic_iff_isKirbyEquivalent`).
Departure: both invariants are compared on surgery links, without Kerler's functors on cobordisms. -/
theorem hennings_eq_reshetikhinTuraev_proved {k H : Type*} [Field k] [IsAlgClosed k] [Ring H]
    [HopfAlgebra k H] [FiniteDimensional k H] [IsSemisimpleRing H] {R : H ⊗[k] H} {v : H}
    (hv : IsRibbonElement R v) (hR : IsFactorizable R) (lam : H →ₗ[k] k)
    (hlam : IsRightIntegral lam) (hne : lam ≠ 0) :
    letI := FinDimModule.braidedCategory hv.isUniversalRMatrix
    letI := FinDimModule.rigidCategory hv.isUniversalRMatrix.antipode_bijective
    letI := FinDimModule.ribbonCategory hv
    haveI : IsFusionCategory k (FinDimModule k H) := FinDimModule.isFusionCategory
    haveI : Finite (SimpleClass (FinDimModule k H)) := FinDimModule.finite_simpleClass
    ∃ _ : IsModularCategory k (FinDimModule k H),
      ∀ D : k, D ^ 2 = sphericalDim k (FinDimModule k H) →
        ∃ a b : k, a ≠ 0 ∧ b ≠ 0 ∧ ∀ M : ClosedOrientedManifold 3, ConnectedSpace M.carrier →
          (∃ (N : ClosedOrientedManifold 3) (z x : k),
            AreOrientedHomeomorphic N.orientation M.orientation ∧
            IsHenningsValue hv (lam ∘ₗ HopfAlgebra.antipode k) N.orientation z ∧
            IsReshetikhinTuraevValue k (FinDimModule k H) D N.orientation x) ∧
          ∀ z x : k, IsHenningsValue hv (lam ∘ₗ HopfAlgebra.antipode k) M.orientation z →
            IsReshetikhinTuraevValue k (FinDimModule k H) D M.orientation x →
              z = a * b ^ (bettiNumber ℚ 1 M.carrier).toNat * x := by
  have hS : Function.Bijective (HopfAlgebra.antipode k (A := H)) :=
    hv.isUniversalRMatrix.antipode_bijective
  have hne' : lam ∘ₗ HopfAlgebra.antipode k ≠ 0 := fun h => hne (LinearMap.ext fun x => by
    obtain ⟨y, rfl⟩ := hS.2 x
    exact LinearMap.congr_fun h y)
  exact IsFactorizable.hennings_comparison hv hR
    (hR.isHenningsIntegral hv hlam.comp_antipode hne') hne'

end Canon

end
