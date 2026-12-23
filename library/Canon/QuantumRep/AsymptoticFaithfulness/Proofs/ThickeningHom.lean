import Canon.Bridge.Proofs.Manifold.ClosedOriented
import Canon.Bridge.Proofs.Skein.ModuleHom
import Canon.Bridge.Proofs.Skein.Triple

/-!
# Comparison of skein modules of thickened surfaces

On a thickened closed surface the skein modules of the two parts of the library are compared.

## Main results

* `QuantumRep.exists_thickening_hom`
-/

open scoped Manifold ContDiff

noncomputable section

namespace QuantumRep

open Skein.OtherBridge

/-- On a thickened closed surface a linear map sends the links of the other part of the library to their
thickenings. -/
theorem exists_thickening_hom (T : Canon.ClosedOrientedManifold 2) (R : Type) [CommRing R]
    (A : Rˣ) :
    ∃ Ψ : Canon.SkeinModule
        (Skein.thickenedOrientation (Manifold.Orientation.ofOther T.orientation)).toOther R A →ₗ[R]
      Skein.SkeinModule
        (Skein.thickenedOrientation (Manifold.Orientation.ofOther T.orientation)) R A,
      ∀ L K, linkClass L = Quotient.mk _ K →
        Ψ (Canon.SkeinModule.mk _ R A L) = Skein.SkeinModule.mk _ R A K := by
  have : SecondCountableTopology T.carrier :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 2)) _
  obtain ⟨F, -, hF⟩ := exists_hom_of_triple
    (Skein.thickenedOrientation (Manifold.Orientation.ofOther T.orientation)) R A
    fun L LA LB hL h => exists_isSkeinTriple_of_isKauffmanTriple _ hL
      (isInterior_of_boundarylessManifold LA) (isInterior_of_boundarylessManifold LB) h
  exact ⟨F, hF⟩

end QuantumRep
