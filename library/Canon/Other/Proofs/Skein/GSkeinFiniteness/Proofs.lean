import Canon.Other.Proofs.Lemmas.QuantumGroup.Reductive.StandardExistence
import Canon.Other.Proofs.Lemmas.Skein.GFiniteness.ColourSpanning
import Canon.Other.Proofs.Lemmas.Skein.GFiniteness.Manifold
import Canon.Other.Proofs.Lemmas.Skein.GFiniteness.ProbesExist
import Canon.Other.Proofs.Lemmas.Skein.GFiniteness.RepresentationColours
import Canon.Other.Proofs.QuantumGroup.IntegralRepresentation
import Canon.Other.Proofs.QuantumGroup.RootDatum.Reductive
import Canon.Other.Proofs.Skein.RibbonSkeinModule
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.TensorProduct.Basic

/-!
# Proof: G-skein modules of closed 3-manifolds are finite

The standard braiding exists and is unique, and has ribbon structures. For any of these the
category has colours for counting, so in the two graph models of a splitting of each component the
states span and are told apart, which bounds the dimension of the skein module.
-/

noncomputable section

open scoped Manifold ContDiff TensorProduct LaurentPolynomial
open CategoryTheory

namespace Canon

/-- The finiteness theorem of Gunningham, Jordan and Safronov for G-skein modules.

Route: the published proof identifies the skein module over a formal parameter with a tensor
product of deformation quantisation modules and takes their holonomicity to finiteness. Departure:
that is not used. The standard braiding is built from the quasi-R-matrix on integral
representations and is determined by its values on highest weight vectors
(`RepQFd.existsUnique_isStandardBraiding`). A Morse function gives two graph models of each
component (`RibbonSkeinModule.finite_of_hasColours`); states coloured by dominant weights span
(`Skein.GraphModel.hasColourSpanning`) and loops tell them apart
(`Skein.GraphModel.hasColourProbes`), by the properties collected in
`Skein.nonempty_skeinColours_repQFd`; the counts of states of the two models grow alike. -/
theorem ribbonSkeinModule_repQFd_finite_proved {I X : Type} [AddCommGroup X] {D : CartanDatum I}
    (R : RootDatum D X) (hR : R.IsReductive) (d : ℕ) (b : X →ₗ[ℤ] X →ₗ[ℤ] ℤ)
    (hb : R.IsBraidingForm d b) (hbn : Function.Injective b) :
    (∃! β : CategoryTheory.BraidedCategory (RepQFd R d),
      letI := β; RepQFd.IsStandardBraiding (R := R) (d := d) b) ∧
    ∀ [CategoryTheory.BraidedCategory (RepQFd R d)],
      RepQFd.IsStandardBraiding (R := R) (d := d) b →
      Nonempty (RibbonCategory (RepQFd R d)) ∧
      ∀ [RibbonCategory (RepQFd R d)]
        (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M]
        [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
        (o : ManifoldOrientation (𝓡 3) M),
        Module.Finite (FractionRing ℤ[T;T⁻¹])
          (FractionRing ℤ[T;T⁻¹] ⊗[ℤ[T;T⁻¹]] RibbonSkeinModule o ℤ[T;T⁻¹] (RepQFd R d)) := by
  have : IsNoetherianRing ℤ[T;T⁻¹] :=
    IsLocalization.isNoetherianRing (Submonoid.powers (Polynomial.X : Polynomial ℤ)) _ inferInstance
  refine ⟨RepQFd.existsUnique_isStandardBraiding hR hb, @fun _ hbr =>
    ⟨RepQFd.nonempty_ribbonCategory hbr hR.finiteType hb, @fun _ M _ _ _ _ _ o => ?_⟩⟩
  obtain ⟨C⟩ := Skein.nonempty_skeinColours_repQFd hR hb hbn hbr
  exact RibbonSkeinModule.finite_of_hasColours _ C M o
    (fun _ Γ _ _ => Γ.hasColourSpanning C (IsFractionRing.injective _ _))
    fun _ Γ _ => Γ.hasColourProbes C (IsFractionRing.injective _ _)

end Canon
