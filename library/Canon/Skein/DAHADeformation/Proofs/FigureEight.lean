/-
The deformation theorem for the skein module of a figure-eight complement.
-/
import Canon.Bridge.Proofs.FigureEightSkein.SequencePairing
import Canon.Lemmas.DAHA.NonsymmetricLift.FreeModule
import Canon.Lemmas.DAHA.NonsymmetricLift.Induced
import Canon.Lemmas.DAHA.RankOne.FormalDeformation
import Canon.Skein.DAHADeformation.Statements
import Canon.Lemmas.Skein.PeripheralAction.Existence

/-!
# The deformation theorem for the figure-eight knot

The skein module of a figure-eight complement is a lattice of sequences, so it has a free
nonsymmetric module and every such module satisfies the divisibility which makes the deformed
algebra act.

## Main results

* `Skein.figureEight_daha_deformation_proved`
-/

open scoped Manifold TensorProduct LaurentPolynomial
open Metric

noncomputable section

namespace Skein

open DAHA.RankOne

/-- For the figure-eight knot a free nonsymmetric skein module exists, and the deformed algebra
acts on each of them as `Skein.figureEight_daha_deformation` says.

Route: departs from the paper. The skeins of the torus act as in the theorem of Frohman and Gelca
(`existsUnique_isKnotPeripheralAction`). Gelca and Sain's basis and action formulas are not used:
three classes span (`exists_span_three_peripheralAction`), and pairing with the coloured longitude
embeds the module as a lattice of sequences containing Habiro's coloured Jones sequence
(`exists_pairing_figureEight`, `inclusion_collarAction_chebyshevS_figureEight`). The lattice
theorem `FigureEight.IsLattice.exists_basis_lift` replaces the explicit lift and the matrices of
`s` and `Y`, giving freeness and the divisibility by `1 - q² X²` of the paper's technical lemma;
`DAHA.RankOne.formalDeformation` draws the consequences. That two free nonsymmetric modules are
isomorphic, which the paper does not need, is `FigureEight.IsLattice.existsUnique_linearEquiv`. -/
theorem figureEight_daha_deformation_proved
    {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (hK : K.IsotopicB Knot.figureEight.toSphere)
    (A : (ℂ[T;T⁻¹])ˣ) (hA : (A : ℂ[T;T⁻¹]) = LaurentPolynomial.T 1)
    (q t : OneParameterRingˣ)
    (hq : (q : OneParameterRing) = algebraMap ℂ[T;T⁻¹] _ (A : ℂ[T;T⁻¹]))
    (ht : (t : OneParameterRing) = LaurentPolynomial.T 1) :
    (∃! ρ, IsKnotPeripheralAction (R := ℂ[T;T⁻¹]) K A ρ) ∧
    ∀ ρ, IsKnotPeripheralAction (R := ℂ[T;T⁻¹]) K A ρ →
    (∃ (M : Type) (_ : AddCommGroup M) (_ : Module (CrossedProduct ℂ[T;T⁻¹] A) M)
        (_ : Module ℂ[T;T⁻¹] M) (_ : IsScalarTower ℂ[T;T⁻¹] (CrossedProduct ℂ[T;T⁻¹] A) M)
        (η : KnotSkeinModule K ℂ[T;T⁻¹] A →ₗ[ℂ[T;T⁻¹]] M)
        (M' : Type) (_ : AddCommGroup M')
        (_ : Module (CrossedProduct OneParameterRing q) M')
        (_ : Module OneParameterRing M') (_ : Module ℂ[T;T⁻¹] M')
        (_ : IsScalarTower OneParameterRing
          (CrossedProduct OneParameterRing q) M')
        (_ : IsScalarTower ℂ[T;T⁻¹] OneParameterRing M') (ψ : M →ₗ[ℂ[T;T⁻¹]] M'),
      IsNonsymmetricModule ρ η ∧ IsFreeOverX A M ∧ IsCoefficientExtension (q := A) q ψ) ∧
    (∀ (M : Type) [AddCommGroup M] [Module (CrossedProduct ℂ[T;T⁻¹] A) M] [Module ℂ[T;T⁻¹] M]
      [IsScalarTower ℂ[T;T⁻¹] (CrossedProduct ℂ[T;T⁻¹] A) M]
      (η : KnotSkeinModule K ℂ[T;T⁻¹] A →ₗ[ℂ[T;T⁻¹]] M),
      IsNonsymmetricModule ρ η → IsFreeOverX A M →
        (∃ φ : InducedModule ρ →ₗ[CrossedProduct ℂ[T;T⁻¹] A] M,
          (∀ v, φ (toInducedModule ρ v) = η v) ∧
          (∀ z : InducedModule ρ, φ z = 0 → ((A : ℂ[T;T⁻¹]) ^ 4 - 1) • z = 0) ∧
          ∀ y : M, ((A : ℂ[T;T⁻¹]) ^ 4 - 1) • y ∈ LinearMap.range φ) ∧
        ∀ (M₂ : Type) [AddCommGroup M₂] [Module (CrossedProduct ℂ[T;T⁻¹] A) M₂]
          [Module ℂ[T;T⁻¹] M₂] [IsScalarTower ℂ[T;T⁻¹] (CrossedProduct ℂ[T;T⁻¹] A) M₂]
          (η₂ : KnotSkeinModule K ℂ[T;T⁻¹] A →ₗ[ℂ[T;T⁻¹]] M₂),
          IsNonsymmetricModule ρ η₂ → IsFreeOverX A M₂ →
            ∃! e : M ≃ₗ[CrossedProduct ℂ[T;T⁻¹] A] M₂, ∀ v, e (η v) = η₂ v) ∧
    ∀ (M : Type) [AddCommGroup M] [Module (CrossedProduct ℂ[T;T⁻¹] A) M] [Module ℂ[T;T⁻¹] M]
      [IsScalarTower ℂ[T;T⁻¹] (CrossedProduct ℂ[T;T⁻¹] A) M]
      (η : KnotSkeinModule K ℂ[T;T⁻¹] A →ₗ[ℂ[T;T⁻¹]] M)
      (M' : Type) [AddCommGroup M'] [Module (CrossedProduct OneParameterRing q) M']
      [Module OneParameterRing M'] [Module ℂ[T;T⁻¹] M']
      [IsScalarTower OneParameterRing
        (CrossedProduct OneParameterRing q) M']
      [IsScalarTower ℂ[T;T⁻¹] OneParameterRing M'] (ψ : M →ₗ[ℂ[T;T⁻¹]] M'),
      IsNonsymmetricModule ρ η → IsFreeOverX A M → IsCoefficientExtension (q := A) q ψ →
        Function.Injective (localizationMap A M) ∧
        Function.Injective (localizationMap q M') ∧
        (∀ a ∈ deformedAlgebra q t 1, ∀ x : M', ∃ y,
          a • localizationMap q M' x = localizationMap q M' y) ∧
        (letI : Module ℂ[T;T⁻¹]
            (OneParameterRing ⊗[ℂ[T;T⁻¹]] KnotSkeinModule K ℂ[T;T⁻¹] A) :=
          Module.compHom _ (LaurentPolynomial.eval₂
            (algebraMap ℂ OneParameterRing) t)
        Module.Flat ℂ[T;T⁻¹]
          (OneParameterRing ⊗[ℂ[T;T⁻¹]] KnotSkeinModule K ℂ[T;T⁻¹] A)) ∧
        ∃ (act : sphericalAlgebra q t 1 →ₙₐ[OneParameterRing]
            Module.End OneParameterRing
              (OneParameterRing ⊗[ℂ[T;T⁻¹]] KnotSkeinModule K ℂ[T;T⁻¹] A))
          (sp : OneParameterRing ⊗[ℂ[T;T⁻¹]] KnotSkeinModule K ℂ[T;T⁻¹] A →ₗ[ℂ[T;T⁻¹]]
            KnotSkeinModule K ℂ[T;T⁻¹] A),
          Function.Injective ((ψ.comp η).liftBaseChange OneParameterRing) ∧
          (∀ y, y ∈ LinearMap.range ((ψ.comp η).liftBaseChange OneParameterRing) ↔
            symmetrizer q • y = y) ∧
          (∀ a x, localizationMap q M' ((ψ.comp η).liftBaseChange OneParameterRing
              (act a x)) =
            (a : DifferenceAlgebra OneParameterRing q) • localizationMap q M'
              ((ψ.comp η).liftBaseChange OneParameterRing x)) ∧
          (∃ he, act ⟨toDifferenceAlgebra q (symmetrizer q), he⟩ = 1) ∧
          Function.Surjective sp ∧
          (∀ x, sp x = 0 ↔ ∃ y, x = ((t : OneParameterRing) - 1) • y) ∧
          (∀ x, sp ((1 : OneParameterRing) ⊗ₜ[ℂ[T;T⁻¹]] x) = x) ∧
          ∀ v : ℤ × ℤ, ∃ hv, ∀ x, sp (act ⟨deformedThreaded q t 1 v, hv⟩ x) =
            ρ (QuantumTorus.threaded A detForm v) (sp x) := by
  refine ⟨existsUnique_isKnotPeripheralAction K _ A, fun ρ hρ => ?_⟩
  obtain ⟨Ψ, l, hinj, -, hw, hL⟩ :=
    exists_pairing_figureEight (F := FractionRing ℂ[T;T⁻¹]) hK hA hρ
  refine ⟨?_, fun M _ _ _ _ η hη hfree =>
      ⟨exists_inducedModule_comparison ρ hη, fun M₂ _ _ _ _ η₂ hη₂ =>
        hL.existsUnique_linearEquiv hA hinj hw M hη hfree M₂ hη₂⟩,
    fun M _ _ _ _ η M' _ _ _ _ _ _ ψ hη hfree => formalDeformation hq ht hη hfree
      (hL.exists_sub_smul_eq hA hinj hw M hη hfree)⟩
  obtain ⟨M, i₁, i₂, i₃, i₄, η, hη, hfree⟩ := hL.exists_free_symmetricPart hA hinj hw
  obtain ⟨M', j₁, j₂, j₃, j₄, j₅, j₆, ψ, hψ⟩ := formalDeformation_exists hq M
  exact ⟨M, i₁, i₂, i₃, i₄, η, M', j₁, j₂, j₃, j₄, j₅, j₆, ψ, hη, hfree, hψ⟩

end Skein

end
