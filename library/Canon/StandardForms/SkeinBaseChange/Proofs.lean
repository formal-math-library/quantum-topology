import Canon.Lemmas.StandardForms.SkeinBaseChange.Proofs.Inverse.Assembly
import Canon.Lemmas.StandardForms.SkeinBaseChange.Proofs.Inverse.GenericFacts
import Canon.Skein.GSkein.Proofs
import Canon.StandardForms.SkeinBaseChange.Statements
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# Proof of the change of scalars for the skein module of `Rep_q^fd(G)`

The natural map from the skein module over `ℤ[T, T⁻¹]`, extended to the field of fractions, to
the skein module of the category over that field is an isomorphism. So the latter has finite
dimension on a closed 3-manifold when the form of the data is nondegenerate.

## Main results

* `StandardForms.SkeinBaseChange.finiteDimensional_skeinModule_generic`: finite dimension from
  the isomorphism.
* `StandardForms.SkeinBaseChange.skeinModule_baseChange_proved`: the isomorphism and the finite
  dimension.
-/

open CategoryTheory QuantumGroup TensorProduct
open scoped LaurentPolynomial Manifold ContDiff

namespace StandardForms.SkeinBaseChange

/-- A skein module at generic parameter of a closed oriented 3-manifold which is isomorphic to
the extension of scalars of the one over `ℤ[T, T⁻¹]` has finite dimension, if the form of the
data is nondegenerate. -/
theorem finiteDimensional_skeinModule_generic {I : Type*} [Fintype I] {Λ : Type*}
    [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] (G : ReductiveDatum I Λ)
    {q : ℤ[T;T⁻¹]ˣ} (D : RibbonDatum G ℤ[T;T⁻¹] q)
    (hD : (D.qRoot : ℤ[T;T⁻¹]) = LaurentPolynomial.T 1)
    (hB : ∀ x : Λ, (∀ y : Λ, D.form x y = 0) → x = 0) (N : BordismB.ClosedOrientedManifold 3)
    (φ : (FractionRing ℤ[T;T⁻¹] ⊗[ℤ[T;T⁻¹]]
        RibbonSkein.skeinModule ℤ[T;T⁻¹] (D.laurentRibbon hD).twist N.orientation)
        ≃ₗ[FractionRing ℤ[T;T⁻¹]]
      RibbonSkein.skeinModule (FractionRing ℤ[T;T⁻¹]) (genericRibbon D hD).twist N.orientation) :
    FiniteDimensional (FractionRing ℤ[T;T⁻¹])
      (RibbonSkein.skeinModule (FractionRing ℤ[T;T⁻¹]) (genericRibbon D hD).twist
        N.orientation) :=
  have := finiteDimensional_fractionRing_tensor_skeinModule_proved G D hD hB N
  φ.finiteDimensional

/-- **The skein module of the category over the field.**

Route: the source uses the comparison and writes out no proof of it, so the argument is a
departure. The natural map exists (`exists_isInducedMap`), as extension of scalars is braided,
keeps twists and is semilinear. It is bijective (`exists_linearEquiv_isInducedMap`), as every
object over the field is isomorphic to an extended lattice (`exists_genericExtension_iso`) and
every morphism between extended objects is extended after clearing denominators
(`exists_smul_eq_genericExtension_map`): a graph over the field is recoloured by lattices, the
colours of its coupons are multiplied by denominators and the class is divided by their product.
Invariance under a change of the colours of the ribbons along isomorphisms is proved by putting
little coupons on the ribbons (`prod_smul_eq_recolour`). Finite dimension is the finiteness
theorem (`finiteDimensional_fractionRing_tensor_skeinModule_proved`) carried along the
isomorphism. -/
theorem skeinModule_baseChange_proved {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ]
    [Module.Free ℤ Λ] [Module.Finite ℤ Λ] (G : ReductiveDatum I Λ) {q : ℤ[T;T⁻¹]ˣ}
    (D : RibbonDatum G ℤ[T;T⁻¹] q) (hD : (D.qRoot : ℤ[T;T⁻¹]) = LaurentPolynomial.T 1)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (_hE : Module.finrank ℝ E = 3) {H : Type*} [TopologicalSpace H] (J : ModelWithCorners ℝ E H)
    {M : Type*} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [ChartedSpace H M]
    [IsManifold J ∞ M] (o : Manifold.Orientation J M) :
    (∃ φ : (FractionRing ℤ[T;T⁻¹] ⊗[ℤ[T;T⁻¹]]
          RibbonSkein.skeinModule ℤ[T;T⁻¹] (D.laurentRibbon hD).twist o) ≃ₗ[FractionRing ℤ[T;T⁻¹]]
        RibbonSkein.skeinModule (FractionRing ℤ[T;T⁻¹]) (genericRibbon D hD).twist o,
      IsGenericBaseChange D hD φ.toLinearMap) ∧
    ((∀ x : Λ, (∀ y : Λ, D.form x y = 0) → x = 0) →
      ∀ N : BordismB.ClosedOrientedManifold 3,
        FiniteDimensional (FractionRing ℤ[T;T⁻¹])
          (RibbonSkein.skeinModule (FractionRing ℤ[T;T⁻¹]) (genericRibbon D hD).twist
            N.orientation)) := by
  refine ⟨exists_linearEquiv_isInducedMap (o := o) (F := genericExtension D hD)
    (D.laurentRibbon hD).isRibbon (genericRibbon D hD).isRibbon (genericExtension_twist D hD)
    (genericExtension_map_smul D hD) (exists_smul_eq_genericExtension_map D hD)
    (exists_genericExtension_iso D hD), fun hB N => ?_⟩
  obtain ⟨φ, -⟩ := exists_linearEquiv_isInducedMap (o := N.orientation)
    (F := genericExtension D hD) (D.laurentRibbon hD).isRibbon (genericRibbon D hD).isRibbon
    (genericExtension_twist D hD) (genericExtension_map_smul D hD)
    (exists_smul_eq_genericExtension_map D hD) (exists_genericExtension_iso D hD)
  exact finiteDimensional_skeinModule_generic G D hD hB N φ

end StandardForms.SkeinBaseChange
