import Canon.Skein.GSkein.Statements
import Canon.Bridge.Proofs.QuantumGroup.RepQ.Colours
import Canon.Bridge.Proofs.Skein.Ribbon.Finite
import Canon.Bridge.Proofs.Skein.Ribbon.Relations
import Mathlib.RingTheory.Localization.Submodule

/-!
# Proof of the finiteness theorem for `G`-skein modules

The category `Rep_q^fd(G)` over the Laurent polynomials has colours for counting, and pictures of
graphs given by curves and squares carry relations of their drawings to skein relations.
-/

open scoped LaurentPolynomial Manifold TensorProduct

namespace QuantumGroup

-- Further imports change the instance found for unique sums of `ℤ`; with this priority the theorem
-- elaborates as in the statements file.
attribute [local instance 2000] TwoUniqueSums.of_covariant_left in
/-- **Finiteness theorem for `G`-skein modules.**

Route: the published proof extends scalars to formal power series and writes the module of a
Heegaard splitting as a tensor product over the internal skein algebra of a surface (Corollary 4.2).
The algebra and its two modules are deformation quantisations (Proposition 2.31, Theorem 2.32) of
Lagrangians in a symplectic leaf (Theorem 2.14 and Proposition 4.3 of Gunningham, Jordan and
Safronov 2019), and such a product is finite-dimensional (Theorem 3.6). Departure: none of these
results is used. The skein module of graphs given by curves and squares maps onto ours, as pictures
of such graphs carry relations to relations
(`RibbonSkein.OtherBridge.sum_smul_mk_eq_zero_of_drawings`,
`RibbonSkein.OtherBridge.exists_surjective_of_pictures`), and `Rep_q^fd(G)` has colours for counting
(`QuantumGroup.RibbonDatum.nonempty_skeinColours_laurentRibbon`). A Morse function gives two graph
models of each component, whose states with these colours span and are told apart by loops, and this
bounds the dimension (`Canon.RibbonSkeinModule.finite_of_hasColours`). -/
theorem finiteDimensional_fractionRing_tensor_skeinModule_proved
    {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
    (G : ReductiveDatum I Λ) {q : ℤ[T;T⁻¹]ˣ} (D : RibbonDatum G ℤ[T;T⁻¹] q)
    (hD : (D.qRoot : ℤ[T;T⁻¹]) = LaurentPolynomial.T 1)
    (hB : ∀ x : Λ, (∀ y : Λ, D.form x y = 0) → x = 0)
    (M : BordismB.ClosedOrientedManifold 3) :
    FiniteDimensional (FractionRing ℤ[T;T⁻¹])
      (TensorProduct ℤ[T;T⁻¹] (FractionRing ℤ[T;T⁻¹])
        (RibbonSkein.skeinModule ℤ[T;T⁻¹] (D.laurentRibbon hD).twist M.orientation)) := by
  have : IsNoetherianRing ℤ[T;T⁻¹] :=
    IsLocalization.isNoetherianRing (Submonoid.powers (Polynomial.X : Polynomial ℤ)) _ inferInstance
  let := TensorCat.toOtherRibbonCategory (D.laurentRibbon hD).twist (D.laurentRibbon hD).isRibbon
  obtain ⟨C⟩ := D.nonempty_skeinColours_laurentRibbon hD hB
  exact RibbonSkein.OtherBridge.finite_baseChange_skeinModule (IsFractionRing.injective _ _)
    (D.laurentRibbon hD).isRibbon M.orientation C
    (RibbonSkein.OtherBridge.sum_smul_mk_eq_zero_of_drawings (D.laurentRibbon hD).isRibbon)

end QuantumGroup
