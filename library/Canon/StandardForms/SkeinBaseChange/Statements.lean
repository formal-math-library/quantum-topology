import Canon.StandardForms.SkeinBaseChange.BaseChange
import Canon.Skein.Module.RibbonCoefficients
import Canon.Bordism.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Defs

/-!
# The skein module of the category over the field

The skein module of `Rep_q^fd(G)` over `ℤ[q^(1/d), q^(-1/d)]`, with scalars extended to the field
of fractions, and the skein module of the ribbon category over that field.
-/

open CategoryTheory QuantumGroup TensorProduct
open scoped LaurentPolynomial Manifold ContDiff

namespace StandardForms.SkeinBaseChange

/-- **The skein module of the category over the field.** Let `G` be a connected reductive group
with data `D` over `k = ℤ[T, T⁻¹]`, `T = q^(1/d)`, let `F` be the field of fractions of `k`, let
`A` be the ribbon category `Rep_q^fd(G)` over `k` and `A_F` the one over `F`.

For every oriented 3-manifold `M` there is an `F`-linear isomorphism from `F ⊗_k Sk_A(M)` to
`Sk_{A_F}(M)` which is the natural map: it sends `1 ⊗ [T]` to the class of `T` recoloured by
extension of scalars `V ↦ F ⊗_k V`.  If moreover the form `B` of the data is nondegenerate, as
in the finiteness theorem, then for closed `M` the skein module of `A_F` has finite dimension.

Catalogue: qt-thm-w-std-skein-module-of-the-category-over-the-field

See more: gjs-finiteness-skein-modules p.33
See more: gjs-finiteness-skein-modules p.16
Convention: G with data whose form B is nondegenerate is the setting of the finiteness theorem, false without it; the isomorphism needs no such hypothesis. M may have boundary; its graphs are those without ends. The natural map is pinned on the classes of graphs, which span. -/
theorem skeinModule_baseChange {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ]
    [Module.Free ℤ Λ] [Module.Finite ℤ Λ] (G : ReductiveDatum I Λ) {q : ℤ[T;T⁻¹]ˣ}
    (D : RibbonDatum G ℤ[T;T⁻¹] q) (hD : (D.qRoot : ℤ[T;T⁻¹]) = LaurentPolynomial.T 1)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (hE : Module.finrank ℝ E = 3) {H : Type*} [TopologicalSpace H] (J : ModelWithCorners ℝ E H)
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
            N.orientation)) :=
  sorry

end StandardForms.SkeinBaseChange
