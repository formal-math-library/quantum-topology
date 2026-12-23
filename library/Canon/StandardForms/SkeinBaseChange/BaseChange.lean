import Canon.StandardForms.SkeinBaseChange.GenericRibbon
import Canon.StandardForms.SkeinBaseChange.InducedMap

/-!
# The natural map from the skein module over `ℤ[T, T⁻¹]` to that over the field

The skein module of `Rep_q^fd(G)` over `k = ℤ[T, T⁻¹]`, with scalars extended to `F = ℚ(T)`, maps
naturally to the skein module of the category at generic `q`: the class of a graph goes to the
class of the same graph with colours `V` replaced by `F ⊗ V`.

## Main definitions

* `StandardForms.SkeinBaseChange.IsGenericBaseChange`: a linear map is this natural map.
-/

open CategoryTheory QuantumGroup TensorProduct
open scoped LaurentPolynomial Manifold ContDiff

noncomputable section

namespace StandardForms.SkeinBaseChange

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {q : ℤ[T;T⁻¹]ˣ}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold J ∞ M] {o : Manifold.Orientation J M}

/-- The `F`-linear map `φ : F ⊗_k Sk_A(M) → Sk_{A_F}(M)` is the **natural map**, for
`A = Rep_q^fd(G)` over `k = ℤ[T, T⁻¹]` and `A_F` the category at generic `q` over `F = ℚ(T)`: it
sends `1 ⊗ [T]` to the class of `T` recoloured by extension of scalars `V ↦ F ⊗_k V`.

See more: gjs-finiteness-skein-modules p.33
Convention: the natural map is the one induced by extension of scalars with its canonical comparisons; it is determined on the classes of graphs, which span. -/
def IsGenericBaseChange (D : RibbonDatum G ℤ[T;T⁻¹] q)
    (hD : (D.qRoot : ℤ[T;T⁻¹]) = LaurentPolynomial.T 1)
    (φ : FractionRing ℤ[T;T⁻¹] ⊗[ℤ[T;T⁻¹]]
        RibbonSkein.skeinModule ℤ[T;T⁻¹] (D.laurentRibbon hD).twist o →ₗ[FractionRing ℤ[T;T⁻¹]]
      RibbonSkein.skeinModule (FractionRing ℤ[T;T⁻¹]) (genericRibbon D hD).twist o) : Prop :=
  IsInducedMap (genericExtension D hD) (D.laurentRibbon hD).twist (genericRibbon D hD).twist φ

end StandardForms.SkeinBaseChange

end
