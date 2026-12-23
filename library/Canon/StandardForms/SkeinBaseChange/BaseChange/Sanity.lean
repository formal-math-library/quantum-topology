import Canon.StandardForms.SkeinBaseChange.BaseChange
import Canon.StandardForms.SkeinBaseChange.InducedMap.Sanity
import Canon.Lemmas.StandardForms.SkeinBaseChange.Algebra.Braiding

/-!
# Tests for the natural map to the skein module over the field

* On the manifold without points the natural map exists and is bijective; for every 3-manifold this
  is the theorem `StandardForms.SkeinBaseChange.skeinModule_baseChange`. There is at most one
  natural map.
* It sends the class of the empty graph to that of the empty graph, and the unknot of the
  3-sphere coloured `V` to the unknot coloured `F ⊗ V`.
* On the manifold without points the zero map is not the natural map.
* Extension of scalars carries the braiding and the twist of the category over the Laurent
  polynomials to those of the category over the field.
-/

namespace StandardForms.SkeinBaseChange.BaseChangeTests

open CategoryTheory MonoidalCategory QuantumGroup TensorProduct RibbonGraphB
open scoped LaurentPolynomial Manifold ContDiff

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {q : ℤ[T;T⁻¹]ˣ}
  (D : RibbonDatum G ℤ[T;T⁻¹] q) (hD : (D.qRoot : ℤ[T;T⁻¹]) = LaurentPolynomial.T 1)
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold J ∞ M] {o : Manifold.Orientation J M}

/-- On the manifold without points the natural map exists and is bijective. -/
theorem exists_isGenericBaseChange_of_isEmpty [IsEmpty M] :
    ∃ φ : FractionRing ℤ[T;T⁻¹] ⊗[ℤ[T;T⁻¹]]
        RibbonSkein.skeinModule ℤ[T;T⁻¹] (D.laurentRibbon hD).twist o →ₗ[FractionRing ℤ[T;T⁻¹]]
      RibbonSkein.skeinModule (FractionRing ℤ[T;T⁻¹]) (genericRibbon D hD).twist o,
      IsGenericBaseChange D hD φ ∧ Function.Bijective φ :=
  InducedMapTests.exists_isInducedMap_of_isEmpty (genericExtension D hD) _ _

/-- There is at most one natural map. -/
theorem isGenericBaseChange_unique
    {φ ψ : FractionRing ℤ[T;T⁻¹] ⊗[ℤ[T;T⁻¹]]
        RibbonSkein.skeinModule ℤ[T;T⁻¹] (D.laurentRibbon hD).twist o →ₗ[FractionRing ℤ[T;T⁻¹]]
      RibbonSkein.skeinModule (FractionRing ℤ[T;T⁻¹]) (genericRibbon D hD).twist o}
    (hφ : IsGenericBaseChange D hD φ) (hψ : IsGenericBaseChange D hD ψ) : φ = ψ :=
  InducedMapTests.isInducedMap_unique (genericExtension D hD) _ _ hφ hψ

/-- The class of the empty graph goes to the class of the empty graph. -/
theorem isGenericBaseChange_void
    {φ : FractionRing ℤ[T;T⁻¹] ⊗[ℤ[T;T⁻¹]]
        RibbonSkein.skeinModule ℤ[T;T⁻¹] (D.laurentRibbon hD).twist o →ₗ[FractionRing ℤ[T;T⁻¹]]
      RibbonSkein.skeinModule (FractionRing ℤ[T;T⁻¹]) (genericRibbon D hD).twist o}
    (hφ : IsGenericBaseChange D hD φ) :
    φ (1 ⊗ₜ RibbonSkein.skeinModule.mk ℤ[T;T⁻¹] (D.laurentRibbon hD).twist (InManifold.void o)) =
      RibbonSkein.skeinModule.mk (FractionRing ℤ[T;T⁻¹]) (genericRibbon D hD).twist
        (InManifold.void o) :=
  hφ _ _ (Or.inl ⟨rfl, rfl⟩)

/-- The unknot coloured `V` goes to the unknot coloured `F ⊗ V`. -/
theorem isGenericBaseChange_roundGraph
    {φ : FractionRing ℤ[T;T⁻¹] ⊗[ℤ[T;T⁻¹]] RibbonSkein.skeinModule ℤ[T;T⁻¹]
        (D.laurentRibbon hD).twist (Manifold.sphereOrientation 3) →ₗ[FractionRing ℤ[T;T⁻¹]]
      RibbonSkein.skeinModule (FractionRing ℤ[T;T⁻¹]) (genericRibbon D hD).twist
        (Manifold.sphereOrientation 3)}
    (hφ : IsGenericBaseChange D hD φ) (V : (D.laurentRibbon hD).Obj) (d : Bool) :
    φ (1 ⊗ₜ RibbonSkein.skeinModule.mk ℤ[T;T⁻¹] (D.laurentRibbon hD).twist (roundGraph V d)) =
      RibbonSkein.skeinModule.mk (FractionRing ℤ[T;T⁻¹]) (genericRibbon D hD).twist
        (roundGraph ((genericExtension D hD).obj V) d) :=
  hφ _ _ ((RecolourTests.isRecolouring_roundGraph_iff _ V _ d).2 rfl)

/-- On the manifold without points the natural map does not vanish. -/
theorem not_isGenericBaseChange_zero [IsEmpty M] :
    ¬ IsGenericBaseChange (o := o) D hD 0 := fun h => by
  obtain ⟨e, he⟩ := RibbonSkein.RibbonCoefficientsSanity.exists_linearEquiv_of_isEmpty
    (V := (genericRibbon D hD).Obj) (k := FractionRing ℤ[T;T⁻¹])
    (θ := (genericRibbon D hD).twist) o
  have h0 := isGenericBaseChange_void D hD h
  rw [LinearMap.zero_apply] at h0
  rw [← h0, map_zero] at he
  exact zero_ne_one he

/-- **The braidings and the twists correspond.** Those over the Laurent polynomials and those over
the field are determined by their values on highest weight vectors, and extension of scalars
carries the ones to the others. -/
theorem genericExtension_braiding_twist (V W : (D.laurentRibbon hD).Obj) :
    (Functor.LaxMonoidal.μ (genericExtension D hD) V W ≫
        (genericExtension D hD).map (β_ V W).hom) =
      ((β_ ((genericExtension D hD).obj V) ((genericExtension D hD).obj W)).hom ≫
        Functor.LaxMonoidal.μ (genericExtension D hD) W V) ∧
    (genericExtension D hD).map ((D.laurentRibbon hD).twist.hom.app V) =
      (genericRibbon D hD).twist.hom.app ((genericExtension D hD).obj V) :=
  ⟨genericExtension_braided D hD V W, genericExtension_twist D hD V⟩

end StandardForms.SkeinBaseChange.BaseChangeTests
