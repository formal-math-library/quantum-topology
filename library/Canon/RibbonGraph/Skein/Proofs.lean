/-
Cooke's theorem on the free cocompletion of the skein category of a surface: the proof.
-/
import Canon.Bridge.Proofs.SkeinHomology.Algebra
import Canon.Bridge.Proofs.SkeinHomology.Coefficients.PointsSystems
import Canon.Bridge.Proofs.SkeinHomology.PointsHomology
import Canon.Lemmas.CategoryTheory.Linear.DayTensor.Extension
import Canon.RibbonGraph.Skein.Statements

/-!
# Skein categories and factorisation homology: proof

The presheaves on a ribbon category carry Day convolution with the twist and so give an algebra
over the oriented discs. The points and coupons at families of planes compute its values at unions
of smooth discs by skein categories, and skein categories are local for these unions; so they
compute the factorisation homology of every surface.

## Main results

* `RibbonGraphB.free_skeinCat_equivalence_factorizationHomology_proved`: the theorem.
-/

open CategoryTheory MonoidalCategory TopologicalSpace Simplicial
open FactorizationHomology.Bridge
open scoped Manifold ContDiff

universe w

namespace RibbonGraphB

-- The quiver of a category is the one with which the statement was elaborated.
attribute [local instance 1100] CategoryStruct.toQuiver

/-- **Cooke, Theorem 3.**

Route: Proposition 3.19 is `CategoryTheory.Linear.isLocallyFinitelyPresentable_leftModule`. That
`Free(A)` with Day convolution and the twist is a framed `E₂`-algebra in `LFP_k` is
`CategoryTheory.Linear.exists_isDayConvolutionExtension_isTwist` and
`CategoryTheory.Linear.IsDayConvolutionExtension.exists_diskAlgebra`. The existence of factorisation
homology in `LFP_k` (Definition 2.15) is
`FactorizationHomology.Bridge.exists_isSurfaceFactorizationHomology_LFPOp`. Corollary 1.10, the
skein category of the disc is `A`, is `RibbonGraphB.SkeinCat.isEquivalence_pointCoupon_of_isRibbon`.
Proposition 3.26, the compact projective objects of the free cocompletion are the Cauchy completion,
is `CategoryTheory.cauchyCompletion.exists_equivalence_compactProjective`; it gives the second
equivalence from the first in
`DiskFunctor.LinearStructure.IsUniversal.exists_leftModule_equivalences`. Departures: Theorem 2.28
(with the excision of skein categories, Theorem 1.22, the comparison of relative tensor products,
Theorem 2.27, and the characterisation by excision, Theorem 2.18) and the preservation of Kan
extensions by free cocompletion are replaced by a direct computation of the left Kan extension as a
colimit over the unions of smooth discs of the surface: points and coupons at families of planes
identify the value of the algebra at such a union with the free cocompletion of its skein category
(`RibbonGraphB.nonempty_pointsSystem`, `RibbonGraphB.PointsSystem.nonempty_discReading`), and skein
categories are local for these unions (`RibbonGraphB.exists_restrict_iso_isSmoothDiscs`,
`RibbonGraphB.restrictMap_isSmoothDiscs_bijective`), so the free cocompletion of the skein category
of the surface is the colimit (`RibbonGraphB.exists_homology_of_discReading`). -/
theorem free_skeinCat_equivalence_factorizationHomology_proved (k : Type w) [CommRing k]
    (A : Type w) [SmallCategory A] [MonoidalCategory A] [BraidedCategory A] [RightRigidCategory A]
    [Abelian A] [Linear k A] [MonoidalPreadditive A] [MonoidalLinear k A] (θ : 𝟭 A ≅ 𝟭 A)
    (hθ : TensorCat.IsRibbon θ) :
    ∃ (_ : IsLocallyFinitelyPresentable.{w} (Linear.IsLinearPresheaf k A).FullSubcategory)
      (_ : IsLocallyPresentable.{w} (Linear.IsLinearPresheaf k A).FullSubcategory),
      (∃ (_ : MonoidalCategory (Linear.IsLinearPresheaf k A).FullSubcategory)
          (_ : BraidedCategory (Linear.IsLinearPresheaf k A).FullSubcategory)
          (ϑ : 𝟭 (Linear.IsLinearPresheaf k A).FullSubcategory ≅
            𝟭 (Linear.IsLinearPresheaf k A).FullSubcategory),
          Linear.IsDayConvolutionExtension k A ∧
            (∀ (P : (Linear.IsLinearPresheaf k A).FullSubcategory) (X : A),
              (ϑ.hom.app P).hom.app (Opposite.op X) = P.obj.map (θ.hom.app X).op) ∧
            TensorCat.IsTwist ϑ) ∧
      ∀ [MonoidalCategory (Linear.IsLinearPresheaf k A).FullSubcategory]
        [BraidedCategory (Linear.IsLinearPresheaf k A).FullSubcategory]
        (ϑ : 𝟭 (Linear.IsLinearPresheaf k A).FullSubcategory ≅
          𝟭 (Linear.IsLinearPresheaf k A).FullSubcategory),
        Linear.IsDayConvolutionExtension k A →
        (∀ (P : (Linear.IsLinearPresheaf k A).FullSubcategory) (X : A),
          (ϑ.hom.app P).hom.app (Opposite.op X) = P.obj.map (θ.hom.app X).op) →
        (∃ 𝔸 : (FactorizationHomology.Disk2Op.{w + 1} false false : SSet.{w + 2}) ⟶
            (PrTensor.LFPOp.{w} k : SSet.{w + 2}),
          FactorizationHomology.IsDiskAlgebra false false
            ((PrTensor.LFPOp k).ι ≫ PrTensor.PrOp.proj k) 𝔸 ∧
          FactorizationHomology.IsDiskAlgebraOf (𝔸 ≫ (PrTensor.LFPOp k).ι)
            ⟨(Linear.IsLinearPresheaf k A).FullSubcategory⟩ ϑ) ∧
        ∀ 𝔸 : (FactorizationHomology.Disk2Op.{w + 1} false false : SSet.{w + 2}) ⟶
            (PrTensor.LFPOp.{w} k : SSet.{w + 2}),
          FactorizationHomology.IsDiskAlgebra false false
            ((PrTensor.LFPOp k).ι ≫ PrTensor.PrOp.proj k) 𝔸 →
          FactorizationHomology.IsDiskAlgebraOf (𝔸 ≫ (PrTensor.LFPOp k).ι)
            ⟨(Linear.IsLinearPresheaf k A).FullSubcategory⟩ ϑ →
          ∃ F : (InfinityCat.underlying (FactorizationHomology.Mfld2Op.{w + 1} false).2 :
                SSet.{w + 2}) ⟶
              (InfinityCat.underlying ((PrTensor.LFPOp.{w} k).ι ≫ PrTensor.PrOp.proj k) :
                SSet.{w + 2}),
            FactorizationHomology.IsSurfaceFactorizationHomology.{w + 1, w} false false
              ((PrTensor.LFPOp k).ι ≫ PrTensor.PrOp.proj k) 𝔸 F ∧
            ∀ (M : Type w) [TopologicalSpace M] [T2Space M] [ParacompactSpace M]
              [ChartedSpace (ℝ × ℝ) M] [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M] [IsOrientedAtlas M],
              FactorizationHomology.IsFinitaryManifold 2 M →
              ∃ C : CategoryTheory.Pr.{w, w, w+1} k,
                (F.app _ (FactorizationHomology.Mfld2Op.vertex (orientedSurface.{w + 1} M))).1.1 =
                  PrTensor.PrOp.pt C ∧
                (∃ (e : (Linear.IsLinearPresheaf k (SkeinCat k θ (⊤ : Opens M))).FullSubcategory ≌
                    C.carrier) (_ : e.functor.Additive), e.functor.Linear k) ∧
                ∃ (e : cauchyCompletion k (SkeinCat k θ (⊤ : Opens M)) ≌
                    (Linear.IsCompactProjective k (X := C.carrier)).FullSubcategory)
                  (_ : e.functor.Additive), e.functor.Linear k := by
  refine ⟨Linear.isLocallyFinitelyPresentable_leftModule k A,
    Linear.isLocallyPresentable_leftModule k A,
    Linear.exists_isDayConvolutionExtension_isTwist k hθ.1, ?_⟩
  intro _ _ ϑ hD hϑ
  have := Linear.isLocallyPresentable_leftModule k A
  exact ⟨hD.exists_diskAlgebra hθ.1 hϑ, fun 𝔸 h𝔸 hA =>
    exists_homology_of_pointsSystem hθ hD hϑ h𝔸 hA fun M _ _ _ _ _ _ _ =>
      nonempty_pointsSystem k θ hθ M⟩

end RibbonGraphB
