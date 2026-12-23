/-
Statement of Cooke's theorem on the free cocompletion of the skein category of a surface.
-/
import Canon.CategoryTheory.Linear.CauchyTensor
import Canon.CategoryTheory.Linear.CompactProjective
import Canon.CategoryTheory.Linear.DayConvolutionExtension
import Canon.FactorizationHomology.Coefficient
import Canon.FactorizationHomology.Manifold
import Canon.FactorizationHomology.SurfaceHomology
import Canon.PrTensor.LFPOperad
import Canon.PrTensor.OperadObject
import Canon.RibbonGraph.Skein
import Canon.RibbonGraph.Surface.Oriented
import Canon.TensorCat.Ribbon
import Mathlib.CategoryTheory.Abelian.Basic
import Mathlib.CategoryTheory.Presentable.LocallyPresentable

/-!
# Skein categories and factorisation homology

The statement of Theorem 3 of Cooke, *Excision of skein categories and factorisation homology*:
for a small abelian linear ribbon category `A` over a commutative ring, the free cocompletion of
the skein category of an oriented surface is the factorisation homology of the surface with
coefficients in the free cocompletion of `A`, and the Cauchy completion of the skein category is
the category of compact projective objects of this factorisation homology.
-/

open CategoryTheory MonoidalCategory TopologicalSpace Simplicial
open scoped Manifold ContDiff

universe w

namespace RibbonGraphB

/-- **Cooke, Theorem 3.** Let `k` be a commutative ring and `A` a small abelian `k`-linear ribbon
category with twist `θ`; the free cocompletion is defined for small categories. The category
`Free(A)` of `k`-linear presheaves on `A` is locally finitely presentable. The ribbon monoidal
structure of `A` extends to `Free(A)` by Day convolution: there is a braided monoidal structure on
`Free(A)` that is the Day convolution extension of that of `A`, and the twist of `A` acts on a
presheaf by an automorphism `ϑ` that satisfies the balancing axiom. The rest holds for every
braided monoidal structure on `Free(A)` that is the Day convolution extension, with that `ϑ`.
There is an algebra over
the oriented disks of dimension two in `LFP_k`, the locally finitely presentable `k`-linear
categories with the cocontinuous `k`-linear functors that preserve compact objects, given by
`Free(A)` with this structure.
For every such algebra the factorisation homology computed in `LFP_k` exists, a functor `F` on
oriented surfaces, and its value at every oriented surface `M`, finitary as all surfaces of the
source, is a locally finitely presentable category `C` such that the category of `k`-linear
presheaves on the skein category of `M` with coefficients in `A` is equivalent to `C`, and the
Cauchy completion of this skein category is equivalent to the full subcategory of compact
projective objects of `C`, both by `k`-linear equivalences.

Catalogue: qt-thm-free-cocompletions-of-skein-categories-are-lfp-factorisation
First proved or stated (we believe): Cooke (2023), Excision of skein categories and factorisation homology.
See more: cooke-excision-skein-categories p.22 ; cooke-excision-skein-categories p.4
Convention: `A` is small: `Free(C)` is defined for small `C` only, and an essentially small `A` is equivalent to a small one; surfaces are finitary and without boundary: the source's factorisation homology is defined for the manifolds of Definition 2.10 only; an extension exists, and the claims hold for each. -/
theorem free_skeinCat_equivalence_factorizationHomology (k : Type w) [CommRing k] (A : Type w)
    [SmallCategory A] [MonoidalCategory A] [BraidedCategory A] [RightRigidCategory A]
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
                  (_ : e.functor.Additive), e.functor.Linear k := sorry

end RibbonGraphB
