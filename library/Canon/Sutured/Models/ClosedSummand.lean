/-
Sutured manifolds with a closed component.
-/
import Canon.Lemmas.Manifold.Orientation.Sum
import Canon.Sutured.Basic

/-!
# Sutured manifolds with a closed component

The disjoint union of a sutured manifold without tori and a closed manifold, with the annuli, `R₊`
and `R₋` of the former.

## Main definitions

* `Sutured.Test.besideClosed`: the sutured structure on the disjoint union.
-/

open scoped Manifold ContDiff
open Set Manifold Topology

noncomputable section

namespace Sutured.Test

variable {M N : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [TopologicalSpace N] [ChartedSpace (EuclideanHalfSpace 3) N] [BoundarylessManifold (𝓡∂ 3) N]

/-- The boundary of the union is that of the first manifold. -/
theorem boundary_besideClosed :
    (𝓡∂ 3).boundary (M ⊕ N) = Sum.inl '' (𝓡∂ 3).boundary M := by
  rw [ModelWithCorners.boundary_disjointUnion,
    ModelWithCorners.Boundaryless.boundary_eq_empty (M := N), image_empty, union_empty]

variable [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] [IsManifold (𝓡∂ 3) ∞ N]
  [CompactSpace N] [T2Space N] {o : Manifold.Orientation (𝓡∂ 3) M}

/-- The disjoint union of a sutured manifold without tori and a closed manifold. -/
def besideClosed (γ : SuturedManifold o) (hγ : γ.tori = ∅) (o' : Manifold.Orientation (𝓡∂ 3) N) :
    SuturedManifold (o.sum o') where
  numAnnuli := γ.numAnnuli
  collar i := ⟨Sum.inl ∘ γ.collar i, ContMDiff.inl.comp (γ.collar i).contMDiff⟩
  collar_isEmbedding i := IsEmbedding.inl.comp (γ.collar_isEmbedding i)
  collar_subset i := by
    rw [boundary_besideClosed]
    rintro _ ⟨p, rfl⟩
    exact mem_image_of_mem _ (γ.collar_subset i (mem_range_self p))
  collar_disjoint i j h := disjoint_left.2 fun _ ⟨p, hp⟩ ⟨q, hq⟩ =>
    disjoint_left.1 (γ.collar_disjoint h) (mem_range_self p)
      ⟨q, Sum.inl_injective (hq.trans hp.symm)⟩
  tori := ∅
  rPlus := Sum.inl '' γ.rPlus
  rMinus := Sum.inl '' γ.rMinus
  isClosed_tori := isClosed_empty
  isClosed_rPlus := IsClosedEmbedding.inl.isClosedMap _ γ.isClosed_rPlus
  isClosed_rMinus := IsClosedEmbedding.inl.isClosedMap _ γ.isClosed_rMinus
  disjoint_rPlus_rMinus := (disjoint_image_iff Sum.inl_injective).2 γ.disjoint_rPlus_rMinus
  disjoint_tori := empty_disjoint _
  disjoint_tori_collar _ := empty_disjoint _
  tori_torus _ h := h.elim
  boundary_eq := by
    rw [boundary_besideClosed, γ.boundary_eq, hγ, union_empty, union_empty, image_union,
      image_union, image_iUnion]
    simp only [← image_comp]
    rfl
  mem_rPlus_iff i p := Sum.inl_injective.mem_set_image.trans (γ.mem_rPlus_iff i p)
  mem_rMinus_iff i p := Sum.inl_injective.mem_set_image.trans (γ.mem_rMinus_iff i p)
  positive i z t ν h := by
    obtain ⟨hb, ε, hε, h⟩ := h
    have hb' : (𝓡∂ 3).IsBoundaryPoint (γ.collar i (z, t)) :=
      γ.collar_subset i (mem_range_self (z, t))
    obtain ⟨b, hb, hbo⟩ := γ.positive i z t ν
      ⟨hb', ε, hε, fun r h1 h2 => by simpa using h r h1 h2⟩
    have e : ∀ (c : ℝ → M) (r : ℝ), mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) c r (1 : ℝ) =
        mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) (Sum.inl ∘ c : ℝ → M ⊕ N) r (1 : ℝ) := fun c r =>
      (DFunLike.congr_fun (mfderiv_inl_comp c r) (1 : ℝ)).symm
    exact ⟨b, fun k => (hb k).trans (congrFun (congrArg₂ (fun u v => ![ν, u, v]) (e _ _) (e _ _)) _),
      hbo⟩

end Sutured.Test
