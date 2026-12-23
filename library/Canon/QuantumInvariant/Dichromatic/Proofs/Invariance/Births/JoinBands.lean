/-
Bands and images of two links taken together.
-/
import Canon.Other.Proofs.Lemmas.Knot.SplitUnion.FramedLink
import Canon.Other.Proofs.Knot.Framed.Sphere

/-!
# Bands and images of two links taken together

## Main results

* `HandleCalculus.band_join`
* `HandleCalculus.image_join`
* `HandleCalculus.image_toFramedLink`
* `HandleCalculus.isApart_of_disjoint`
-/

noncomputable section

open Set
open scoped Manifold
open Canon (SpatialFramedLink)

namespace HandleCalculus

/-- The bands of two links taken together are those of the parts. -/
theorem band_join {A B : SpatialFramedLink} (h : A.IsApart B)
    (i : Fin A.numComponents ⊕ Fin B.numComponents) :
    (A.join B h).toFramedLink.band (finSumFinEquiv i) =
      Sum.elim A.toFramedLink.band B.toFramedLink.band i := by
  funext t
  rcases i with j | j
  · show (⟨(A.join B h).curve (Fin.castAdd _ j) t, (A.join B h).framing (Fin.castAdd _ j) t⟩ :
      TangentBundle (𝓡 3) (EuclideanSpace ℝ (Fin 3))) = ⟨A.curve j t, A.framing j t⟩
    rw [SpatialFramedLink.join_curve_left, SpatialFramedLink.join_framing_left]
  · show (⟨(A.join B h).curve (Fin.natAdd _ j) t, (A.join B h).framing (Fin.natAdd _ j) t⟩ :
      TangentBundle (𝓡 3) (EuclideanSpace ℝ (Fin 3))) = ⟨B.curve j t, B.framing j t⟩
    rw [SpatialFramedLink.join_curve_right, SpatialFramedLink.join_framing_right]

/-- The image of two links taken together is the union. -/
theorem image_join {A B : SpatialFramedLink} (h : A.IsApart B) :
    (A.join B h).toFramedLink.image = A.toFramedLink.image ∪ B.toFramedLink.image :=
  (congrArg (Bundle.TotalSpace.proj '' ·) (((finSumFinEquiv.surjective.iUnion_comp _).symm.trans
    (iUnion_congr fun i => congrArg range (band_join h i))).trans iUnion_sum)).trans
      (image_union _ _ _)

/-- The points of a framed link in space read as one in a manifold are those of the link. -/
theorem image_toFramedLink (F : SpatialFramedLink) : F.toFramedLink.image = F.image :=
  image_iUnion.trans (iUnion_congr fun _ => (range_comp _ _).symm)

/-- Loops whose images are disjoint from a link are apart from it. -/
theorem isApart_of_disjoint {F K : SpatialFramedLink}
    (h : Disjoint K.toFramedLink.image F.toFramedLink.image) : K.IsApart F := fun i j s t e =>
  disjoint_left.1 h (K.toFramedLink.proj_band_mem_image i s)
    (show K.curve i s ∈ F.toFramedLink.image from e ▸ F.toFramedLink.proj_band_mem_image j t)

end HandleCalculus

end
