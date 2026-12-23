import Canon.Other.Proofs.Lemmas.Manifold.TangentMapCongr
import Canon.Other.Proofs.Lemmas.Skein.FramedLinkSupport
import Canon.Other.Proofs.Lemmas.Skein.LinkComponents
import Canon.Other.Proofs.Lemmas.TQFT.LinkedBordism.Equivalence

/-!
# Diffeomorphisms carrying framed points

A diffeomorphism of linked bordisms that carries the framed points of the first link onto those of
the second is an equivalence. The framed points of a composite and of a disjoint union are those
of the two links pushed into it.
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology

namespace Canon

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {A : Type*} [TopologicalSpace A] [ChartedSpace H A]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {B : Type*} [TopologicalSpace B] [ChartedSpace H' B]

/-- Maps that agree near the base points of a set of tangent vectors carry it to one set. -/
theorem image_tangentMap_congr {f g : A → B} {V : Set (TangentBundle I A)}
    (h : ∀ v ∈ V, f =ᶠ[𝓝 v.proj] g) : tangentMap I J f '' V = tangentMap I J g '' V :=
  image_congr fun v hv => tangentMap_eq_of_eventuallyEq (h v hv)

variable {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E''] {H'' : Type*}
  [TopologicalSpace H''] {K : ModelWithCorners ℝ E'' H''} {C : Type*} [TopologicalSpace C]
  [ChartedSpace H'' C]

/-- Tangent vectors pushed by one map and then by another are pushed by the composite, where both
are differentiable. -/
theorem image_image_tangentMap {f : A → B} {g : B → C} {V : Set (TangentBundle I A)}
    (hf : ∀ v ∈ V, MDifferentiableAt I J f v.proj)
    (hg : ∀ v ∈ V, MDifferentiableAt J K g (f v.proj)) :
    tangentMap J K g '' (tangentMap I J f '' V) = tangentMap I K (g ∘ f) '' V := by
  rw [image_image]
  exact image_congr fun v hv => (tangentMap_comp_at v (hg v hv) (hf v hv)).symm

/-- The framed points of a link pushed forward are the images of its framed points. -/
theorem FramedLink.support_mapAt [IsManifold I ∞ A] [IsManifold J ∞ B] (L : FramedLink I A)
    {f : A → B} (hinj : Injective f)
    (hf : ∀ i t, IsLocalDiffeomorphAt I J ∞ f (L.band i t).proj) :
    (L.mapAt hinj hf).support = tangentMap I J f '' L.support := by
  rw [FramedLink.support, FramedLink.support, image_iUnion]
  exact iUnion_congr fun i => range_comp (tangentMap I J f) (L.band i)

end

namespace LinkedBordism

variable {S T U S' T' : ExtendedSurface}

/-- A framed point of the link of a linked bordism lies over an interior point. -/
theorem isInteriorPoint_of_mem_support (M : LinkedBordism S T)
    {v : TangentBundle (collarModel 2) M.bordism.carrier} (hv : v ∈ M.link.support) :
    (collarModel 2).IsInteriorPoint v.proj :=
  M.link_subset_interior ⟨v, hv, rfl⟩

/-- A diffeomorphism carrying the framed points of one link onto those of the other is an
equivalence. -/
theorem isEquivalent_of_support_eq {M N : LinkedBordism S T} (hw : M.weight = N.weight)
    (φ : M.bordism.carrier ≃ₘ^∞⟮collarModel 2, collarModel 2⟯ N.bordism.carrier)
    (hφ : IsOrientationPreserving M.bordism.orientation N.bordism.orientation φ)
    (hin : ∀ x, φ ∘ M.bordism.inCollar =ᶠ[𝓝 (x, 0)] N.bordism.inCollar)
    (hout : ∀ y, φ ∘ M.bordism.outCollar =ᶠ[𝓝 (y, 0)] N.bordism.outCollar)
    (h : tangentMap (collarModel 2) (collarModel 2) φ '' M.link.support = N.link.support) :
    M.IsEquivalent N := by
  refine ⟨hw, φ, hφ, hin, hout, FramedLink.isIsotopic_of_support_eq ?_⟩
  exact (M.link.support_mapAt _ _).trans h

/-- At an interior point the first inclusion in a composite is a local diffeomorphism. -/
theorem isLocalDiffeomorphAt_inl {X Y Z : ClosedOrientedManifold 2} (W : Bordism X Y)
    (V : Bordism Y Z) {w : W.carrier} (hw : (collarModel 2).IsInteriorPoint w) :
    IsLocalDiffeomorphAt (collarModel 2) (collarModel 2) ∞ (W.gluing V).inl w :=
  (W.gluing V).isLocalDiffeomorphAt_inl (notMem_zeroSections W hw).2

/-- At an interior point the second inclusion in a composite is a local diffeomorphism. -/
theorem isLocalDiffeomorphAt_inr {X Y Z : ClosedOrientedManifold 2} (W : Bordism X Y)
    (V : Bordism Y Z) {w : V.carrier} (hw : (collarModel 2).IsInteriorPoint w) :
    IsLocalDiffeomorphAt (collarModel 2) (collarModel 2) ∞ (W.gluing V).inr w :=
  (W.gluing V).isLocalDiffeomorphAt_inr (notMem_zeroSections V hw).1

/-- The framed points of a composite. -/
theorem support_comp (M : LinkedBordism S T) (N : LinkedBordism T U) :
    (M.comp N).link.support =
      tangentMap (collarModel 2) (collarModel 2)
          ((M.bordism.gluing N.bordism).inl : M.bordism.carrier → (M.comp N).bordism.carrier) ''
          M.link.support ∪
        tangentMap (collarModel 2) (collarModel 2)
          ((M.bordism.gluing N.bordism).inr : N.bordism.carrier → (M.comp N).bordism.carrier) ''
          N.link.support := by
  refine (FramedLink.support_union (M.linkLeft N) (M.linkRight N)
    (M.disjoint_linkLeft_linkRight N)).trans ?_
  exact congrArg₂ _
    (M.link.support_mapAt (M.bordism.gluing N.bordism).inl_injective fun i t =>
      isLocalDiffeomorphAt_inl _ _ (M.isInteriorPoint_band i t))
    (N.link.support_mapAt (M.bordism.gluing N.bordism).inr_injective fun i t =>
      isLocalDiffeomorphAt_inr _ _ (N.isInteriorPoint_band i t))

/-- The framed points of a disjoint union. -/
theorem support_sum (M : LinkedBordism S T) (N : LinkedBordism S' T') :
    (M.sum N).link.support =
      tangentMap (collarModel 2) (collarModel 2)
          (Sum.inl : M.bordism.carrier → (M.sum N).bordism.carrier) '' M.link.support ∪
        tangentMap (collarModel 2) (collarModel 2)
          (Sum.inr : N.bordism.carrier → (M.sum N).bordism.carrier) '' N.link.support := by
  refine Eq.trans (b := (M.mapLink (W := M.bordism.sum N.bordism) Sum.inl_injective fun _ _ =>
        isLocalDiffeomorph_inl (M' := N.bordism.carrier) _).support ∪
      (N.mapLink (W := M.bordism.sum N.bordism) Sum.inr_injective fun _ _ =>
        isLocalDiffeomorph_inr (M' := M.bordism.carrier) _).support) ?_ ?_
  · exact FramedLink.support_union _ _ (disjoint_left.2 fun x hx hx' => by
      obtain ⟨a, -, rfl⟩ := M.image_mapLink_subset _ _ hx
      obtain ⟨b, -, hb⟩ := N.image_mapLink_subset _ _ hx'
      exact Sum.inr_ne_inl hb)
  exact (congrArg₂ _ (M.link.support_mapAt Sum.inl_injective fun _ _ =>
        isLocalDiffeomorph_inl (M' := N.bordism.carrier) _)
      (N.link.support_mapAt Sum.inr_injective fun _ _ =>
        isLocalDiffeomorph_inr (M' := M.bordism.carrier) _))

/-- A cylinder has no framed points. -/
theorem support_cylinder (φ : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ T.surface.carrier)
    (hφ : IsOrientationPreserving S.surface.orientation T.surface.orientation φ) :
    (cylinder φ hφ).link.support = ∅ :=
  iUnion_eq_empty.2 fun i => i.elim0

/-- The framed points of a composite, pushed out by a map differentiable in the interior. -/
theorem image_support_comp (M : LinkedBordism S T) (N : LinkedBordism T U) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
    {J : ModelWithCorners ℝ E H} {C : Type*} [TopologicalSpace C] [ChartedSpace H C]
    {g : (M.comp N).bordism.carrier → C}
    (hg : ∀ x, (collarModel 2).IsInteriorPoint x → MDifferentiableAt (collarModel 2) J g x) :
    tangentMap (collarModel 2) J g '' (M.comp N).link.support =
      tangentMap (collarModel 2) J (g ∘ (M.bordism.gluing N.bordism).inl) '' M.link.support ∪
        tangentMap (collarModel 2) J (g ∘ (M.bordism.gluing N.bordism).inr) ''
          N.link.support := by
  rw [support_comp]
  refine (image_union _ _ _).trans ?_
  congr 1
  · refine image_image_tangentMap (fun v hv => ?_) fun v hv => hg _ ?_
    · exact (isLocalDiffeomorphAt_inl _ _ (M.isInteriorPoint_of_mem_support hv)).mdifferentiableAt
        (by simp)
    · exact ((isLocalDiffeomorphAt_inl _ _ (M.isInteriorPoint_of_mem_support hv)
        ).isInteriorPoint_iff (by simp)).1 (M.isInteriorPoint_of_mem_support hv)
  · refine image_image_tangentMap (fun v hv => ?_) fun v hv => hg _ ?_
    · exact (isLocalDiffeomorphAt_inr _ _ (N.isInteriorPoint_of_mem_support hv)).mdifferentiableAt
        (by simp)
    · exact ((isLocalDiffeomorphAt_inr _ _ (N.isInteriorPoint_of_mem_support hv)
        ).isInteriorPoint_iff (by simp)).1 (N.isInteriorPoint_of_mem_support hv)

/-- The framed points of a disjoint union, pushed out by a map differentiable in the interior. -/
theorem image_support_sum (M : LinkedBordism S T) (N : LinkedBordism S' T') {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
    {J : ModelWithCorners ℝ E H} {C : Type*} [TopologicalSpace C] [ChartedSpace H C]
    {g : (M.sum N).bordism.carrier → C}
    (hg : ∀ x, (collarModel 2).IsInteriorPoint x → MDifferentiableAt (collarModel 2) J g x) :
    tangentMap (collarModel 2) J g '' (M.sum N).link.support =
      tangentMap (collarModel 2) J
          (g ∘ (Sum.inl : M.bordism.carrier → (M.sum N).bordism.carrier)) '' M.link.support ∪
        tangentMap (collarModel 2) J
          (g ∘ (Sum.inr : N.bordism.carrier → (M.sum N).bordism.carrier)) '' N.link.support := by
  rw [support_sum]
  refine (image_union _ _ _).trans ?_
  congr 1
  · refine image_image_tangentMap
      (fun v _ => (isLocalDiffeomorph_inl (n := ∞)).mdifferentiable (by simp) _)
      fun v hv => hg _ ?_
    exact ((isLocalDiffeomorph_inl (n := ∞) v.proj).isInteriorPoint_iff (by simp)).1
      (M.isInteriorPoint_of_mem_support hv)
  · refine image_image_tangentMap
      (fun v _ => (isLocalDiffeomorph_inr (n := ∞)).mdifferentiable (by simp) _)
      fun v hv => hg _ ?_
    exact ((isLocalDiffeomorph_inr (n := ∞) v.proj).isInteriorPoint_iff (by simp)).1
      (N.isInteriorPoint_of_mem_support hv)

end LinkedBordism

end Canon

end
