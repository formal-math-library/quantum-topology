import Canon.Other.Proofs.Lemmas.Skein.FramedLinkMapAt
import Canon.Other.Proofs.TQFT.Weighted.WeightedBordism

/-!
# Weighted bordisms containing framed links

The morphisms of the bordism category of the Kauffman bracket topological field theories: weighted
bordisms of surfaces with a framed link in the interior. They glue and form disjoint unions, the
link of a composite being the union of the two links.

## Main definitions

* `Canon.LinkedBordism S T`, with `comp`, `sum`, `cylinder`, `reverse` and the relation
  `IsEquivalent`.
-/

noncomputable section

open Set
open scoped Manifold ContDiff Topology

namespace Canon

/-- A weighted bordism with a framed link in its interior.

-/
structure LinkedBordism (S T : ExtendedSurface) extends WeightedBordism S T where
  /-- The framed link. -/
  link : FramedLink (collarModel 2) bordism.carrier
  link_subset_interior : link.image ⊆ (collarModel 2).interior bordism.carrier

namespace LinkedBordism

variable {S T U S' T' : ExtendedSurface}

/-- A point of the interior of a bordism is not on the zero section of either collar. -/
theorem notMem_zeroSections {X Y : ClosedOrientedManifold 2} (W : Bordism X Y) {w : W.carrier}
    (hw : w ∈ (collarModel 2).interior W.carrier) :
    (w ∉ range fun x => W.inCollar (x, 0)) ∧ w ∉ range fun y => W.outCollar (y, 0) := by
  have hb : w ∉ (collarModel 2).boundary W.carrier := by
    rw [← ModelWithCorners.compl_interior]
    exact fun h => h hw
  rw [W.boundary_eq] at hb
  exact ⟨fun ⟨x, hx⟩ => hb (Or.inl ⟨(x, 0), rfl, hx⟩),
    fun ⟨y, hy⟩ => hb (Or.inr ⟨(y, 0), rfl, hy⟩)⟩

/-- A framed link whose framed points lie over interior points lies in the interior. -/
theorem image_subset_interior {M : WeightedBordism S T}
    {L : FramedLink (collarModel 2) M.bordism.carrier}
    (hL : ∀ i t, (L.band i t).proj ∈ (collarModel 2).interior M.bordism.carrier) :
    L.image ⊆ (collarModel 2).interior M.bordism.carrier := by
  rintro _ ⟨v, hv, rfl⟩
  obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hv
  exact hL i t

/-- The link carried to another bordism by an injective map that is a local diffeomorphism at the
interior points. -/
def mapLink (M : LinkedBordism S T) {X Y : ClosedOrientedManifold 2} {W : Bordism X Y}
    {f : M.bordism.carrier → W.carrier} (hinj : Function.Injective f)
    (hf : ∀ w ∈ (collarModel 2).interior M.bordism.carrier,
      IsLocalDiffeomorphAt (collarModel 2) (collarModel 2) ∞ f w) :
    FramedLink (collarModel 2) W.carrier :=
  M.link.mapAt hinj fun i t => hf _ (M.link_subset_interior (M.link.proj_band_mem_image i t))

/-- The points of a carried link are images of points of the link. -/
theorem image_mapLink_subset (M : LinkedBordism S T) {X Y : ClosedOrientedManifold 2}
    {W : Bordism X Y}
    {f : M.bordism.carrier → W.carrier} (hinj : Function.Injective f)
    (hf : ∀ w ∈ (collarModel 2).interior M.bordism.carrier,
      IsLocalDiffeomorphAt (collarModel 2) (collarModel 2) ∞ f w) :
    (M.mapLink hinj hf).image ⊆ f '' M.link.image :=
  (FramedLink.image_mapAt _ _ _).subset

/-- A carried link lies in the interior. -/
theorem mapLink_subset_interior (M : LinkedBordism S T) {X Y : ClosedOrientedManifold 2}
    {W : Bordism X Y} {f : M.bordism.carrier → W.carrier} (hinj : Function.Injective f)
    (hf : ∀ w ∈ (collarModel 2).interior M.bordism.carrier,
      IsLocalDiffeomorphAt (collarModel 2) (collarModel 2) ∞ f w) :
    (M.mapLink hinj hf).image ⊆ (collarModel 2).interior W.carrier := by
  intro x hx
  obtain ⟨w, hw, rfl⟩ := M.image_mapLink_subset hinj hf hx
  exact ((hf w (M.link_subset_interior hw)).isInteriorPoint_iff (by simp)).1
    (M.link_subset_interior hw)

/-- The first link seen in the composite. -/
def linkLeft (M : LinkedBordism S T) (N : LinkedBordism T U) :
    FramedLink (collarModel 2) (M.bordism.comp N.bordism).carrier :=
  M.mapLink (W := M.bordism.comp N.bordism) (M.bordism.gluing N.bordism).inl_injective
    fun _ hw => (M.bordism.gluing N.bordism).isLocalDiffeomorphAt_inl
      (notMem_zeroSections M.bordism hw).2

/-- The second link seen in the composite. -/
def linkRight (M : LinkedBordism S T) (N : LinkedBordism T U) :
    FramedLink (collarModel 2) (M.bordism.comp N.bordism).carrier :=
  N.mapLink (W := M.bordism.comp N.bordism) (M.bordism.gluing N.bordism).inr_injective
    fun _ hw => (M.bordism.gluing N.bordism).isLocalDiffeomorphAt_inr
      (notMem_zeroSections N.bordism hw).1

/-- The two links in a composite are disjoint. -/
theorem disjoint_linkLeft_linkRight (M : LinkedBordism S T) (N : LinkedBordism T U) :
    Disjoint (M.linkLeft N).image (M.linkRight N).image := by
  refine disjoint_left.2 fun x hx hx' => ?_
  obtain ⟨a, ha, rfl⟩ := M.image_mapLink_subset _ _ hx
  obtain ⟨b, -, hb⟩ := N.image_mapLink_subset _ _ hx'
  exact (M.bordism.gluing N.bordism).inl_ne_inr
    (notMem_zeroSections M.bordism (M.link_subset_interior ha)).2 hb.symm

/-- The composite: the weighted composite containing both links.

-/
def comp (M : LinkedBordism S T) (N : LinkedBordism T U) : LinkedBordism S U where
  toWeightedBordism := M.toWeightedBordism.comp N.toWeightedBordism
  link := (M.linkLeft N).union (M.linkRight N) (M.disjoint_linkLeft_linkRight N)
  link_subset_interior := (FramedLink.image_union _ _ _).le.trans
    (union_subset (M.mapLink_subset_interior _ _) (N.mapLink_subset_interior _ _))

/-- The disjoint union: the weighted disjoint union containing both links.
-/
def sum (M : LinkedBordism S T) (N : LinkedBordism S' T') :
    LinkedBordism (S.disjointUnion S') (T.disjointUnion T') where
  toWeightedBordism := M.toWeightedBordism.sum N.toWeightedBordism
  link :=
    (M.mapLink (W := M.bordism.sum N.bordism) Sum.inl_injective fun _ _ =>
        isLocalDiffeomorph_inl (M' := N.bordism.carrier) _).union
      (N.mapLink (W := M.bordism.sum N.bordism) Sum.inr_injective fun _ _ =>
        isLocalDiffeomorph_inr (M' := M.bordism.carrier) _)
      (disjoint_left.2 fun x hx hx' => by
        obtain ⟨a, -, rfl⟩ := M.image_mapLink_subset _ _ hx
        obtain ⟨b, -, hb⟩ := N.image_mapLink_subset _ _ hx'
        exact Sum.inr_ne_inl hb)
  link_subset_interior := (FramedLink.image_union _ _ _).le.trans
    (union_subset (M.mapLink_subset_interior _ _) (N.mapLink_subset_interior _ _))

/-- The weighted bordism `M` with the framed link `L` put into it: the constructor of
`LinkedBordism`, with the condition of interiority given on the framed points. -/
def _root_.Canon.WeightedBordism.withLink (M : WeightedBordism S T)
    (L : FramedLink (collarModel 2) M.bordism.carrier)
    (hL : ∀ i t, (L.band i t).proj ∈ (collarModel 2).interior M.bordism.carrier) :
    LinkedBordism S T where
  toWeightedBordism := M
  link := L
  link_subset_interior := image_subset_interior hL

/-- The cylinder of a diffeomorphism, of weight zero and with the empty link.

-/
def cylinder (φ : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ T.surface.carrier)
    (hφ : IsOrientationPreserving S.surface.orientation T.surface.orientation φ) :
    LinkedBordism S T where
  toWeightedBordism := WeightedBordism.cylinder φ hφ
  link := FramedLink.emptyLink _ _
  link_subset_interior := by simp [FramedLink.image, FramedLink.support, FramedLink.emptyLink]

/-- The reversed bordism containing the same link, `-M` for `M`.
-/
def reverse (M : LinkedBordism S T) : LinkedBordism T S where
  toWeightedBordism := M.toWeightedBordism.reverse
  link := M.link
  link_subset_interior := M.link_subset_interior

/-- Two linked bordisms are equivalent when their weights agree and an orientation-preserving
diffeomorphism of the bordisms, which agrees with both pairs of collars near the boundary, carries
the link of the first to a link isotopic to that of the second.

-/
def IsEquivalent (M N : LinkedBordism S T) : Prop :=
  M.weight = N.weight ∧
    ∃ φ : M.bordism.carrier ≃ₘ^∞⟮collarModel 2, collarModel 2⟯ N.bordism.carrier,
      IsOrientationPreserving M.bordism.orientation N.bordism.orientation φ ∧
      (∀ x, φ ∘ M.bordism.inCollar =ᶠ[𝓝 (x, 0)] N.bordism.inCollar) ∧
      (∀ y, φ ∘ M.bordism.outCollar =ᶠ[𝓝 (y, 0)] N.bordism.outCollar) ∧
      (M.link.mapAt φ.injective fun _ _ => φ.isLocalDiffeomorph _).IsIsotopic N.link

theorem IsEquivalent.weight_eq {M N : LinkedBordism S T} (h : M.IsEquivalent N) :
    M.weight = N.weight :=
  h.1

end LinkedBordism

end Canon

end
