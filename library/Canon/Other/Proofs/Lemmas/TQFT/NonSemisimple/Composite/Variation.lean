import Canon.Other.Proofs.Lemmas.Skein.GFiniteness.SpanningBranches
import Canon.Other.Proofs.Lemmas.Skein.RibbonModule.PicturePushed
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Composite.Assoc
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Composite.GluedDiffeomorphism
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.GluingClass

/-!
# Variations of decorated cobordisms in a set

A decorated cobordism is a variation of another in a set when a diffeomorphism that keeps the
collars and the weight takes its graph and class to those of the other outside the set. Glued
along their collars, variations of two halves are a variation of the glued cobordism.

## Main definitions

* `Canon.DecoratedCobordism.IsVariation`

## Main results

* `Canon.DecoratedCobordism.IsVariation.refl`
* `Canon.DecoratedCobordism.IsVariation.exists_glued`
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon.DecoratedCobordism

open Skein (RibbonPicture)

variable {r : ℕ} [r.AtLeastTwo] {S T U : DecoratedSurface r}

/-- `ψ` identifies `M'` with `M` changed inside `K` only: orientation, weight and collars are kept,
the graphs have one picture outside `K` and the classes restrict to one class of the complement
of the graph and of `K` relative to the base points. -/
structure IsVariation (M M' : DecoratedCobordism S T)
    (ψ : M'.Carrier ≃ₘ^∞⟮collarModel 2, collarModel 2⟯ M.Carrier) (K : Set M.Carrier) : Prop where
  isOrientationPreserving :
    IsOrientationPreserving M'.bordism.orientation M.bordism.orientation ψ
  weight : M'.weight = M.weight
  inCollar : ∀ p, ψ (M'.bordism.inCollar p) = M.bordism.inCollar p
  outCollar : ∀ p, ψ (M'.bordism.outCollar p) = M.bordism.outCollar p
  picture : ((RibbonPicture.ofGraph M'.graph).map ψ : RibbonPicture _ _ (collarModel 2) M.Carrier
      ).restrict Kᶜ = (RibbonPicture.ofGraph M.graph).restrict Kᶜ
  exists_class : ∃ (f : C(↥(M.graph.image ∪ K)ᶜ, M'.Complement))
      (hf : MapsTo f (Subtype.val ⁻¹' M.basePoints) (Subtype.val ⁻¹' M'.basePoints))
      (j : C(↥(M.graph.image ∪ K)ᶜ, M.Complement))
      (hj : MapsTo j (Subtype.val ⁻¹' M.basePoints) (Subtype.val ⁻¹' M.basePoints)),
    (∀ p, ψ (f p).1 = p.1) ∧ (∀ p, (j p : M.Carrier) = p) ∧
      RelativeCohomologyOne.map f hf M'.omega = RelativeCohomologyOne.map j hj M.omega

/-- Graphs with one picture outside a set cover the same points there. -/
lemma mem_image_iff_of_picture {M M' : DecoratedCobordism S T}
    {ψ : M'.Carrier ≃ₘ^∞⟮collarModel 2, collarModel 2⟯ M.Carrier} {K : Set M.Carrier}
    (h : ((RibbonPicture.ofGraph M'.graph).map ψ : RibbonPicture _ _ (collarModel 2) M.Carrier
      ).restrict Kᶜ = (RibbonPicture.ofGraph M.graph).restrict Kᶜ) {p : M'.Carrier}
    (hp : ψ p ∉ K) : ψ p ∈ M.graph.image ↔ p ∈ M'.graph.image := by
  have key : ∀ {P Q : RibbonPicture (UnrolledWeightModule r)
      (CouponColour (UnrolledWeightModule r)) (collarModel 2) M.Carrier},
      P.restrict Kᶜ = Q.restrict Kᶜ → ψ p ∈ P.points → ψ p ∈ Q.points := by
    rintro P Q hPQ (⟨d, hd, hdp⟩ | hc)
    · exact Or.inl ⟨d, ((congrArg RibbonPicture.ribbons hPQ).subset
        ⟨hd, (show d.framed.proj = ψ p from hdp).symm ▸ hp⟩).1, hdp⟩
    · obtain ⟨c, hc, q, hq⟩ := mem_iUnion₂.1 hc
      exact Or.inr (mem_iUnion₂.2 ⟨c, ((congrArg RibbonPicture.coupons hPQ).subset
        ⟨hc, q, hq.symm ▸ hp⟩).1, q, hq⟩)
  have hpts : ψ p ∈ (((RibbonPicture.ofGraph M'.graph).map ψ :
      RibbonPicture _ _ (collarModel 2) M.Carrier)).points ↔ p ∈ M'.graph.image := by
    rw [RibbonPicture.points_map, RibbonPicture.points_ofGraph]
    exact ψ.injective.mem_set_image
  rw [← hpts, ← RibbonPicture.points_ofGraph]
  exact ⟨key h.symm, key h⟩

namespace IsVariation

variable {M M' : DecoratedCobordism S T}
  {ψ : M'.Carrier ≃ₘ^∞⟮collarModel 2, collarModel 2⟯ M.Carrier} {K : Set M.Carrier}

/-- A cobordism is a variation of itself in any set. -/
theorem refl (M : DecoratedCobordism S T) (K : Set M.Carrier) :
    IsVariation M M (Diffeomorph.refl _ _ _) K where
  isOrientationPreserving := isOrientationPreserving_id _
  weight := rfl
  inCollar _ := rfl
  outCollar _ := rfl
  picture := by
    congr 1
    simp [RibbonPicture.map, RibbonPicture.ribbons, RibbonPicture.coupons, tangentMap_id]
  exists_class :=
    let j : C(↥(M.graph.image ∪ K)ᶜ, M.Complement) :=
      ⟨fun p ↦ ⟨p.1, fun h ↦ p.2 (Or.inl h)⟩, continuous_subtype_val.subtype_mk _⟩
    ⟨j, fun _ h ↦ h, j, fun _ h ↦ h, fun _ ↦ rfl, fun _ ↦ rfl, rfl⟩

variable (h : IsVariation M M' ψ K)
include h

lemma inFace (x : S.surface.carrier) : ψ (M'.bordism.inFace x) = M.bordism.inFace x :=
  h.inCollar (x, 0)

lemma outFace (y : T.surface.carrier) : ψ (M'.bordism.outFace y) = M.bordism.outFace y :=
  h.outCollar (y, 0)

/-- Outside the set the two graphs cover the same points. -/
lemma apply_mem_image_iff {p : M'.Carrier} (hp : ψ p ∉ K) :
    ψ p ∈ M.graph.image ↔ p ∈ M'.graph.image :=
  mem_image_iff_of_picture h.picture hp

end IsVariation

namespace IsVariation

variable {M₁ M₁' : DecoratedCobordism S T} {M₂ M₂' : DecoratedCobordism T U}
  {ψ₁ : M₁'.Carrier ≃ₘ^∞⟮collarModel 2, collarModel 2⟯ M₁.Carrier}
  {ψ₂ : M₂'.Carrier ≃ₘ^∞⟮collarModel 2, collarModel 2⟯ M₂.Carrier}
  {K₁ : Set M₁.Carrier} {K₂ : Set M₂.Carrier} {C C' : DecoratedCobordism S U}
  {φ : (M₁.bordism.comp M₂.bordism).carrier ≃ₘ^∞⟮collarModel 2, collarModel 2⟯ C.Carrier}
  {φ' : (M₁'.bordism.comp M₂'.bordism).carrier ≃ₘ^∞⟮collarModel 2, collarModel 2⟯ C'.Carrier}

/-- The halves of a collar gluing are seamed along the collars. -/
private lemma isSeamed (hg : IsCollarGluing M₁ M₂ C φ) :
    IsSeamed M₁ M₂ C (φ ∘ (M₁.bordism.gluing M₂.bordism).inl)
      (φ ∘ (M₁.bordism.gluing M₂.bordism).inr) M₁.bordism.outCollar M₂.bordism.inCollar
      (φ ∘ (M₁.bordism.gluing M₂.bordism).seam) 1 where
  contMDiff₁ := IsCollarGluing.contMDiff_left φ
  contMDiff₂ := IsCollarGluing.contMDiff_right φ
  injective₁ := φ.injective.comp (M₁.bordism.gluing M₂.bordism).inl_injective
  injective₂ := φ.injective.comp (M₁.bordism.gluing M₂.bordism).inr_injective
  preserves₁ := hg.isOrientationPreserving_left
  preserves₂ := hg.isOrientationPreserving_right
  union := IsCollarGluing.range_union φ
  inter := IsCollarGluing.range_inter φ
  face y := congrArg φ ((M₁.bordism.gluing M₂.bordism).inl_collar_zero y)
  collar₁ _ := rfl
  collar₂ _ := rfl
  pos := one_pos
  isLocalDiffeomorphAt q _ :=
    ((M₁.bordism.gluing M₂.bordism).isLocalDiffeomorph_seam q).comp (K := collarModel 2)
      (P := C.Carrier) (φ.isLocalDiffeomorph _)
  rel q _ := ⟨congrArg φ ((M₁.bordism.gluing M₂.bordism).inl_collar₁ q.1 q.2),
    congrArg φ ((M₁.bordism.gluing M₂.bordism).inr_collar₂ q.1 q.2)⟩

/-- The picture of a collar gluing is made of those of the halves. -/
lemma _root_.Canon.DecoratedCobordism.IsCollarGluing.ofGraph_eq
    (hg : IsCollarGluing M₁ M₂ C φ) :
    RibbonPicture.ofGraph C.graph =
      ((RibbonPicture.ofGraph M₁.graph).map (φ ∘ (M₁.bordism.gluing M₂.bordism).inl)).union
        ((RibbonPicture.ofGraph M₂.graph).map (φ ∘ (M₁.bordism.gluing M₂.bordism).inr)) :=
  EmbeddedRibbonGraph.ofGraph_eq_union_map hg.strands hg.coupons

/-- A variation of a half pushed into the glued cobordism, outside a set that pulls back to the
set of variation. -/
private lemma restrict_pushed {A A' : DecoratedCobordism S T}
    {α : A'.Carrier ≃ₘ^∞⟮collarModel 2, collarModel 2⟯ A.Carrier} {L : Set A.Carrier}
    (h : IsVariation A A' α L) {Z : Type} [TopologicalSpace Z]
    [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin 2)) (EuclideanHalfSpace 1)) Z]
    {k : A.Carrier → Z} (hk : MDifferentiable (collarModel 2) (collarModel 2) k) {V : Set Z}
    (hV : k ⁻¹' V = Lᶜ) :
    ((RibbonPicture.ofGraph A'.graph).map (k ∘ α) :
        RibbonPicture _ _ (collarModel 2) Z).restrict V =
      ((RibbonPicture.ofGraph A.graph).map k).restrict V := by
  rw [← RibbonPicture.map_map _ (α.mdifferentiable (by simp)) hk,
    RibbonPicture.restrict_map k, RibbonPicture.restrict_map k, hV, h.picture]

variable (h₁ : IsVariation M₁ M₁' ψ₁ K₁) (h₂ : IsVariation M₂ M₂' ψ₂ K₂)
include h₁ h₂

/-- Collar gluings of variations of two halves, in closed sets off the seam, are variations in
the union of the two sets, by a diffeomorphism that is the given one on each half. -/
theorem exists_glued (hg : IsCollarGluing M₁ M₂ C φ) (hg' : IsCollarGluing M₁' M₂' C' φ')
    (hK₁ : IsClosed K₁) (hK₂ : IsClosed K₂) (hout : ∀ y, M₁.bordism.outFace y ∉ K₁)
    (hin : ∀ y, M₂.bordism.inFace y ∉ K₂) :
    ∃ Ψ : C'.Carrier ≃ₘ^∞⟮collarModel 2, collarModel 2⟯ C.Carrier,
      IsVariation C C' Ψ ((φ ∘ (M₁.bordism.gluing M₂.bordism).inl) '' K₁ ∪
        (φ ∘ (M₁.bordism.gluing M₂.bordism).inr) '' K₂) ∧
      (∀ p, Ψ ((φ' ∘ (M₁'.bordism.gluing M₂'.bordism).inl) p) =
        (φ ∘ (M₁.bordism.gluing M₂.bordism).inl) (ψ₁ p)) ∧
      ∀ q, Ψ ((φ' ∘ (M₁'.bordism.gluing M₂'.bordism).inr) q) =
        (φ ∘ (M₁.bordism.gluing M₂.bordism).inr) (ψ₂ q) := by
  set j₁ := φ ∘ (M₁.bordism.gluing M₂.bordism).inl
  set j₂ := φ ∘ (M₁.bordism.gluing M₂.bordism).inr
  set j₁' := φ' ∘ (M₁'.bordism.gluing M₂'.bordism).inl
  set j₂' := φ' ∘ (M₁'.bordism.gluing M₂'.bordism).inr
  have hs : IsSeamed M₁ M₂ C j₁ j₂ _ _ _ _ := isSeamed hg
  have hs' : IsSeamed M₁' M₂' C' j₁' j₂' _ _ _ _ := isSeamed hg'
  obtain ⟨Ψ, hΨo, hΨ₁, hΨ₂⟩ := hs'.exists_glued_diffeomorph hs h₁.isOrientationPreserving
    h₂.isOrientationPreserving one_pos (fun q _ ↦ h₁.outCollar q) fun q _ ↦ h₂.inCollar q
  refine ⟨Ψ, ?_, hΨ₁, hΨ₂⟩
  set J := j₁ '' K₁ ∪ j₂ '' K₂
  have hseam : ∀ {p q}, j₁ p = j₂ q →
      ∃ y, p = M₁.bordism.outFace y ∧ q = M₂.bordism.inFace y := fun {_ _} e ↦
    eq_faces_of_eq hs.injective₁ hs.injective₂ hs.inter hs.face e
  have hJ₁ : ∀ p, j₁ p ∈ J ↔ p ∈ K₁ := fun p ↦ ⟨by
    rintro (⟨p', hp', e⟩ | ⟨q, hq, e⟩)
    · exact hs.injective₁ e ▸ hp'
    · obtain ⟨y, -, rfl⟩ := hseam e.symm
      exact (hin y hq).elim, fun hp ↦ Or.inl ⟨p, hp, rfl⟩⟩
  have hJ₂ : ∀ q, j₂ q ∈ J ↔ q ∈ K₂ := fun q ↦ ⟨by
    rintro (⟨p, hp, e⟩ | ⟨q', hq', e⟩)
    · obtain ⟨y, rfl, -⟩ := hseam e
      exact (hout y hp).elim
    · exact hs.injective₂ e ▸ hq', fun hq ↦ Or.inr ⟨q, hq, rfl⟩⟩
  have hiC : ∀ p, Ψ (C'.bordism.inCollar p) = C.bordism.inCollar p := fun p ↦ by
    rw [hg'.inCollar, hg.inCollar]
    exact (hΨ₁ _).trans (congrArg j₁ (h₁.inCollar p))
  have hoC : ∀ p, Ψ (C'.bordism.outCollar p) = C.bordism.outCollar p := fun p ↦ by
    rw [hg'.outCollar, hg.outCollar]
    exact (hΨ₂ _).trans (congrArg j₂ (h₂.outCollar p))
  refine ⟨hΨo, ?_, hiC, hoC, ?_, ?_⟩
  · rw [hg'.weight, hg.weight, h₁.weight, h₂.weight,
      Bordism.pushLagrangian_eq_of_homeomorph ψ₁.toHomeomorph h₁.inFace h₁.outFace S.lagrangian,
      Bordism.pullLagrangian_eq_of_homeomorph ψ₂.toHomeomorph h₂.inFace h₂.outFace U.lagrangian]
  · rw [hg'.ofGraph_eq, hg.ofGraph_eq, RibbonPicture.map_union, RibbonPicture.restrict_union,
      RibbonPicture.restrict_union,
      RibbonPicture.map_map _ (hs'.contMDiff₁.mdifferentiable (by simp))
        (Ψ.mdifferentiable (by simp)),
      RibbonPicture.map_map _ (hs'.contMDiff₂.mdifferentiable (by simp))
        (Ψ.mdifferentiable (by simp)),
      show Ψ ∘ j₁' = j₁ ∘ ψ₁ from funext hΨ₁, show Ψ ∘ j₂' = j₂ ∘ ψ₂ from funext hΨ₂]
    exact congrArg₂ RibbonPicture.union
      (restrict_pushed h₁ (hs.contMDiff₁.mdifferentiable (by simp))
        (Set.ext fun p ↦ not_congr (hJ₁ p)))
      (restrict_pushed h₂ (hs.contMDiff₂.mdifferentiable (by simp))
        (Set.ext fun q ↦ not_congr (hJ₂ q)))
  obtain ⟨c, ⟨g₁, hg₁, hg₁j, hc₁⟩, ⟨g₂, hg₂, hg₂j, hc₂⟩, hcω⟩ := hg.exists_class
  obtain ⟨c', ⟨g₁', hg₁', hg₁j', hc₁'⟩, ⟨g₂', hg₂', hg₂j', hc₂'⟩, hcω'⟩ := hg'.exists_class
  set G := C.graph.image ∪ J
  set G₁ := M₁.graph.image ∪ K₁
  set G₂ := M₂.graph.image ∪ K₂
  obtain ⟨f₁, hf₁, i₁, hi₁, hf₁ψ, hi₁v, hω₁⟩ := h₁.exists_class
  obtain ⟨f₂, hf₂, i₂, hi₂, hf₂ψ, hi₂v, hω₂⟩ := h₂.exists_class
  have hG : G = j₁ '' G₁ ∪ j₂ '' G₂ := by
    simp only [G, G₁, G₂, J, hg.image, image_union]
    exact union_union_union_comm _ _ _ _
  have hG₁ : ∀ p, j₁ p ∈ G ↔ p ∈ G₁ := fun p ↦ by
    refine or_congr ?_ (hJ₁ p)
    rw [hg.image]
    exact apply_left_mem_iff hs.injective₁ hs.injective₂ hs.inter hs.face
  have hG₂ : ∀ q, j₂ q ∈ G ↔ q ∈ G₂ := fun q ↦ by
    refine or_congr ?_ (hJ₂ q)
    rw [hg.image]
    exact apply_right_mem_iff hs.injective₁ hs.injective₂ hs.inter hs.face
  -- outside the sets the glued graphs cover the same points
  have hC' : ∀ w, Ψ w ∉ J → (Ψ w ∈ C.graph.image ↔ w ∈ C'.graph.image) := fun w hw ↦ by
    rcases hs'.union.ge (mem_univ w) with ⟨p, rfl⟩ | ⟨q, rfl⟩
    · rw [hΨ₁] at hw ⊢
      rw [hg.image, hg'.image,
        apply_left_mem_iff hs.injective₁ hs.injective₂ hs.inter hs.face,
        apply_left_mem_iff hs'.injective₁ hs'.injective₂ hs'.inter hs'.face]
      exact h₁.apply_mem_image_iff fun h ↦ hw ((hJ₁ _).2 h)
    · rw [hΨ₂] at hw ⊢
      rw [hg.image, hg'.image,
        apply_right_mem_iff hs.injective₁ hs.injective₂ hs.inter hs.face,
        apply_right_mem_iff hs'.injective₁ hs'.injective₂ hs'.inter hs'.face]
      exact h₂.apply_mem_image_iff fun h ↦ hw ((hJ₂ _).2 h)
  let F : C(↥Gᶜ, C'.Complement) :=
    ⟨fun w ↦ ⟨Ψ.symm w.1, fun h ↦ w.2 (Or.inl (by
      have := (hC' (Ψ.symm w.1) (by rw [Ψ.apply_symm_apply]; exact fun h' ↦ w.2 (Or.inr h'))).2 h
      rwa [Ψ.apply_symm_apply] at this))⟩,
      (Ψ.symm.continuous.comp continuous_subtype_val).subtype_mk _⟩
  let I : C(↥Gᶜ, C.Complement) :=
    ⟨fun w ↦ ⟨w.1, fun h ↦ w.2 (Or.inl h)⟩, continuous_subtype_val.subtype_mk _⟩
  have hFb : MapsTo F (Subtype.val ⁻¹' C.basePoints) (Subtype.val ⁻¹' C'.basePoints) := by
    rintro w (⟨x, hx, e⟩ | ⟨z, hz, e⟩)
    · exact Or.inl ⟨x, hx, Ψ.injective ((hiC (x, 0)).trans
        (e.trans (Ψ.apply_symm_apply w.1).symm))⟩
    · exact Or.inr ⟨z, hz, Ψ.injective ((hoC (z, 0)).trans
        (e.trans (Ψ.apply_symm_apply w.1).symm))⟩
  have hFc : MapsTo F
      (Subtype.val ⁻¹' (C.basePoints ∪ j₁ '' (M₁.bordism.outFace '' range T.basePoint)))
      (Subtype.val ⁻¹' (C'.basePoints ∪ j₁' '' (M₁'.bordism.outFace '' range T.basePoint))) := by
    rintro w (hw | ⟨_, ⟨y, hy, rfl⟩, e⟩)
    · exact Or.inl (hFb hw)
    · refine Or.inr ⟨_, ⟨y, hy, rfl⟩, Ψ.injective ((hΨ₁ _).trans ?_)⟩
      rw [h₁.outFace]
      exact e.trans (Ψ.apply_symm_apply w.1).symm
  have hIc : MapsTo I
      (Subtype.val ⁻¹' (C.basePoints ∪ j₁ '' (M₁.bordism.outFace '' range T.basePoint)))
      (Subtype.val ⁻¹' (C.basePoints ∪ j₁ '' (M₁.bordism.outFace '' range T.basePoint))) :=
    fun _ h ↦ h
  have key : RelativeCohomologyOne.map F hFc c' = RelativeCohomologyOne.map I hIc c := by
    let e₁ : C(↥G₁ᶜ, ↥Gᶜ) := ⟨fun p ↦ ⟨j₁ p.1, fun h ↦ p.2 ((hG₁ _).1 h)⟩,
      (hs.contMDiff₁.continuous.comp continuous_subtype_val).subtype_mk _⟩
    let e₂ : C(↥G₂ᶜ, ↥Gᶜ) := ⟨fun q ↦ ⟨j₂ q.1, fun h ↦ q.2 ((hG₂ _).1 h)⟩,
      (hs.contMDiff₂.continuous.comp continuous_subtype_val).subtype_mk _⟩
    refine eq_of_restrict_halves_off hs.contMDiff₁.continuous hs.injective₁
      hs.contMDiff₂.continuous hs.injective₂ hs.union hs.inter hs.face
      (fun x ↦ (hg.inCollar (x, 0)).symm) (fun z ↦ (hg.outCollar (z, 0)).symm)
      (G := G) (G₁ := G₁) (G₂ := G₂)
      (C.graph.isCompact_image.isClosed.union
        ((hs.contMDiff₁.continuous.isClosedEmbedding hs.injective₁).isClosedMap _ hK₁ |>.union
          ((hs.contMDiff₂.continuous.isClosedEmbedding hs.injective₂).isClosedMap _ hK₂)))
      hG (fun y ↦ (or_iff_left (hout y)).trans (M₁.outFace_mem_image_iff y))
      (fun y ↦ (or_iff_left (hin y)).trans (M₂.inFace_mem_image_iff y))
      _ _ e₁ (fun _ ↦ rfl) ?_ e₂ (fun _ ↦ rfl) ?_ ?_ ?_
    · rintro p (⟨x, hx, e⟩ | ⟨z, hz, e⟩)
      · exact Or.inl (Or.inl ⟨x, hx, (hg.inCollar (x, 0)).trans (congrArg j₁ e)⟩)
      · exact Or.inr ⟨_, ⟨z, hz, e⟩, rfl⟩
    · rintro q (⟨x, hx, e⟩ | ⟨z, hz, e⟩)
      · exact Or.inr ⟨_, ⟨x, hx, rfl⟩, (hs.face x).trans (congrArg j₂ e)⟩
      · exact Or.inl (Or.inr ⟨z, hz, (hg.outCollar (z, 0)).trans (congrArg j₂ e)⟩)
    · have a : F.comp e₁ = g₁'.comp f₁ := ContinuousMap.ext fun p ↦ Subtype.ext <| Ψ.injective <|
        (Ψ.apply_symm_apply _).trans <| by
          rw [ContinuousMap.comp_apply, hg₁j']
          exact (congrArg j₁ (hf₁ψ p)).symm.trans (hΨ₁ (f₁ p).1).symm
      have b : I.comp e₁ = g₁.comp i₁ := ContinuousMap.ext fun p ↦ Subtype.ext <|
        ((hg₁j _).trans (congrArg j₁ (hi₁v p))).symm
      refine (RelativeCohomologyOne.map_map _ _ _ _ _).trans
        (Eq.trans ?_ (RelativeCohomologyOne.map_map _ _ _ _ _).symm)
      simp only [a, b]
      rw [← RelativeCohomologyOne.map_map f₁ hf₁ g₁' hg₁',
        ← RelativeCohomologyOne.map_map i₁ hi₁ g₁ hg₁, hc₁', hc₁]
      exact hω₁
    · have a : F.comp e₂ = g₂'.comp f₂ := ContinuousMap.ext fun q ↦ Subtype.ext <| Ψ.injective <|
        (Ψ.apply_symm_apply _).trans <| by
          rw [ContinuousMap.comp_apply, hg₂j']
          exact (congrArg j₂ (hf₂ψ q)).symm.trans (hΨ₂ (f₂ q).1).symm
      have b : I.comp e₂ = g₂.comp i₂ := ContinuousMap.ext fun q ↦ Subtype.ext <|
        ((hg₂j _).trans (congrArg j₂ (hi₂v q))).symm
      refine (RelativeCohomologyOne.map_map _ _ _ _ _).trans
        (Eq.trans ?_ (RelativeCohomologyOne.map_map _ _ _ _ _).symm)
      simp only [a, b]
      rw [← RelativeCohomologyOne.map_map f₂ hf₂ g₂' hg₂',
        ← RelativeCohomologyOne.map_map i₂ hi₂ g₂ hg₂, hc₂', hc₂]
      exact hω₂
  refine ⟨F, hFb, I, fun _ h ↦ h, fun w ↦ Ψ.apply_symm_apply w.1, fun _ ↦ rfl, ?_⟩
  rw [← hcω', ← hcω]
  refine (RelativeCohomologyOne.map_map _ _ _ _ _).trans
    (Eq.trans ?_ (RelativeCohomologyOne.map_map _ _ _ _ _).symm)
  let hsub : MapsTo (ContinuousMap.id ↥Gᶜ) (Subtype.val ⁻¹' C.basePoints)
      (Subtype.val ⁻¹' (C.basePoints ∪ j₁ '' (M₁.bordism.outFace '' range T.basePoint))) :=
    fun _ h ↦ Or.inl h
  exact ((RelativeCohomologyOne.map_map _ hsub F hFc c').symm.trans
    (congrArg (RelativeCohomologyOne.map _ hsub) key)).trans
      (RelativeCohomologyOne.map_map _ hsub I hIc c)

end IsVariation

end Canon.DecoratedCobordism

end
