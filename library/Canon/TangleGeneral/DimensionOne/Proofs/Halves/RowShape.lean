import Canon.TangleGeneral.Values.Proofs.Exports.Boxes
import Canon.Other.Proofs.Lemmas.HigherCategory.MappingSpace.Adjoint

/-!
# A row of data with a box

A row of a multi-index meets data in a part.  When a box in the row completes this part to all
the faces of the row which miss an end, the part and the box generate the row locally.

## Main results

* `TangleGeneral.DimensionOne.isLocal_desc_rowBox`: the part and the box generate the row.
* `TangleGeneral.DimensionOne.boxMap_faceBox`: a box in a row, in the configuration.
-/

open CategoryTheory Simplicial Opposite Limits
open CobordismLow.Local (Face embFace topFace hullBoundary pullFaces)
open TangleGeneral.Local (IsLocal)
open TangleGeneral.Values (Faces shape shapeMap faceBox faceBoxBoundary boxMap boxMap_injective
  isPushout_faceBox isLocal_shape_hullBoundary labelledFace_boxMap)
open Canon (mapSpace)

noncomputable section

namespace TangleGeneral.DimensionOne

variable {N : ℕ} {c q K : Fin N → SimplexCategory}
  {R : ∀ i, Fin ((q i).len + 1) ↪o Fin ((K i).len + 1)}
  {W : ∀ i, Fin ((c i).len + 1) ↪o Fin ((q i).len + 1)}
  {U : ∀ i, Fin ((c i).len + 1) ↪o Fin ((K i).len + 1)}

/-- A box of the multi-index is a part of it. -/
instance mono_boxMap : Mono (boxMap W) :=
  (NatTrans.mono_iff_mono_app _).2 fun _ ↦ (NatTrans.mono_iff_mono_app _).2 fun _ ↦
    (mono_iff_injective _).2 boxMap_injective

/-- The faces of a box in a row, in the whole. -/
theorem embFace_embFace_eq (he : ∀ i x, R i (W i x) = U i x) (G : Face 1 c) :
    embFace R (Function.Embedding.refl (Fin 1)) (embFace W (Function.Embedding.refl (Fin 1)) G) =
      embFace U (Function.Embedding.refl (Fin 1)) G := by
  refine Prod.ext (funext fun i ↦ ?_) Finset.map_refl
  refine (Finset.map_map _ _ _).trans (congrArg (Finset.map · (G.1 i)) ?_)
  exact Function.Embedding.ext (he i)

/-- **A part and a box generate a row** in which the box completes the part to the faces which
miss an end, when the row has two intervals in a direction. -/
theorem isLocal_desc_rowBox {s : Faces q} (hle : s ≤ hullBoundary 1 q)
    (htop : embFace W (Function.Embedding.refl (Fin 1)) (topFace 1 c) ∈ hullBoundary 1 q)
    (hmeet : ∀ G, embFace W (Function.Embedding.refl (Fin 1)) G ∈ s ↔ G ∈ hullBoundary 1 c)
    (hcover : ∀ G ∈ hullBoundary 1 q,
      G ∈ s ∨ G ≤ embFace W (Function.Embedding.refl (Fin 1)) (topFace 1 c))
    {i : Fin N} (hi : 2 ≤ (q i).len)
    (w : faceBoxBoundary W (fun G hG ↦ (hmeet G).2 hG) ≫ (shape s).ι =
      (shape (hullBoundary 1 c)).ι ≫ boxMap W) :
    IsLocal (pushout.desc (shape s).ι (boxMap W) w) := by
  have sq := isPushout_faceBox hle htop hmeet hcover
  have e : pushout.desc (shape s).ι (boxMap W) w =
      sq.isoPushout.inv ≫ (shape (hullBoundary 1 q)).ι := by
    refine pushout.hom_ext ?_ ?_
    · rw [pushout.inl_desc, IsPushout.inl_isoPushout_inv_assoc]
      rfl
    · rw [pushout.inr_desc, IsPushout.inr_isoPushout_inv_assoc]
      rfl
  rw [e]
  exact (Local.isLocal_of_isIso _).comp (isLocal_shape_hullBoundary hi)

/-- **Data with a box cover a row.**  The faces of a row which lie in the data with a box are in
the data or in the box. -/
theorem mem_pullFaces_or_le (he : ∀ i x, R i (W i x) = U i x) {S S' : Faces K}
    (hcover : ∀ G ∈ S', G ∈ S ∨ G ≤ embFace U (Function.Embedding.refl (Fin 1)) (topFace 1 c))
    {G : Face 1 q} (hG : embFace R (Function.Embedding.refl (Fin 1)) G ∈ S') :
    G ∈ pullFaces R (Function.Embedding.refl (Fin 1)) S ∨
      G ≤ embFace W (Function.Embedding.refl (Fin 1)) (topFace 1 c) := by
  refine (hcover _ hG).imp (CobordismLow.Local.mem_pullFaces _ _).2 fun h ↦ ?_
  rw [← embFace_embFace_eq he] at h
  refine Prod.le_def.2 ⟨fun i ↦ Finset.map_subset_map.1 (h.1 i), fun β _ ↦ ?_⟩
  exact Finset.mem_map.2 ⟨β, Finset.mem_univ β, rfl⟩

/-- A box in a row, carried into a configuration with the row. -/
theorem boxMap_faceBox (he : ∀ i x, R i (W i x) = U i x) {t T : Faces K} (hle : t ≤ T)
    (hR : embFace R (Function.Embedding.refl (Fin 1)) (topFace 1 q) ∈ T)
    (hU : embFace U (Function.Embedding.refl (Fin 1)) (topFace 1 c) ∈ t) :
    boxMap W ≫ faceBox R hR = faceBox U hU ≫ shapeMap hle := by
  refine NatTrans.ext (funext fun d ↦ NatTrans.ext (funext fun n ↦ ?_))
  ext g
  refine Subtype.ext ?_
  refine (Category.assoc _ _ g).symm.trans (congrArg (· ≫ g) ?_)
  refine Quiver.Hom.unop_inj (funext fun i ↦ SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ ?_))
  exact funext (he i)

/-- **Values on the sum of a row and a motion of its part.**  A value on the motion and the maps
out of a configuration over given data give values on both. -/
theorem exists_values_pushout {O P A C M : Local.Diagram N} {a : O ⟶ P} {ι : A ⟶ C} {e : A ⟶ M}
    {t : C ⟶ P} {u : A ⟶ O} (w : ι ≫ t = u ≫ a) {Z : Local.Diagram N}
    (o : (mapSpace O Z) _⦋0⦌) {x : (mapSpace M Z) _⦋0⦌}
    (hx : (mapSpace.precomp e Z).app _ x = (mapSpace.precomp u Z).app _ o) :
    ∃ ω : pullback (mapSpace.precomp a Z) (SSet.const (X := Δ[0]) o) ⟶
        mapSpace (pushout e ι) Z,
      ω ≫ mapSpace.precomp (pushout.inl _ _) Z = SSet.const x ∧
      ω ≫ mapSpace.precomp (pushout.inr _ _) Z = pullback.fst _ _ ≫ mapSpace.precomp t Z := by
  have sq := Canon.mapSpace.isPullback_precomp (IsPushout.of_hasPushout e ι) Z
  have h : SSet.const x ≫ mapSpace.precomp e Z =
      (pullback.fst _ _ ≫ mapSpace.precomp t Z :
        pullback (mapSpace.precomp a Z) (SSet.const (X := Δ[0]) o) ⟶ _) ≫
        mapSpace.precomp ι Z := by
    rw [SSet.const_comp, hx, Category.assoc, ← Canon.mapSpace.precomp_comp, w,
      Canon.mapSpace.precomp_comp, pullback.condition_assoc, SSet.const_comp, SSet.comp_const]
  exact ⟨sq.lift _ _ h, sq.lift_fst _ _ h, sq.lift_snd _ _ h⟩

end TangleGeneral.DimensionOne
