import Canon.TangleGeneral.Local.Proofs.Grid
import Canon.TangleGeneral.Values.Proofs.Bridge.Shape
import Mathlib.CategoryTheory.Limits.Types.Pushouts

/-!
# Attaching boxes to shapes

The shapes of two sets of faces have that of the union as their pushout over that of the meet.
A box with given vertices maps its multi-index into a larger one; when a larger shape is covered by
a smaller one and a box, the inclusion is local as soon as the box meets the smaller shape in a
local subdiagram, in particular in the maps which miss an end of a direction of length two.

## Main definitions

* `TangleGeneral.Values.boxMap v`: the inclusion of a box.

## Main results

* `TangleGeneral.Values.isPushout_shape_sup`: unions of shapes are pushouts.
* `TangleGeneral.Values.isLocal_shapeMap_of_box`: attaching a box with a long direction is local.
-/

open CategoryTheory Simplicial Opposite Limits

noncomputable section

namespace TangleGeneral.Values

variable {N : ℕ} {K q : Fin N → SimplexCategory}

/-- The shapes of two sets of faces, over that of their meet, have that of their union as
pushout. -/
theorem isPushout_shape_sup (s t : Faces K) :
    IsPushout (shapeMap (inf_le_left : s ⊓ t ≤ s)) (shapeMap inf_le_right)
      (shapeMap (le_sup_left : s ≤ s ⊔ t)) (shapeMap le_sup_right) := by
  refine Local.Sub.isPushout_of_app rfl fun J l ↦ ?_
  have : Mono (((shapeMap (le_sup_left : s ≤ s ⊔ t)).app J).app l) :=
    (mono_iff_injective _).2 fun x y e ↦ Subtype.ext (congrArg Subtype.val e :)
  refine Types.isPushout_of_isPullback_of_mono' ?_ ?_ fun y y' _ _ e ↦ ?_
  · refine (Types.isPullback_iff _ _ _ _).2 ⟨rfl, fun x x' e ↦ Subtype.ext
      (congrArg Subtype.val e.2 :), fun x y e ↦ ⟨⟨y.1, ?_, y.2⟩, ?_, rfl⟩⟩
    · exact (congrArg (labelledFace (J := J) · ∈ s) (congrArg Subtype.val e)).mp x.2
    · exact Subtype.ext (congrArg Subtype.val e).symm
  · refine Set.eq_univ_of_forall fun z ↦ ?_
    rcases z.2 with h | h
    · exact Or.inl ⟨⟨z.1, h⟩, rfl⟩
    · exact Or.inr ⟨⟨z.1, h⟩, rfl⟩
  · exact Subtype.ext (congrArg Subtype.val e :)

/-- The inclusion of the box with given vertices. -/
def boxMap (v : ∀ i, Fin ((q i).len + 1) ↪o Fin ((K i).len + 1)) :
    Canon.mapSpace.corep (op q) ⟶ Canon.mapSpace.corep (op K) where
  app J :=
    { app := fun _ ↦ ↾fun g ↦
        Quiver.Hom.op (fun i ↦ SimplexCategory.Hom.mk (v i).toOrderHom : q ⟶ K) ≫ g
      naturality := fun _ _ _ ↦ rfl }
  naturality J₁ J₂ a := by
    ext l g
    exact (Category.assoc _ g a).symm

variable {v : ∀ i, Fin ((q i).len + 1) ↪o Fin ((K i).len + 1)}

/-- The box is included injectively. -/
theorem boxMap_injective {J : (Fin N → SimplexCategory)ᵒᵖ} {l : SimplexCategoryᵒᵖ} :
    Function.Injective (((boxMap v).app J).app l) := fun _ _ e ↦
  Quiver.Hom.unop_inj (funext fun i ↦ SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _
    (funext fun x ↦ (v i).injective (congrArg (fun h : J.unop ⟶ K ↦ (h i).toOrderHom x)
      (congrArg Quiver.Hom.unop e) :))))

/-- The label is in the face of every map. -/
theorem labelledFace_snd {J : (Fin N → SimplexCategory)ᵒᵖ} (f : op K ⟶ J) :
    (labelledFace f).2 = Finset.univ :=
  Finset.eq_univ_of_forall fun β ↦ CobordismLow.Local.mem_labels.2 (Fin.succ_ne_zero β)

/-- The face of a map into the box. -/
theorem labelledFace_boxMap {J : (Fin N → SimplexCategory)ᵒᵖ} (g : op q ⟶ J) :
    labelledFace (Quiver.Hom.op (fun i ↦ SimplexCategory.Hom.mk (v i).toOrderHom : q ⟶ K) ≫ g) =
      CobordismLow.Local.embFace v (Function.Embedding.refl (Fin 1)) (labelledFace g) := by
  refine Prod.ext (funext fun i ↦ ?_) ?_
  · change Finset.univ.image (fun x ↦ v i ((g.unop i).toOrderHom x)) =
      (Finset.univ.image fun x ↦ (g.unop i).toOrderHom x).map (v i).toEmbedding
    rw [Finset.map_eq_image, Finset.image_image]
    rfl
  · exact (labelledFace_snd _).trans
      ((congrArg (Finset.map _) (labelledFace_snd g)).trans Finset.map_refl).symm

/-- A map whose face lies below the box factors through it. -/
theorem exists_boxMap_eq {J : (Fin N → SimplexCategory)ᵒᵖ} {l : SimplexCategoryᵒᵖ} (f : op K ⟶ J)
    (h : labelledFace f ≤ CobordismLow.Local.embFace v (Function.Embedding.refl (Fin 1))
      (CobordismLow.Local.topFace 1 q)) :
    ∃ g : op q ⟶ J, ((boxMap v).app J).app l g = f := by
  have hv : ∀ i (x : Fin ((J.unop i).len + 1)), ∃ y, v i y = (f.unop i).toOrderHom x := fun i x ↦ by
    obtain ⟨y, -, hy⟩ := Finset.mem_map.1
      (h.1 i (Finset.mem_image_of_mem _ (Finset.mem_univ x)))
    exact ⟨y, hy⟩
  choose u hu using hv
  refine ⟨Quiver.Hom.op (fun i ↦ SimplexCategory.Hom.mk ⟨u i, fun a b hab ↦ (v i).le_iff_le.1 (by
    rw [hu, hu]; exact (f.unop i).toOrderHom.monotone hab)⟩ : J.unop ⟶ q), ?_⟩
  exact Quiver.Hom.unop_inj (funext fun i ↦ SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _
    (funext fun x ↦ hu i x)))

/-- A corepresented diagram as a representable one. -/
def corepToRepresentable (q : Fin N → SimplexCategory) :
    Canon.mapSpace.corep (op q) ⟶ HigherCat.representable.{0} q where
  app _ := { app := fun _ ↦ ↾fun g ↦ ULift.up g.unop, naturality := fun _ _ _ ↦ rfl }
  naturality _ _ _ := rfl

instance isIso_corepToRepresentable (q : Fin N → SimplexCategory) :
    IsIso (corepToRepresentable q) :=
  ⟨{ app := fun _ ↦ { app := fun _ ↦ ↾fun g ↦ g.down.op, naturality := fun _ _ _ ↦ rfl }
     naturality := fun _ _ _ ↦ rfl }, rfl, rfl⟩

/-- A map misses an end exactly when its face does. -/
theorem mem_nonSpanning_iff {J : (Fin N → SimplexCategory)ᵒᵖ} {l : SimplexCategoryᵒᵖ}
    (f : op q ⟶ J) :
    (Local.nonSpanning q).Mem (((corepToRepresentable q).app J).app l f) ↔
      labelledFace f ∈ CobordismLow.Local.hullBoundary 1 q := by
  change (∃ i, (f.unop i).toOrderHom 0 ≠ 0 ∨
    (f.unop i).toOrderHom (Fin.last _) ≠ Fin.last _) ↔ ¬(_ ∧ _)
  rw [and_iff_left (labelledFace_snd f), not_forall]
  refine exists_congr fun i ↦ ?_
  change _ ↔ ¬((0 : Fin ((q i).len + 1)) ∈ Finset.univ.image (fun x ↦ (f.unop i).toOrderHom x) ∧
    Fin.last _ ∈ Finset.univ.image fun x ↦ (f.unop i).toOrderHom x)
  simp only [Finset.mem_image, Finset.mem_univ, true_and, not_and_or]
  refine or_congr ⟨fun h ⟨x, hx⟩ ↦ h (le_antisymm
    (((f.unop i).toOrderHom.monotone (Fin.zero_le x)).trans hx.le) (Fin.zero_le _)),
    fun h e ↦ h ⟨0, e⟩⟩ ⟨fun h ⟨x, hx⟩ ↦ h (le_antisymm (Fin.le_last _)
      (hx.ge.trans ((f.unop i).toOrderHom.monotone (Fin.le_last x)))), fun h e ↦ h ⟨_, e⟩⟩

/-- A subdiagram is local when its image under an isomorphism is. -/
theorem isLocal_ι_preimage {X X' : Local.Diagram N} (e : X ⟶ X') [IsIso e] (V : Local.Sub X')
    (h : Local.IsLocal V.ι) : Local.IsLocal (Local.Sub.preimage e V).ι := by
  have hb : ∀ J l, Function.Bijective ((e.app J).app l) := fun J l ↦
    (isIso_iff_bijective _).1 inferInstance
  let φ : (Local.Sub.preimage e V).toDiagram ⟶ V.toDiagram :=
    Local.Sub.lift ((Local.Sub.preimage e V).ι ≫ e) V fun z ↦ z.2
  have : IsIso φ := Local.Sub.isIso_lift _ _ _
    (fun {J l} ↦ (hb J l).1.comp Subtype.val_injective) fun {J l} z hz ↦ by
      obtain ⟨x, rfl⟩ := (hb J l).2 z
      exact ⟨⟨x, hz⟩, rfl⟩
  have h' : Local.IsLocal ((Local.Sub.preimage e V).ι ≫ e) := by
    rw [← Local.Sub.lift_ι ((Local.Sub.preimage e V).ι ≫ e) V fun z ↦ z.2]
    exact (Local.isLocal_of_isIso φ).comp h
  exact Local.IsLocal.of_comp_right (Local.isLocal_of_isIso e) h'

/-- The shape of the faces which miss an end is local when some direction has length two. -/
theorem isLocal_shape_hullBoundary {i : Fin N} (hi : 2 ≤ (q i).len) :
    Local.IsLocal (shape (CobordismLow.Local.hullBoundary 1 q)).ι := by
  have e : Local.Sub.preimage (corepToRepresentable q) (Local.nonSpanning q) =
      shape (CobordismLow.Local.hullBoundary 1 q) :=
    Local.Sub.ext fun {J l} f ↦ mem_nonSpanning_iff (l := l) f
  rw [← e]
  exact isLocal_ι_preimage _ _ (Local.isLocal_nonSpanning hi)

/-- **Attaching a box with a direction of length two is local.**  Let the larger set of faces be
covered by the smaller one and the box, and let the box meet the smaller one in the faces which
miss an end. -/
theorem isLocal_shapeMap_of_box {s t : Faces K} (hle : s ≤ t)
    (v : ∀ i, Fin ((q i).len + 1) ↪o Fin ((K i).len + 1)) {i : Fin N} (hi : 2 ≤ (q i).len)
    (htop : CobordismLow.Local.embFace v (Function.Embedding.refl (Fin 1))
      (CobordismLow.Local.topFace 1 q) ∈ t)
    (hcover : ∀ G ∈ t, G ∈ s ∨ G ≤ CobordismLow.Local.embFace v (Function.Embedding.refl (Fin 1))
      (CobordismLow.Local.topFace 1 q))
    (hmeet : ∀ G, CobordismLow.Local.embFace v (Function.Embedding.refl (Fin 1)) G ∈ s ↔
      G ∈ CobordismLow.Local.hullBoundary 1 q) :
    Local.IsLocal (shapeMap hle) := by
  refine Local.Sub.isLocal_of_attach (boxMap v) (shape_mono hle) (fun {J _} g ↦ ?_)
    (fun {J l} f hf ↦ (hcover _ hf).imp id fun h ↦ exists_boxMap_eq f h)
    (fun _ _ _ _ e ↦ boxMap_injective e) ?_
  · exact (congrArg (· ∈ t) (labelledFace_boxMap g)).mpr
      (t.lower (CobordismLow.Local.embFace_mono _ _ (CobordismLow.Local.le_topFace _)) htop)
  · have e : Local.Sub.preimage (boxMap v) (shape s) =
        shape (CobordismLow.Local.hullBoundary 1 q) :=
      Local.Sub.ext fun {J _} g ↦
        (iff_of_eq (congrArg (· ∈ s) (labelledFace_boxMap g))).trans (hmeet _)
    rw [e]
    exact isLocal_shape_hullBoundary hi

end TangleGeneral.Values
