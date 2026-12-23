import Canon.TangleGeneral.Local.Proofs.PairStep
import Canon.TangleGeneral.Values.Proofs.Bridge.Extension
import Canon.TangleGeneral.Values.Proofs.CubeShape

/-!
# Extension relative to the ends of an edge

Let an extension from a shape to a larger one hold in a diagram with its first index fixed at an
edge and at a vertex, the restrictions to the two ends keeping the chosen components.  The ends of
the edge times the larger shape are then filled one after the other, and what is left extends.

## Main definitions

* `TangleGeneral.Values.consShapeMaps`: maps out of an edge times a shape.
* `TangleGeneral.Values.endsWith s t`: the edge times `s` with the ends times `t`.

## Main results

* `TangleGeneral.Values.spreadMaps_headPush`: naturality in the simplex spread along.
* `TangleGeneral.Values.extendsOver_endsWith`: extension relative to the ends.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite
open CobordismGeneral.Values (consIndex)
open Canon (mapSpace IsInjectivelyFibrant)

noncomputable section

namespace TangleGeneral.Values

variable {N : ℕ} {q q' : SimplexCategory}

/-- A map of simplices, on the indices beginning with them. -/
def consIndexMap (g : q' ⟶ q) (N : ℕ) : consIndex q' N ⟶ consIndex q N where
  app x := Fin.cases g fun i ↦ 𝟙 (x i)
  naturality x y f := funext fun i ↦ by
    induction i using Fin.cases with
    | zero => exact (Category.id_comp g).trans (Category.comp_id g).symm
    | succ i => exact (Category.comp_id (f i)).trans (Category.id_comp (f i)).symm

/-- A map of simplices, on what is spread along them. -/
abbrev headPush (g : q' ⟶ q) (W : Local.Diagram N) :
    (spread q' N).obj W ⟶ (spread q N).obj W :=
  Functor.whiskerLeft (Pi.eval (fun _ : Fin (N + 1) ↦ SimplexCategory) 0).op
    (Functor.whiskerRight (yoneda.map g) (Functor.const SimplexCategoryᵒᵖ)) ▷
      (tailPart N ⋙ W)

/-- Maps out of spread diagrams are natural in the simplex spread along. -/
theorem spreadMaps_headPush (g : q' ⟶ q) (W : Local.Diagram N) (A : Local.Diagram (N + 1)) :
    mapSpace.precomp (headPush g W) A ≫ (spreadMaps q' W A).hom =
      (spreadMaps q W A).hom ≫
        mapSpace.postcomp W (Functor.whiskerRight (NatTrans.op (consIndexMap g N)) A) := by
  refine SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _ fun φ ↦ ?_
  refine NatTrans.ext (funext fun x ↦ SSet.hom_ext fun m ↦
    ConcreteCategory.hom_ext _ _ fun z ↦ ?_)
  have h := ConcreteCategory.congr_hom
    (NatTrans.congr_app (φ.naturality ((NatTrans.op (consIndexMap g N)).app x)) m)
    (((show ((headPart q N).obj ((consIndex q N).op.obj x)).obj m from 𝟙 q, z.1), z.2) :
      (((spread q N).obj W).obj ((consIndex q N).op.obj x)).obj m × _)
  refine Eq.trans ?_ h
  refine congrArg ((φ.app _).app m) (Prod.ext (Prod.ext ?_ ?_) rfl)
  · change (𝟙 q' : q' ⟶ q') ≫ g = g ≫ 𝟙 q
    rw [Category.comp_id, Category.id_comp]
  · exact (congrArg (fun t ↦ (W.map t).app m z.1) (show
        (tailPart N).map ((NatTrans.op (consIndexMap g N)).app x) = 𝟙 x from rfl)).trans
      (ConcreteCategory.congr_hom (NatTrans.congr_app (W.map_id _) m) z.1) |>.symm

variable {K : Fin N → SimplexCategory}

/-- Maps out of an edge times a shape are maps out of the shape into the fixed diagram. -/
def consShapeMaps (s : Faces K) (A : Local.Diagram (N + 1)) :
    mapSpace (shape (consFaces s)).toDiagram A ⟶
      mapSpace (shape s).toDiagram ((consIndex ⦋1⦌ N).op ⋙ A) :=
  mapSpace.precomp (consShapeIso s).hom A ≫ (spreadMaps ⦋1⦌ _ A).hom

instance (s : Faces K) (A : Local.Diagram (N + 1)) : IsIso (consShapeMaps s A) := by
  have : IsIso (mapSpace.precomp (consShapeIso s).hom A) :=
    ⟨mapSpace.precomp (consShapeIso s).inv A,
      by rw [← Canon.mapSpace.precomp_comp, Iso.inv_hom_id, Canon.mapSpace.precomp_id],
      by rw [← Canon.mapSpace.precomp_comp, Iso.hom_inv_id, Canon.mapSpace.precomp_id]⟩
  exact inferInstanceAs (IsIso (_ ≫ _))

/-- Restriction to a smaller shape agrees. -/
theorem consShapeMaps_precomp {s t : Faces K} (h : s ≤ t) (A : Local.Diagram (N + 1)) :
    consShapeMaps t A ≫ mapSpace.precomp (shapeMap h) ((consIndex ⦋1⦌ N).op ⋙ A) =
      mapSpace.precomp (shapeMap (consFaces_mono h)) A ≫ consShapeMaps s A := by
  rw [consShapeMaps, consShapeMaps, Category.assoc, spreadMaps_precomp, ← Category.assoc,
    ← Category.assoc, ← Canon.mapSpace.precomp_comp, ← Canon.mapSpace.precomp_comp,
    consShapeIso_shapeMap]

/-- The faces over `t` which lie at the end `x`. -/
def endFaces (x : Fin 2) (t : Faces K) : Faces ((consIndex ⦋1⦌ N).obj K) :=
  consFaces t ⊓
    { carrier := {G | G.1 0 ⊆ {x}}
      lower' := fun _ _ hle h ↦ (hle.1 0).trans h }

/-- The edge times `s`, with the ends times `t`. -/
def endsWith (s t : Faces K) : Faces ((consIndex ⦋1⦌ N).obj K) :=
  consFaces s ⊔ endFaces 0 t ⊔ endFaces 1 t

/-- The edge times `s` lies in what is glued to it. -/
theorem consFaces_le_endsWith (s t : Faces K) : consFaces s ≤ endsWith s t :=
  fun _ h ↦ Or.inl (Or.inl h)

/-- The edge times `s` with the ends lies over `t`. -/
theorem endsWith_le {s t : Faces K} (hst : s ≤ t) : endsWith s t ≤ consFaces t :=
  sup_le (sup_le (consFaces_mono hst) inf_le_left) inf_le_left

variable {A : Local.Diagram (N + 1)} {s t : Faces K}

/-- Adding an end: what is there meets it in `s`. -/
theorem extendsOver_addEnd (hA : IsInjectivelyFibrant A) (hst : s ≤ t)
    {T : Set (SSet.π₀ (mapSpace (shape s).toDiagram ((consIndex ⦋1⦌ N).op ⋙ A)))}
    {T₀ : Set (SSet.π₀ (mapSpace (shape s).toDiagram ((consIndex ⦋0⦌ N).op ⋙ A)))}
    (h₀ : Local.ExtendsOver _ T₀ (shapeMap hst)) (x : Fin 2)
    (hT : ∀ c ∈ T, SSet.mapπ₀ (mapSpace.postcomp _ (Functor.whiskerRight (NatTrans.op
      (consIndexMap (SimplexCategory.const ⦋0⦌ ⦋1⦌ x) N)) A)) c ∈ T₀)
    {V : Faces ((consIndex ⦋1⦌ N).obj K)} (hV : consFaces s ≤ V)
    (hmeet : ∀ G ∈ V, G.1 0 = {x} →
      ((fun i ↦ G.1 i.succ, G.2) : CobordismLow.Local.Face 1 K) ∈ s) :
    Local.ExtendsOver A
      (Local.classesOver A (shapeMap hV) (SSet.mapπ₀ (consShapeMaps s A) ⁻¹' T))
      (shapeMap (le_sup_left (b := endFaces x t) : V ≤ V ⊔ endFaces x t)) := by
  let g : ⦋0⦌ ⟶ ⦋1⦌ := SimplexCategory.const ⦋0⦌ ⦋1⦌ x
  let φ : (spread ⦋0⦌ N).obj (shape t).toDiagram ⟶
      mapSpace.corep (op ((consIndex ⦋1⦌ N).obj K)) :=
    headPush g (shape t).toDiagram ≫ (consShapeIso t).hom ≫ (shape (consFaces t)).ι
  have hφ : ∀ {d : (Fin (N + 1) → SimplexCategory)ᵒᵖ} {l : SimplexCategoryᵒᵖ}
      (z : (((spread ⦋0⦌ N).obj (shape t).toDiagram).obj d).obj l),
      (labelledFace ((φ.app d).app l z)).1 0 = {x} := fun _ ↦
    Finset.image_const Finset.univ_nonempty x
  have sq := Local.Sub.isPushout_attach φ (shape_mono (le_sup_left (b := endFaces x t) :
      V ≤ V ⊔ endFaces x t))
    (fun z ↦ Or.inr ⟨z.2.2, (hφ z).subset⟩)
    (fun {d l} y hy ↦ hy.imp id fun hy ↦
      ⟨((SimplexCategory.const (d.unop 0) ⦋0⦌ 0 : d.unop 0 ⟶ ⦋0⦌),
        ⟨Quiver.Hom.op fun i ↦ y.unop i.succ, hy.1⟩),
        Quiver.Hom.unop_inj (funext fun i ↦ by
          induction i using Fin.cases with
          | zero => exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun u ↦
              (Finset.mem_singleton.1
                (hy.2 (Finset.mem_image.2 ⟨u, Finset.mem_univ _, rfl⟩))).symm))
          | succ i => rfl)⟩)
    fun {_ _} _ _ _ _ e ↦ Prod.ext (SimplexCategory.isTerminalZero.hom_ext _ _)
      (Subtype.ext (Quiver.Hom.unop_inj (funext fun i ↦
        congrFun (congrArg Quiver.Hom.unop e) i.succ)))
  let e : (spread ⦋0⦌ N).obj (shape s).toDiagram ⟶
      (Local.Sub.preimage φ (shape V)).toDiagram :=
    Local.Sub.lift ((spread ⦋0⦌ N).map (shapeMap hst)) _ fun z ↦ hV z.2.2
  have : IsIso e := Local.Sub.isIso_lift _ _ _
    (fun {_ _} _ _ h ↦ Prod.ext (congrArg Prod.fst h :)
      (Subtype.ext (congrArg (fun w ↦ w.2.1) h :)))
    fun z hz ↦ ⟨(z.1, ⟨z.2.1, hmeet _ hz (hφ z)⟩), rfl⟩
  have sq' := (IsPushout.of_horiz_isIso ⟨(Category.comp_id _).symm⟩ :
    IsPushout e ((spread ⦋0⦌ N).map (shapeMap hst)) (Local.Sub.preimage φ (shape V)).ι
      (𝟙 _)).paste_horiz sq
  have ea :
      e ≫ Local.Sub.lift ((Local.Sub.preimage φ (shape V)).ι ≫ φ) (shape V) (fun z ↦ z.2) =
      headPush g (shape s).toDiagram ≫ (consShapeIso s).hom ≫ shapeMap hV :=
    (cancel_mono (shape V).ι).1 rfl
  rw [ea] at sq'
  have hb : Local.ExtendsOver A
      (SSet.mapπ₀ (spreadMaps ⦋0⦌ (shape s).toDiagram A).hom ⁻¹' T₀)
      ((spread ⦋0⦌ N).map (shapeMap hst)) :=
    extendsOver_preimage_of_weakEquivalence hA (isInjectivelyFibrant_consIndex hA ⦋0⦌)
      (spreadMaps_precomp _ _ _) (Canon.IsWeakEquivalence.of_isIso _)
      (Canon.IsWeakEquivalence.of_isIso _) h₀
  refine Local.ExtendsOver.of_isPushout sq' hb fun c hc ↦ ?_
  obtain ⟨y, rfl⟩ := SSet.π₀.mk_surjective c
  have hc' : SSet.π₀.mk ((mapSpace.precomp (shapeMap hV) A).app _ y) ∈
      SSet.mapπ₀ (consShapeMaps s A) ⁻¹' T := Local.mk_mem_classesOver.1 hc
  have hy := hT _ hc'
  rw [Local.mk_mem_classesOver, Set.mem_preimage, SSet.mapπ₀_mk]
  rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk, consShapeMaps, ← NatTrans.comp_app_apply,
    ← NatTrans.comp_app_apply] at hy
  have e' : mapSpace.precomp (shapeMap hV) A ≫
      (mapSpace.precomp (consShapeIso s).hom A ≫ (spreadMaps ⦋1⦌ _ A).hom) ≫
        mapSpace.postcomp _ (Functor.whiskerRight (NatTrans.op (consIndexMap g N)) A) =
      mapSpace.precomp
          (headPush g (shape s).toDiagram ≫ (consShapeIso s).hom ≫ shapeMap hV) A ≫
        (spreadMaps ⦋0⦌ _ A).hom := by
    rw [Category.assoc, ← spreadMaps_headPush, Canon.mapSpace.precomp_comp,
      Canon.mapSpace.precomp_comp, Category.assoc, Category.assoc]
  rw [e'] at hy
  rw [← NatTrans.comp_app_apply]
  exact hy

/-- **Extension relative to the ends.**  An extension from `s` to `t` with the first index fixed at
an edge and at a vertex gives one from the edge times `s` with the ends to the edge times `t`. -/
theorem extendsOver_endsWith (hA : IsInjectivelyFibrant A) (hst : s ≤ t)
    {T : Set (SSet.π₀ (mapSpace (shape s).toDiagram ((consIndex ⦋1⦌ N).op ⋙ A)))}
    {T₀ : Set (SSet.π₀ (mapSpace (shape s).toDiagram ((consIndex ⦋0⦌ N).op ⋙ A)))}
    (h₁ : Local.ExtendsOver _ T (shapeMap hst)) (h₀ : Local.ExtendsOver _ T₀ (shapeMap hst))
    (hT : ∀ x : Fin 2, ∀ c ∈ T, SSet.mapπ₀ (mapSpace.postcomp _ (Functor.whiskerRight
      (NatTrans.op (consIndexMap (SimplexCategory.const ⦋0⦌ ⦋1⦌ x) N)) A)) c ∈ T₀) :
    Local.ExtendsOver A
      (Local.classesOver A (shapeMap (consFaces_le_endsWith s t))
        (SSet.mapπ₀ (consShapeMaps s A) ⁻¹' T))
      (shapeMap (endsWith_le hst)) := by
  let T' := SSet.mapπ₀ (consShapeMaps s A) ⁻¹' T
  have ha := extendsOver_addEnd hA hst h₀ 0 (hT 0) (le_refl (consFaces s)) fun _ h _ ↦ h
  have hb := extendsOver_addEnd hA hst h₀ 1 (hT 1) (le_sup_left (b := endFaces 0 t))
    fun G h e ↦ h.elim id fun h ↦ absurd (Finset.mem_singleton.1
      (h.2 (e.symm ▸ Finset.mem_singleton_self (1 : Fin 2)))) Fin.zero_ne_one.symm
  have hfirst : Local.ExtendsOver A T'
      (shapeMap (le_sup_left (b := endFaces 0 t) : consFaces s ≤ _)) :=
    ha.mono fun c hc ↦ by
      obtain ⟨y, rfl⟩ := SSet.π₀.mk_surjective c
      exact Local.mk_mem_classesOver.2 hc
  have hall : Local.ExtendsOver A T' (shapeMap (consFaces_mono hst)) := by
    exact extendsOver_preimage_of_weakEquivalence hA (isInjectivelyFibrant_consIndex hA ⦋1⦌)
      (consShapeMaps_precomp hst A) (Canon.IsWeakEquivalence.of_isIso _)
      (Canon.IsWeakEquivalence.of_isIso _) h₁
  have hcorner : Local.ExtendsOver A T'
      (shapeMap (le_sup_left (b := endFaces 0 t) : consFaces s ≤ _) ≫
        shapeMap (le_sup_left (b := endFaces 1 t) : consFaces s ⊔ endFaces 0 t ≤ _)) :=
    hfirst.comp hb
  have e₁ : shapeMap (le_sup_left (b := endFaces 0 t) : consFaces s ≤ _) ≫
      shapeMap (le_sup_left (b := endFaces 1 t) : consFaces s ⊔ endFaces 0 t ≤ _) =
      shapeMap (consFaces_le_endsWith s t) :=
    Local.Sub.homOfLE_comp _ _
  rw [e₁] at hcorner
  have e₂ : shapeMap (consFaces_le_endsWith s t) ≫ shapeMap (endsWith_le hst) =
      shapeMap (consFaces_mono hst) :=
    Local.Sub.homOfLE_comp _ _
  rw [← e₂] at hall
  exact hcorner.of_comp hA (β := shapeMap (endsWith_le hst)) hall

end TangleGeneral.Values
