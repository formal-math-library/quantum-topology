import Canon.TangleGeneral.Values.Proofs.Bridge.Cells
import Canon.TangleGeneral.Values.Proofs.Mirror.Shapes
import Canon.TangleGeneral.Values.Proofs.Pointed.Caps

/-!
# The corner read backwards

The corner of a cap has the three vertices after the first on its top.  Exchanging the outer two
carries it to itself and its sides with the left short edge to those with the right one.  So a map
out of the corner into a diagram is one into the diagram with the first direction read backwards.

## Main definitions

* `TangleGeneral.Values.flipFace`, `flipFaces`: faces and sets of faces with the outer vertices
  exchanged.
* `TangleGeneral.Values.cornerMirror`: maps out of part of the corner, read backwards.

## Main results

* `TangleGeneral.Values.flipFaces_pairCorner`, `flipFaces_cornerLeft`
* `TangleGeneral.Values.isIso_cornerMirror`, `precomp_cornerMirror`
* `TangleGeneral.Values.faceValue_cornerMirror`: the values of a mirrored map.
-/

open CategoryTheory Simplicial Opposite
open Canon (mapSpace)
open CobordismGeneral.Values (revDirections revMap_self revMap_of_ne)
open CobordismLow.Local (Face pairIndex pairCorner avoiding mem_avoiding cornerLeft cornerSides
  cornerBoundary)

noncomputable section

namespace TangleGeneral.Values

/-- The vertices of the first direction moved up by one, the last one kept. -/
def cornerShift : (⦋3⦌ : SimplexCategory) ⟶ ⦋3⦌ :=
  SimplexCategory.Hom.mk
    { toFun := fun w ↦ (![1, 2, 3, 3] : Fin 4 → Fin 4) w
      monotone' := (by decide : Monotone fun w : Fin 4 ↦ (![1, 2, 3, 3] : Fin 4 → Fin 4) w) }

/-- The shift in the first direction of the configuration. -/
def cornerShiftIndex : pairIndex ⟶ pairIndex :=
  fun j ↦ match j with
    | 0 => cornerShift
    | 1 => 𝟙 _

/-- The exchange of the outer vertices after the first. -/
def flipVertex (v : Fin 4) : Fin 4 :=
  cornerShift.toOrderHom v.rev

/-- A map out of the configuration with the outer vertices of its corner exchanged. -/
def flipMap {J : (Fin 2 → SimplexCategory)ᵒᵖ} (f : op pairIndex ⟶ J) : op pairIndex ⟶ J :=
  cornerShiftIndex.op ≫ (revDirections 0).op.map f

/-- A face with the outer vertices exchanged. -/
def flipFace (G : Face 1 pairIndex) : Face 1 pairIndex :=
  (fun j ↦ match j with
    | 0 => (G.1 0).image flipVertex
    | 1 => G.1 1, G.2)

/-- The face of a flipped map is flipped. -/
theorem labelledFace_flipMap {J : (Fin 2 → SimplexCategory)ᵒᵖ} (f : op pairIndex ⟶ J) :
    labelledFace (flipMap f) = flipFace (labelledFace f) := by
  refine Prod.ext (funext fun j ↦ ?_) rfl
  match j with
  | 0 =>
    change Finset.univ.image (fun x ↦ cornerShift.toOrderHom
      ((CobordismGeneral.Values.revMap 0 f.unop 0).toOrderHom x)) =
        (Finset.univ.image fun x ↦ (f.unop 0).toOrderHom x).image flipVertex
    refine Eq.trans ?_ (Finset.image_image).symm
    refine Finset.ext fun y ↦ ?_
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨fun ⟨x, hx⟩ ↦ ⟨x.rev, hx⟩, fun ⟨x, hx⟩ ↦ ⟨x.rev, by
      refine Eq.trans ?_ hx
      change cornerShift.toOrderHom ((CobordismGeneral.Values.revMap 0 f.unop 0).toOrderHom x.rev) =
        flipVertex ((f.unop 0).toOrderHom x)
      rw [revMap_self]
      exact congrArg (fun z ↦ cornerShift.toOrderHom (Fin.rev ((f.unop 0).toOrderHom z)))
        (Fin.rev_rev x)⟩⟩
  | 1 =>
    change Finset.univ.image (fun x ↦ (CobordismGeneral.Values.revMap 0 f.unop 1).toOrderHom x) = _
    rw [revMap_of_ne 0 _ (by decide : (1 : Fin 2) ≠ 0)]
    rfl

/-- Exchanging keeps the inclusions of faces. -/
theorem flipFace_le {G G' : Face 1 pairIndex} (h : G ≤ G') : flipFace G ≤ flipFace G' := by
  refine ⟨fun j ↦ ?_, h.2⟩
  match j with
  | 0 => exact Finset.image_subset_image (h.1 0)
  | 1 => exact h.1 1

/-- The vertices of the first direction in the corner. -/
theorem pairCorner_fst {G : Face 1 pairIndex} (h : G ∈ pairCorner) :
    G.1 0 ⊆ ({1, 2, 3} : Finset (Fin 4)) :=
  h.1.1

/-- The exchange is an involution on the vertices after the first. -/
theorem flipVertex_flipVertex {v : Fin 4} (hv : v ∈ ({1, 2, 3} : Finset (Fin 4))) :
    flipVertex (flipVertex v) = v :=
  (by decide : ∀ w : Fin 4, w ∈ ({1, 2, 3} : Finset (Fin 4)) → flipVertex (flipVertex w) = w) v hv

/-- Exchanging twice gives back a face of the corner. -/
theorem flipFace_flipFace {G : Face 1 pairIndex} (h : G.1 0 ⊆ ({1, 2, 3} : Finset (Fin 4))) :
    flipFace (flipFace G) = G := by
  refine Prod.ext (funext fun j ↦ ?_) rfl
  match j with
  | 0 =>
    change ((G.1 0).image flipVertex).image flipVertex = G.1 0
    exact Finset.image_image.trans
      ((Finset.image_congr fun v hv ↦ flipVertex_flipVertex (h hv)).trans Finset.image_id')
  | 1 => rfl

/-- A flipped map flipped again, for a map of the corner. -/
theorem flipMap_flipMap {J : (Fin 2 → SimplexCategory)ᵒᵖ} {f : op pairIndex ⟶ J}
    (h : labelledFace f ∈ pairCorner) : flipMap (flipMap f) = f := by
  refine Quiver.Hom.unop_inj (funext fun j ↦ SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _
    (funext fun x ↦ ?_)))
  match j, x with
  | 0, x =>
    have hx : (f.unop 0).toOrderHom x ∈ ({1, 2, 3} : Finset (Fin 4)) :=
      pairCorner_fst h (Finset.mem_image_of_mem _ (Finset.mem_univ x))
    refine Eq.trans ?_ (flipVertex_flipVertex hx)
    change cornerShift.toOrderHom ((CobordismGeneral.Values.revMap 0 (flipMap f).unop 0).toOrderHom
      x) = _
    rw [revMap_self]
    change cornerShift.toOrderHom (Fin.rev (cornerShift.toOrderHom
      ((CobordismGeneral.Values.revMap 0 f.unop 0).toOrderHom x.rev))) = _
    rw [revMap_self]
    exact congrArg (fun z ↦ cornerShift.toOrderHom (Fin.rev (cornerShift.toOrderHom
      (Fin.rev ((f.unop 0).toOrderHom z))))) (Fin.rev_rev x)
  | 1, x =>
    change ((CobordismGeneral.Values.revMap 0 (flipMap f).unop 1).toOrderHom x) = _
    rw [revMap_of_ne 0 _ (by decide : (1 : Fin 2) ≠ 0)]
    change ((CobordismGeneral.Values.revMap 0 f.unop 1).toOrderHom x) = _
    rw [revMap_of_ne 0 _ (by decide : (1 : Fin 2) ≠ 0)]

/-- A set of faces with the outer vertices exchanged, inside the corner. -/
def flipFaces (t : Faces pairIndex) : Faces pairIndex where
  carrier := {G | G ∈ pairCorner ∧ flipFace G ∈ t}
  lower' _ _ hle h := ⟨pairCorner.lower hle h.1, t.lower (flipFace_le hle) h.2⟩

/-- Exchanging keeps the inclusions of sets of faces. -/
theorem flipFaces_mono {s t : Faces pairIndex} (h : s ≤ t) : flipFaces s ≤ flipFaces t :=
  fun _ hG ↦ ⟨hG.1, h hG.2⟩

/-- The exchange on subsets of the vertices after the first. -/
theorem subset_image_flipVertex_iff {a s : Finset (Fin 4)} (ha : a ⊆ {1, 2, 3})
    (hs : s ⊆ {1, 2, 3}) : a ⊆ s.image flipVertex ↔ a.image flipVertex ⊆ s := by
  refine ⟨fun h y hy ↦ ?_, fun h x hx ↦ ?_⟩
  · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 (h hx)
    rwa [flipVertex_flipVertex (hs hz)]
  · exact Finset.mem_image.2 ⟨flipVertex x, h (Finset.mem_image_of_mem _ hx),
      flipVertex_flipVertex (ha hx)⟩

/-- A flipped face avoids a box when the face avoids the flipped box. -/
theorem flipFace_mem_avoiding {G : Face 1 pairIndex} (hG : G.1 0 ⊆ ({1, 2, 3} : Finset (Fin 4)))
    {a : Finset (Fin 4)} (ha : a ⊆ {1, 2, 3}) {a' : Finset (Fin 4)}
    (e : a.image flipVertex = a') (b : Finset (Fin 3)) :
    flipFace G ∈ avoiding (k := pairIndex) a b ↔ G ∈ avoiding (k := pairIndex) a' b := by
  subst e
  exact not_congr (and_congr_right fun _ ↦ and_congr_left fun _ ↦
    subset_image_flipVertex_iff ha hG)

/-- The corner is carried to itself. -/
theorem flipFace_mem_pairCorner {G : Face 1 pairIndex} (h : G ∈ pairCorner) :
    flipFace G ∈ pairCorner := by
  refine ⟨⟨?_, ?_⟩, (flipFace_mem_avoiding (pairCorner_fst h) (by decide) (by decide) _).2 h.2⟩
  · intro x hx
    replace hx : x ∈ (G.1 0).image flipVertex := hx
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hx
    exact (by decide : ∀ w : Fin 4, flipVertex w ∈ ({1, 2, 3} : Finset (Fin 4))) v
  · exact h.1.2

/-- **The corner is carried to itself.** -/
theorem flipFaces_pairCorner : flipFaces pairCorner = pairCorner :=
  SetLike.ext fun G ↦ show (G ∈ pairCorner ∧ flipFace G ∈ pairCorner) ↔ G ∈ pairCorner from
    ⟨fun h ↦ h.1, fun h ↦ ⟨h, flipFace_mem_pairCorner h⟩⟩

/-- A set in the corner is flipped back by flipping again. -/
theorem flipFaces_flipFaces {t : Faces pairIndex} (ht : t ≤ pairCorner) :
    flipFaces (flipFaces t) = t := by
  refine SetLike.ext fun G ↦ show (G ∈ pairCorner ∧ flipFace G ∈ pairCorner ∧
      flipFace (flipFace G) ∈ t) ↔ G ∈ t from
    ⟨fun h ↦ ?_, fun h ↦ ⟨ht h, flipFace_mem_pairCorner (ht h), ?_⟩⟩
  · exact flipFace_flipFace (pairCorner_fst h.1) ▸ h.2.2
  · exact (flipFace_flipFace (pairCorner_fst (ht h))).symm ▸ h

/-- **The sides with the left short edge go to those with the right one.** -/
theorem flipFaces_cornerLeft : flipFaces cornerLeft = cornerRight := by
  refine SetLike.ext fun G ↦ ?_
  have key : ∀ h : G ∈ pairCorner, flipFace G ∈ cornerLeft ↔ G ∈ cornerRight := fun h ↦ by
    have e := fun (a a' : Finset (Fin 4)) (ha : a ⊆ {1, 2, 3}) (e : a.image flipVertex = a') b ↦
      flipFace_mem_avoiding (pairCorner_fst h) ha e b
    exact ⟨fun ⟨⟨⟨_, h₁⟩, h₂⟩, h₃⟩ ↦ ⟨⟨⟨h, (e _ _ (by decide) (by decide) _).1 h₁⟩,
        (e _ _ (by decide) (by decide) _).1 h₂⟩, (e _ _ (by decide) (by decide) _).1 h₃⟩,
      fun ⟨⟨⟨_, h₁⟩, h₂⟩, h₃⟩ ↦ ⟨⟨⟨flipFace_mem_pairCorner h,
        (e _ _ (by decide) (by decide) _).2 h₁⟩, (e _ _ (by decide) (by decide) _).2 h₂⟩,
        (e _ _ (by decide) (by decide) _).2 h₃⟩⟩
  exact ⟨fun h ↦ (key h.1).1 h.2,
    fun h ↦ ⟨cornerRight_le_pairCorner h, (key (cornerRight_le_pairCorner h)).2 h⟩⟩

/-- The sides with the right short edge go to those with the left one. -/
theorem flipFaces_cornerRight : flipFaces cornerRight = cornerLeft := by
  rw [← flipFaces_cornerLeft, flipFaces_flipFaces cornerLeft_le_pairCorner]

/-- The flipped part of the corner read backwards, as a map into the part. -/
def flipShapeMap (t : Faces pairIndex) :
    reverse 0 (shape (flipFaces t)).toDiagram ⟶ (shape t).toDiagram where
  app J :=
    { app := fun _ ↦ ↾fun z ↦ ⟨flipMap z.1,
        (congrArg (· ∈ t) (labelledFace_flipMap (J := J) z.1)).mpr z.2.2⟩
      naturality := fun _ _ _ ↦ rfl }
  naturality J J' a := by
    ext l z
    refine Subtype.ext ?_
    change cornerShiftIndex.op ≫ (revDirections 0).op.map (z.1 ≫ (revDirections 0).op.map a) =
      (cornerShiftIndex.op ≫ (revDirections 0).op.map z.1) ≫ a
    rw [Functor.map_comp, revOp_map_revOp_map]
    exact (Category.assoc _ _ _).symm

/-- For a part of the corner the exchange is invertible. -/
theorem isIso_flipShapeMap {t : Faces pairIndex} (ht : t ≤ pairCorner) :
    IsIso (flipShapeMap t) := by
  have : ∀ J, IsIso ((flipShapeMap t).app J) := fun J ↦ by
    refine ⟨{ app := fun _ ↦ ↾fun z ↦ ⟨flipMap z.1,
        (congrArg (· ∈ flipFaces t) (labelledFace_flipMap (J := J) z.1)).mpr
          ((flipFaces_flipFaces ht).symm ▸ z.2 : _ ∈ flipFaces (flipFaces t)).2⟩
              naturality := fun _ _ _ ↦ rfl }, ?_, ?_⟩
    · exact SSet.hom_ext fun _ ↦ ConcreteCategory.hom_ext _ _ fun z ↦
        Subtype.ext (flipMap_flipMap z.2.1)
    · exact SSet.hom_ext fun _ ↦ ConcreteCategory.hom_ext _ _ fun z ↦
        Subtype.ext (flipMap_flipMap (ht z.2))
  exact NatIso.isIso_of_isIso_app _

variable (Y : Local.Diagram 2)

/-- **Maps out of part of the corner, read backwards.** -/
def cornerMirror (t : Faces pairIndex) :
    mapSpace (shape t).toDiagram Y ⟶ mapSpace (shape (flipFaces t)).toDiagram (reverse 0 Y) :=
  mapSpace.precomp (flipShapeMap t) Y ≫
    (mapSpace.adjointIso ((revOpAdjunction 0).whiskerLeft SSet.{0})
      (shape (flipFaces t)).toDiagram Y).inv

/-- Reading a part of the corner backwards is an isomorphism. -/
theorem isIso_cornerMirror {t : Faces pairIndex} (ht : t ≤ pairCorner) :
    IsIso (cornerMirror Y t) := by
  have := isIso_flipShapeMap ht
  have : IsIso (mapSpace.precomp (flipShapeMap t) Y) :=
    ⟨mapSpace.precomp (inv (flipShapeMap t)) Y,
      by rw [← Canon.mapSpace.precomp_comp, IsIso.inv_hom_id, Canon.mapSpace.precomp_id],
      by rw [← Canon.mapSpace.precomp_comp, IsIso.hom_inv_id, Canon.mapSpace.precomp_id]⟩
  exact IsIso.comp_isIso

/-- **Reading the corner backwards commutes with restriction.** -/
theorem precomp_cornerMirror {s t : Faces pairIndex} (h : s ≤ t) :
    mapSpace.precomp (shapeMap h) Y ≫ cornerMirror Y s =
      cornerMirror Y t ≫ mapSpace.precomp (shapeMap (flipFaces_mono h)) (reverse 0 Y) := by
  simp only [cornerMirror, Category.assoc]
  rw [adjointIso_inv_precomp, ← Category.assoc, ← Category.assoc,
    ← Canon.mapSpace.precomp_comp, ← Canon.mapSpace.precomp_comp]
  rfl

/-- **The values of a mirrored map** are those at the flipped faces. -/
theorem faceValue_cornerMirror {t : Faces pairIndex} (y : (mapSpace (shape t).toDiagram Y) _⦋0⦌)
    {J : (Fin 2 → SimplexCategory)ᵒᵖ} (f : op pairIndex ⟶ J) (h : labelledFace f ∈ flipFaces t) :
    faceValue ((cornerMirror Y t).app (op ⦋0⦌) y) f h =
      faceValue y (flipMap f) ((congrArg (· ∈ t) (labelledFace_flipMap f)).mpr h.2) :=
  adjointIso_inv_app_app 0 Y (W := (shape (flipFaces t)).toDiagram)
    ((mapSpace.precomp (flipShapeMap t) Y).app (op ⦋0⦌) y) (J := J) (l := op ⦋0⦌)
    (⟨f, h⟩ : ((shape (flipFaces t)).toDiagram.obj J).obj (op ⦋0⦌))
    (mapSpace.idSimplex (op ⦋0⦌))

end TangleGeneral.Values
