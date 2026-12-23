import Canon.CobordismGeneral.Values.Proofs.Reverse.Target
import Canon.Other.Proofs.Lemmas.HigherCategory.MappingSpace.Adjoint
import Canon.TangleGeneral.Values.Proofs.Shape
import Mathlib.CategoryTheory.Adjunction.Whiskering

/-!
# Shapes with one direction read backwards

A minimum lies in two births, one on each side.  Reading one direction backwards carries the shape
of one to the shape of the other: a set of faces to its reflection, and maps out of the reflected
shape into a diagram to maps out of the shape into the diagram read backwards.

## Main definitions

* `TangleGeneral.Values.reverse i Y`: a diagram with the direction `i` read backwards.
* `TangleGeneral.Values.reflectFace`, `reflectFaces`: reflected faces and sets of faces.
* `TangleGeneral.Values.reflectShape`: the reflected shape is the shape read backwards.
* `TangleGeneral.Values.reflectReading`: maps out of a reflected shape, read backwards.

## Main results

* `TangleGeneral.Values.precomp_reflectReading`: reading backwards commutes with restriction.
-/

open CategoryTheory Simplicial Opposite
open Canon (mapSpace)
open CobordismGeneral.Values (revDirections revMap revMap_self revMap_of_ne)

noncomputable section

namespace TangleGeneral.Values

variable {N : ℕ} (i : Fin N)

/-- A diagram with the direction `i` read backwards. -/
abbrev reverse (Y : Local.Diagram N) : Local.Diagram N :=
  (revDirections i).op ⋙ Y

/-- Reading a direction backwards twice leaves the maps of multi-indices unchanged. -/
theorem revOp_map_revOp_map {J J' : (Fin N → SimplexCategory)ᵒᵖ} (f : J ⟶ J') :
    (revDirections i).op.map ((revDirections i).op.map f) = f := by
  refine Quiver.Hom.unop_inj (funext fun j ↦ ?_)
  change revMap i (revMap i f.unop) j = _
  rcases eq_or_ne j i with rfl | h
  · simp; rfl
  · simp [revMap_of_ne i _ h]; rfl

/-- Reading a direction backwards is its own inverse. -/
def revOpInvolution : (revDirections i).op ⋙ (revDirections i).op ≅
    𝟭 (Fin N → SimplexCategory)ᵒᵖ :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _) fun f ↦
    (Category.comp_id _).trans ((revOp_map_revOp_map i f).trans (Category.id_comp f).symm)

/-- Reading a direction backwards is adjoint to itself, by identities. -/
def revOpAdjunction : (revDirections i).op ⊣ (revDirections i).op where
  unit := (revOpInvolution i).inv
  counit := (revOpInvolution i).hom
  left_triangle_components _ :=
    (Category.comp_id _).trans ((revDirections i).op.map_id _)
  right_triangle_components _ :=
    (Category.id_comp _).trans ((revDirections i).op.map_id _)

/-- A fibrant diagram read backwards is fibrant. -/
theorem isInjectivelyFibrant_reverse {Y : Local.Diagram N} (hY : Canon.IsInjectivelyFibrant Y) :
    Canon.IsInjectivelyFibrant (reverse i Y) :=
  Canon.IsInjectivelyFibrant.of_adjunction ((revOpAdjunction i).whiskerLeft SSet.{0}) hY

variable {K : Fin N → SimplexCategory}

/-- A face with its vertices in the direction `i` reflected. -/
def reflectFace (G : CobordismLow.Local.Face 1 K) : CobordismLow.Local.Face 1 K :=
  (Function.update G.1 i ((G.1 i).image Fin.rev), G.2)

/-- Reflecting twice gives back the face. -/
theorem reflectFace_reflectFace (G : CobordismLow.Local.Face 1 K) :
    reflectFace i (reflectFace i G) = G := by
  refine Prod.ext (funext fun j ↦ ?_) rfl
  rcases eq_or_ne j i with rfl | h
  · simp [reflectFace, Finset.image_image, Fin.rev_rev, Function.comp_def]
  · simp [reflectFace, h]

/-- Reflection keeps the inclusions of faces. -/
theorem reflectFace_le {G G' : CobordismLow.Local.Face 1 K} (h : G ≤ G') :
    reflectFace i G ≤ reflectFace i G' := by
  refine ⟨fun j ↦ ?_, h.2⟩
  rcases eq_or_ne j i with rfl | hj
  · simpa [reflectFace] using Finset.image_subset_image (h.1 j)
  · simpa [reflectFace, hj] using h.1 j

/-- The reflection of a set of faces. -/
def reflectFaces (s : Faces K) : Faces K where
  carrier := {G | reflectFace i G ∈ s}
  lower' _ _ hle h := s.lower (reflectFace_le i hle) h

/-- A face lies in a reflected set when its reflection lies in the set. -/
theorem mem_reflectFaces {s : Faces K} {G : CobordismLow.Local.Face 1 K} :
    G ∈ reflectFaces i s ↔ reflectFace i G ∈ s :=
  Iff.rfl

/-- Reflection keeps the inclusions of sets of faces. -/
theorem reflectFaces_mono {s t : Faces K} (h : s ≤ t) : reflectFaces i s ≤ reflectFaces i t :=
  fun _ hG ↦ h hG

/-- A map read backwards has the reflected face. -/
theorem labelledFace_revOp_map {J : (Fin N → SimplexCategory)ᵒᵖ} (f : op K ⟶ J) :
    labelledFace (J := J) ((revDirections i).op.map f) = reflectFace i (labelledFace f) := by
  refine Prod.ext (funext fun j ↦ ?_) rfl
  change Finset.univ.image (fun x ↦ (revMap i f.unop j).toOrderHom x) =
    Function.update (fun l ↦ Finset.univ.image fun x ↦ (f.unop l).toOrderHom x) i
      ((Finset.univ.image fun x ↦ (f.unop i).toOrderHom x).image Fin.rev) j
  rcases eq_or_ne j i with rfl | h
  · rw [Function.update_self, Finset.image_image, revMap_self]
    refine Finset.ext fun y ↦ ?_
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Function.comp_apply]
    exact ⟨fun ⟨x, hx⟩ ↦ ⟨x.rev, hx⟩, fun ⟨x, hx⟩ ↦ ⟨x.rev, by
      rw [← hx]
      change Fin.rev ((f.unop j).toOrderHom x.rev.rev) = _
      rw [Fin.rev_rev]⟩⟩
  · rw [Function.update_of_ne h, revMap_of_ne i _ h]

/-- The shape read backwards, as a map into the reflected shape. -/
def reflectShapeMap (s : Faces K) :
    reverse i (shape s).toDiagram ⟶ (shape (reflectFaces i s)).toDiagram where
  app J :=
    { app := fun _ ↦ ↾fun z ↦ ⟨(revDirections i).op.map z.1, by
        refine (congrArg (· ∈ s) ?_).mpr z.2
        exact (congrArg (reflectFace i) (labelledFace_revOp_map i (J := J) z.1)).trans
          (reflectFace_reflectFace i _)⟩
      naturality := fun _ _ _ ↦ rfl }
  naturality J J' a := by
    ext l z
    refine Subtype.ext ?_
    change (revDirections i).op.map (z.1 ≫ (revDirections i).op.map a) =
      (revDirections i).op.map z.1 ≫ a
    rw [Functor.map_comp, revOp_map_revOp_map]
    rfl

/-- The reflected shape is the shape read backwards. -/
theorem isIso_reflectShapeMap (s : Faces K) : IsIso (reflectShapeMap i s) := by
  have : ∀ J, IsIso ((reflectShapeMap i s).app J) := fun J ↦ by
    refine ⟨{ app := fun _ ↦ ↾fun z ↦ ⟨(revDirections i).op.map z.1, by
        exact (congrArg (· ∈ s) (labelledFace_revOp_map i (J := J) z.1)).mpr z.2⟩
              naturality := fun _ _ _ ↦ rfl }, ?_, ?_⟩ <;>
      exact SSet.hom_ext fun _ ↦ ConcreteCategory.hom_ext _ _ fun z ↦
        Subtype.ext (revOp_map_revOp_map i z.1)
  exact NatIso.isIso_of_isIso_app _

/-- **The reflected shape is the shape read backwards.** -/
def reflectShape (s : Faces K) :
    reverse i (shape s).toDiagram ≅ (shape (reflectFaces i s)).toDiagram :=
  @asIso _ _ _ _ (reflectShapeMap i s) (isIso_reflectShapeMap i s)

/-- The identification commutes with the inclusions. -/
theorem reflectShape_hom_shapeMap {s t : Faces K} (h : s ≤ t) :
    Functor.whiskerLeft (revDirections i).op (shapeMap h) ≫ (reflectShape i t).hom =
      (reflectShape i s).hom ≫ shapeMap (reflectFaces_mono i h) :=
  rfl

variable (Y : Local.Diagram N)

/-- **Maps out of a reflected shape are maps out of the shape into the diagram read
backwards.** -/
def reflectReading (s : Faces K) :
    mapSpace (shape (reflectFaces i s)).toDiagram Y ⟶ mapSpace (shape s).toDiagram (reverse i Y) :=
  mapSpace.precomp (reflectShape i s).hom Y ≫
    (mapSpace.adjointIso ((revOpAdjunction i).whiskerLeft SSet.{0}) (shape s).toDiagram Y).inv

/-- Reading backwards is an isomorphism. -/
theorem isIso_reflectReading (s : Faces K) : IsIso (reflectReading i Y s) := by
  have : IsIso (mapSpace.precomp (reflectShape i s).hom Y) :=
    ⟨mapSpace.precomp (reflectShape i s).inv Y,
      by rw [← Canon.mapSpace.precomp_comp, Iso.inv_hom_id, Canon.mapSpace.precomp_id],
      by rw [← Canon.mapSpace.precomp_comp, Iso.hom_inv_id, Canon.mapSpace.precomp_id]⟩
  exact IsIso.comp_isIso

/-- The adjunction of a diagram read backwards commutes with restriction. -/
theorem adjointIso_inv_precomp {A B : Local.Diagram N} (α : A ⟶ B) :
    (mapSpace.adjointIso ((revOpAdjunction i).whiskerLeft SSet.{0}) B Y).inv ≫
        mapSpace.precomp α (reverse i Y) =
      mapSpace.precomp (Functor.whiskerLeft (revDirections i).op α) Y ≫
        (mapSpace.adjointIso ((revOpAdjunction i).whiskerLeft SSet.{0}) A Y).inv := by
  rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
  exact SSet.hom_ext fun _ ↦ ConcreteCategory.hom_ext _ _ fun φ ↦
    ((revOpAdjunction i).whiskerLeft SSet.{0}).homEquiv_naturality_left_symm _ φ

/-- A map read backwards by the adjunction has the values of the given one. -/
theorem adjointIso_inv_app_app {W : Local.Diagram N}
    (φ : (mapSpace ((revDirections i).op ⋙ W) Y) _⦋0⦌) {J : (Fin N → SimplexCategory)ᵒᵖ}
    {l : SimplexCategoryᵒᵖ} (x : (W.obj J).obj l) (u : (Δ[0] : SSet.{0}).obj l) :
    ((((mapSpace.adjointIso ((revOpAdjunction i).whiskerLeft SSet.{0}) W Y).inv.app (op ⦋0⦌)
      φ).app J).app l (x, u)) = (φ.app J).app l (x, u) :=
  congrArg (fun z ↦ (φ.app J).app l (z, u))
    (ConcreteCategory.congr_hom (NatTrans.congr_app (W.map_id J) l) x)

/-- **Reading backwards commutes with restriction.** -/
theorem precomp_reflectReading {s t : Faces K} (h : s ≤ t) :
    mapSpace.precomp (shapeMap (reflectFaces_mono i h)) Y ≫ reflectReading i Y s =
      reflectReading i Y t ≫ mapSpace.precomp (shapeMap h) (reverse i Y) := by
  simp only [reflectReading, Category.assoc]
  rw [adjointIso_inv_precomp, ← Category.assoc, ← Category.assoc, ← Canon.mapSpace.precomp_comp,
    ← Canon.mapSpace.precomp_comp, reflectShape_hom_shapeMap]

end TangleGeneral.Values
