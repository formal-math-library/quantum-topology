import Canon.CobordismGeneral.Generation.Proofs.Configuration.Cube
import Canon.Other.Proofs.Lemmas.HigherCategory.MappingSpace.Homotopy
import Canon.TangleGeneral.Values.Proofs.Cube
import Canon.TangleGeneral.Values.Proofs.Shape

/-!
# Shapes over a cube

An edge times the shape of a set of faces is the shape of the faces of the longer multi-index over
it.  So the shape of the faces of a cube over a set of faces of the last two directions is the cube
over its shape, and the maps out of it are the maps out of the small shape into the plane.

## Main definitions

* `TangleGeneral.Values.cubeShapeIso`: the cube over a shape.
* `TangleGeneral.Values.cubeShapeMaps`: maps out of it.

## Main results

* `TangleGeneral.Values.cubeShapeMaps_precomp`: restriction to smaller shapes agrees.
-/

open CategoryTheory Simplicial Opposite
open CobordismGeneral.Values (consIndex)
open CobordismGeneral.Generation (prefixIndex cubeFaces cubeFaces_mono)
open Canon (mapSpace)

noncomputable section

namespace TangleGeneral.Values

variable {N : ℕ} {K : Fin N → SimplexCategory}

/-- The faces of a multi-index with an edge in front over a set of faces of the multi-index. -/
def consFaces (s : Faces K) : Faces ((consIndex ⦋1⦌ N).obj K) where
  carrier := {G | ((fun i ↦ G.1 i.succ, G.2) : CobordismLow.Local.Face 1 K) ∈ s}
  lower' _ _ hle h := s.lower (Prod.le_def.2 ⟨fun i ↦ hle.1 i.succ, hle.2⟩) h

/-- More faces over more faces. -/
theorem consFaces_mono {s t : Faces K} (h : s ≤ t) : consFaces s ≤ consFaces t :=
  fun _ hG ↦ h hG

/-- The map out of the longer multi-index given by its first entry and its tail. -/
def consHom {d : (Fin (N + 1) → SimplexCategory)ᵒᵖ} (f : d.unop 0 ⟶ ⦋1⦌)
    (g : op K ⟶ (tailPart N).obj d) : op ((consIndex ⦋1⦌ N).obj K) ⟶ d :=
  Quiver.Hom.op (Fin.cases f fun i ↦ g.unop i : d.unop ⟶ (consIndex ⦋1⦌ N).obj K)

/-- An edge times a shape is the shape of the faces over it. -/
def consShapeIso (s : Faces K) :
    (spread ⦋1⦌ N).obj (shape s).toDiagram ≅ (shape (consFaces s)).toDiagram :=
  NatIso.ofComponents
    (fun d ↦ NatIso.ofComponents
      (fun _ ↦ Equiv.toIso
        { toFun := fun z ↦ ⟨consHom z.1 z.2.1, z.2.2⟩
          invFun := fun y ↦ ((y.1.unop 0 : d.unop 0 ⟶ ⦋1⦌),
            ⟨Quiver.Hom.op fun i ↦ y.1.unop i.succ, y.2⟩)
          left_inv := fun _ ↦ rfl
          right_inv := fun y ↦ Subtype.ext (Quiver.Hom.unop_inj (funext fun i ↦ by
            induction i using Fin.cases <;> rfl)) })
      fun _ ↦ rfl)
    fun a ↦ by
      ext l z
      refine Subtype.ext (Quiver.Hom.unop_inj (funext fun i ↦ ?_))
      induction i using Fin.cases <;> rfl

/-- The identification commutes with inclusions of shapes. -/
theorem consShapeIso_shapeMap {s t : Faces K} (h : s ≤ t) :
    (spread ⦋1⦌ N).map (shapeMap h) ≫ (consShapeIso t).hom =
      (consShapeIso s).hom ≫ shapeMap (consFaces_mono h) :=
  rfl

variable {p : Fin 2 → SimplexCategory}

/-- **The cube over a shape is the shape of the faces of the cube over it.** -/
def cubeShapeIso : (j : ℕ) → (s : Faces p) →
    ((cube j).obj (shape s).toDiagram ≅ (shape (cubeFaces j s)).toDiagram)
  | 0, _ => Iso.refl _
  | j + 1, s =>
    (spread ⦋1⦌ (j + 2)).mapIso (cubeShapeIso j s) ≪≫ consShapeIso (cubeFaces j s)

/-- The identification commutes with inclusions of shapes. -/
theorem cubeShapeIso_shapeMap : ∀ (j : ℕ) {s t : Faces p} (h : s ≤ t),
    (cube j).map (shapeMap h) ≫ (cubeShapeIso j t).hom =
      (cubeShapeIso j s).hom ≫ shapeMap (cubeFaces_mono j h)
  | 0, _, _, _ => rfl
  | j + 1, s, t, h => by
    change (spread ⦋1⦌ (j + 2)).map ((cube j).map (shapeMap h)) ≫
      (spread ⦋1⦌ (j + 2)).map (cubeShapeIso j t).hom ≫ _ = _
    rw [← Category.assoc, ← Functor.map_comp, cubeShapeIso_shapeMap j h, Functor.map_comp,
      Category.assoc]
    exact (congrArg ((spread ⦋1⦌ (j + 2)).map (cubeShapeIso j s).hom ≫ ·)
      (consShapeIso_shapeMap (cubeFaces_mono j h))).trans (Category.assoc _ _ _).symm

/-- **Maps out of the faces over a set are maps out of its shape into the plane.** -/
def cubeShapeMaps (j : ℕ) (s : Faces p) (C : Local.Diagram (j + 2)) :
    mapSpace (shape (cubeFaces j s)).toDiagram C ≅ mapSpace (shape s).toDiagram (plane j C) where
  hom := mapSpace.precomp (cubeShapeIso j s).hom C ≫ (cubeMaps j _ C).hom
  inv := (cubeMaps j _ C).inv ≫ mapSpace.precomp (cubeShapeIso j s).inv C
  hom_inv_id := by
    rw [Category.assoc, Iso.hom_inv_id_assoc, ← Canon.mapSpace.precomp_comp, Iso.inv_hom_id,
      Canon.mapSpace.precomp_id]
  inv_hom_id := by
    rw [Category.assoc, ← Category.assoc (mapSpace.precomp _ C), ← Canon.mapSpace.precomp_comp,
      Iso.hom_inv_id, Canon.mapSpace.precomp_id, Category.id_comp, Iso.inv_hom_id]

/-- Restriction to smaller shapes agrees. -/
theorem cubeShapeMaps_precomp (j : ℕ) {s t : Faces p} (h : s ≤ t) (C : Local.Diagram (j + 2)) :
    (cubeShapeMaps j t C).hom ≫ mapSpace.precomp (shapeMap h) (plane j C) =
      mapSpace.precomp (shapeMap (cubeFaces_mono j h)) C ≫ (cubeShapeMaps j s C).hom := by
  change (_ ≫ _) ≫ _ = _ ≫ _ ≫ _
  rw [Category.assoc, cubeMaps_precomp, ← Category.assoc, ← Canon.mapSpace.precomp_comp,
    cubeShapeIso_shapeMap, Canon.mapSpace.precomp_comp, Category.assoc]

end TangleGeneral.Values
