import Canon.TangleGeneral.Values.Proofs.Exports.Classes
import Canon.TangleGeneral.Values.Proofs.Forced.Members
import Canon.TangleGeneral.Values.Proofs.Model

/-!
# Families of births put the old data in the chosen components

Let configurations and mirrored configurations over a cube map in families to a diagram, so that
their members, read in the plane of the last two directions, are births and mirrored births with
one corner.  Then every map from this diagram to a target puts the old data of every member in the
chosen components: those with a unit in the plane.  This is the forcing hypothesis for the
generators of the tangles.

## Main results

* `TangleGeneral.Values.cubeReading_member_postcomp`: members are read naturally in the target.
* `TangleGeneral.Values.mem_pointClasses_of_births`: **every map is forced.**
* `TangleGeneral.Values.mem_pointClasses_of_births_replacement`: at the cobar construction of a
  target.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat HigherCat.Bridge
open CobordismLow.Local (pairRegion pairIndex)
open CobordismGeneral.Generation (cubePairIndex cubeFaces cubeOld cubeRegion)
open CobordismLow.DimensionTwo.DualPart (IsAdjointable)
open CobordismGeneral.Values (mirrorRegion)
open TangleGeneral.Local (classesOver pointClasses)
open Canon (mapSpace)

noncomputable section

namespace TangleGeneral.Values

section Member

variable {J : Type} [SmallCategory J] {X Z Z' : J ⥤ SSet.{0}} {L : SSet.{0}}

/-- The tensor correspondence is natural in the target. -/
theorem tensorEquiv_postcomp (g : Z ⟶ Z') {C : SSet.{0}}
    (ψ : C ⟶ mapSpace (X ⋙ tensorRight L) Z) :
    mapSpace.tensorEquiv X Z' L C (ψ ≫ mapSpace.postcomp (X ⋙ tensorRight L) g) =
      mapSpace.tensorEquiv X Z L C ψ ≫ mapSpace.postcomp X g := by
  refine Canon.mapSpace.homEquiv.injective (NatTrans.ext (funext fun x ↦ ?_))
  rw [Canon.mapSpace.homEquiv_tensorEquiv]
  change (α_ (X.obj x) L C).inv ≫ (Canon.mapSpace.homEquiv ψ).app x ≫ g.app x =
    (Canon.mapSpace.homEquiv (mapSpace.tensorEquiv X Z L C ψ)).app x ≫ g.app x
  rw [Canon.mapSpace.homEquiv_tensorEquiv, Category.assoc]

/-- The members of a family of maps are natural in the target. -/
theorem member_postcomp (g : Z ⟶ Z') :
    L ◁ mapSpace.postcomp (X ⋙ tensorRight L) g ≫ Local.member X Z' L =
      Local.member X Z L ≫ mapSpace.postcomp X g := by
  rw [← Local.tensorEquiv_eq_member, Local.member, ← tensorEquiv_postcomp, Category.id_comp]

/-- A commuting square of maps out of products, at a vertex. -/
theorem app_of_whiskerLeft_comp {A B B' P P' : SSet.{0}} {f : B ⟶ B'} {m : A ⊗ B ⟶ P}
    {m' : A ⊗ B' ⟶ P'} {q : P ⟶ P'} (h : A ◁ f ≫ m' = m ≫ q) (a : A _⦋0⦌) (b : B _⦋0⦌) :
    m'.app (op ⦋0⦌) (a, f.app (op ⦋0⦌) b) = q.app (op ⦋0⦌) (m.app (op ⦋0⦌) (a, b)) := by
  let z : (A ⊗ B : SSet.{0}) _⦋0⦌ := (a, b)
  have h' := ConcreteCategory.congr_hom (NatTrans.congr_app h (op ⦋0⦌)) z
  rw [NatTrans.comp_app_apply, NatTrans.comp_app_apply] at h'
  exact h' 

/-- The members of a point followed by a map of targets. -/
theorem member_app_postcomp (x : (mapSpace (X ⋙ tensorRight L) Z) _⦋0⦌) (g : Z ⟶ Z')
    (a : L _⦋0⦌) :
    (Local.member X Z' L).app (op ⦋0⦌)
        (a, (mapSpace.postcomp (X ⋙ tensorRight L) g).app (op ⦋0⦌) x) =
      (mapSpace.postcomp X g).app (op ⦋0⦌) ((Local.member X Z L).app (op ⦋0⦌) (a, x)) :=
  app_of_whiskerLeft_comp (member_postcomp g) a x

end Member

variable {j : ℕ} {Y Z : Local.Diagram (j + 2)}

/-- Reading in the plane is natural in the target. -/
theorem cubeReading_postcomp {s : Faces pairIndex} {S : Faces (cubePairIndex j)}
    (h : cubeFaces j s ≤ S) (g : Y ⟶ Z) :
    mapSpace.postcomp (shape S).toDiagram g ≫ cubeReading j h Z =
      cubeReading j h Y ≫
        mapSpace.postcomp (shape s).toDiagram (Functor.whiskerLeft (planeIndex j).op g) := by
  simp only [cubeReading, cubeShapeMaps, Category.assoc, ← cubeMaps_postcomp]
  rfl

/-- **Members are read naturally in the target.** -/
theorem cubeReading_member_postcomp {s : Faces pairIndex} {S : Faces (cubePairIndex j)}
    (h : cubeFaces j s ≤ S) {L : SSet.{0}} (a : L _⦋0⦌)
    (W : (shape S).toDiagram ⋙ tensorRight L ⟶ Y) (φ : Y ⟶ Z)
    {w : (shape s).toDiagram ⟶ plane j Y}
    (hw : mapSpace.ofHom w = (cubeReading j h Y).app (op ⦋0⦌)
      ((Local.member _ Y L).app (op ⦋0⦌) (a, mapSpace.ofHom W))) :
    (cubeReading j h Z).app (op ⦋0⦌)
        ((Local.member _ Z L).app (op ⦋0⦌) (a, (mapSpace.precomp W Z).app _ (mapSpace.ofHom φ))) =
      mapSpace.ofHom (w ≫ Functor.whiskerLeft (planeIndex j).op φ) := by
  have e : (Local.member (shape S).toDiagram Z L).app (op ⦋0⦌)
        (a, (mapSpace.precomp W Z).app _ (mapSpace.ofHom φ)) =
      (mapSpace.postcomp (shape S).toDiagram φ).app (op ⦋0⦌)
        ((Local.member (shape S).toDiagram Y L).app (op ⦋0⦌) (a, mapSpace.ofHom W)) := by
    rw [Canon.mapSpace.precomp_ofHom, ← Canon.mapSpace.postcomp_ofHom W φ]
    exact member_app_postcomp (mapSpace.ofHom W) φ a
  rw [e, ← NatTrans.comp_app_apply, cubeReading_postcomp h φ, NatTrans.comp_app_apply, ← hw,
    Canon.mapSpace.postcomp_ofHom]

/-- **Every map puts the old data of births in the chosen components.**  The members of the
families are, in the plane, births and mirrored births with one corner up to paths. -/
theorem mem_pointClasses_of_births (hY : IsPlane (plane j Z))
    (hadj : ∀ q : levelPoint (NUpleSimplicialSpace.cells 1 (plane j Z)) 1,
      IsAdjointable (NUpleSimplicialSpace.cells 1 (plane j Z)) q)
    (hle : cubeOld j ≤ cubeRegion j) {S : SSet.{0}} {X : Local.Diagram (j + 2)}
    {u : (shape (cubeOld j)).toDiagram ⋙ tensorRight S ⟶ X} {t : X ⟶ Y}
    {W : (shape (cubeRegion j)).toDiagram ⋙ tensorRight S ⟶ Y}
    {W' : (shape (cubeFaces j mirrorRegion)).toDiagram ⋙ tensorRight S ⟶ Y}
    (hu : Functor.whiskerRight (shapeMap hle) (tensorRight S) ≫ W = u ≫ t)
    (hbirths : ∀ a : S _⦋0⦌, ∃ (w : (shape pairRegion).toDiagram ⟶ plane j Y)
      (w' : (shape mirrorRegion).toDiagram ⟶ plane j Y),
      mapSpace.ofHom w = (cubeReading j (s := pairRegion) (S := cubeRegion j) le_rfl Y).app _
          ((Local.member _ Y S).app (op ⦋0⦌) (a, mapSpace.ofHom W)) ∧
        mapSpace.ofHom w' = (cubeReading j (S := cubeFaces j mirrorRegion) le_rfl Y).app _
          ((Local.member _ Y S).app (op ⦋0⦌) (a, mapSpace.ofHom W')) ∧
        IsBirth w ∧ IsMirroredBirth w' ∧
          SSet.π₀.mk (mapSpace.ofHom (shiftedCorner ≫ w')) =
            SSet.π₀.mk (regionCorner (mapSpace.ofHom w)))
    (y : (mapSpace Y Z) _⦋0⦌) :
    SSet.π₀.mk y ∈ classesOver Z (u ≫ t) (pointClasses Z (cubeUnitClasses hY) S) := by
  obtain ⟨φ, rfl⟩ := Canon.mapSpace.ofHom_surjective y
  rw [← hu, Local.classesOver_comp, Local.classesOver_whiskerRight_pointClasses,
    Local.mk_mem_classesOver, Local.mk_mem_pointClasses]
  intro a
  obtain ⟨w, w', hw, hw', h, h', e⟩ := hbirths a
  have hf := (forced_of_births (Functor.whiskerLeft (planeIndex j).op φ) hY hadj h h' e).1
  rw [Local.mk_mem_classesOver, mk_mem_cubeUnitClasses_iff, ← NatTrans.comp_app_apply,
    ← cubeReading_precomp (CobordismLow.Local.pairOld_le_long.trans CobordismLow.Local.pairLong_le)
      hle (h' := (le_rfl : cubeFaces j pairRegion ≤ cubeRegion j))]
  exact (congrArg (IsUnitData hY) (congrArg
    ((mapSpace.precomp (shapeMap (CobordismLow.Local.pairOld_le_long.trans
      CobordismLow.Local.pairLong_le)) (plane j Z)).app (op ⦋0⦌))
    (cubeReading_member_postcomp (S := cubeRegion j) le_rfl a W φ hw))).mpr
      (mk_mem_unitClasses_iff.1 hf)

/-- **At the cobar construction of a target every map puts births in the chosen components.** -/
theorem mem_pointClasses_of_births_replacement {k : ℕ} {C : Local.Diagram (j + 2)}
    (hC : IsTangleTarget k C) (hk : k ≤ j + 1) (hle : cubeOld j ≤ cubeRegion j) {S : SSet.{0}}
    {X : Local.Diagram (j + 2)}
    {u : (shape (cubeOld j)).toDiagram ⋙ tensorRight S ⟶ X} {t : X ⟶ Y}
    {W : (shape (cubeRegion j)).toDiagram ⋙ tensorRight S ⟶ Y}
    {W' : (shape (cubeFaces j mirrorRegion)).toDiagram ⋙ tensorRight S ⟶ Y}
    (hu : Functor.whiskerRight (shapeMap hle) (tensorRight S) ≫ W = u ≫ t)
    (hbirths : ∀ a : S _⦋0⦌, ∃ (w : (shape pairRegion).toDiagram ⟶ plane j Y)
      (w' : (shape mirrorRegion).toDiagram ⟶ plane j Y),
      mapSpace.ofHom w = (cubeReading j (s := pairRegion) (S := cubeRegion j) le_rfl Y).app _
          ((Local.member _ Y S).app (op ⦋0⦌) (a, mapSpace.ofHom W)) ∧
        mapSpace.ofHom w' = (cubeReading j (S := cubeFaces j mirrorRegion) le_rfl Y).app _
          ((Local.member _ Y S).app (op ⦋0⦌) (a, mapSpace.ofHom W')) ∧
        IsBirth w ∧ IsMirroredBirth w' ∧
          SSet.π₀.mk (mapSpace.ofHom (shiftedCorner ≫ w')) =
            SSet.π₀.mk (regionCorner (mapSpace.ofHom w)))
    (y : (mapSpace Y (Canon.InjectiveReplacement.obj C)) _⦋0⦌) :
    SSet.π₀.mk y ∈ classesOver (Canon.InjectiveReplacement.obj C) (u ≫ t)
      (pointClasses _ (cubeUnitClasses (plane_replacement hC hk).1) S) :=
  mem_pointClasses_of_births (plane_replacement hC hk).1 (plane_replacement hC hk).2 hle hu hbirths
    y

end TangleGeneral.Values
