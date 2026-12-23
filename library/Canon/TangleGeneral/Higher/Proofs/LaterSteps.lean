import Canon.TangleGeneral.Assembly.Proofs.Filtration
import Canon.TangleGeneral.Values.Proofs.Exchange.OldData
import Canon.TangleGeneral.Values.Proofs.Exports.Births
import Canon.TangleGeneral.Values.Proofs.Exports.Pair

/-!
# Steps of pairs in a target

A step attaches cancelling pairs over a cube with parameters.  If every map into a target puts
the members of these pairs at one parameter in each component in the chosen components, maps into
the target are not changed by the step.  The members of an exchange are such: their regular boxes
degenerate and their corner is joined to one which every map makes a universal cap.  At the first
step of pairs only the maps over chosen components extend, and the births put every map over
them.

## Main definitions

* `TangleGeneral.Higher.IsExchangeMember`: the old data of an exchange, seen from a target.

## Main results

* `TangleGeneral.Higher.IsExchangeMember.classesOver_eq_univ`: **the members of exchanges are
  forced.**
* `TangleGeneral.Higher.extendsOver_of_pairs`, `TangleGeneral.Higher.mem_classesOver_of_births`:
  **the first step of pairs.**
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat
open CobordismLow.Local (pairIndex pairOld pairRegion)
open CobordismGeneral.Generation (cubePairIndex cubeOld cubeLong cubeRegion cubeFaces
  cubeOld_le_long cubeLong_le)
open CobordismGeneral.Values (consIndex mirrorRegion)
open CobordismLow.DimensionTwo.DualPart (pairFace_mem pairFace_mem_old)
open TangleGeneral.Local (classesOver pointClasses)
open TangleGeneral.Values (shape shapeMap plane planeIndex solid solidIndex edgePlane IsPlane
  IsSolid cubeReading cubeUnitClasses cubeFaces_pairOld_le IsDegenerateBox IsBirth IsMirroredBirth
  shiftedCorner regionCorner)
open Canon (mapSpace)

noncomputable section

namespace TangleGeneral.Higher

section Members

variable {J : Type} [SmallCategory J] {O X Z : J ⥤ SSet.{0}} {S : SSet.{0}}

/-- The members at joined parameters are in one component. -/
theorem π₀_mk_member_eq {a a' : S _⦋0⦌} (e : SSet.π₀.mk a = SSet.π₀.mk a')
    (y : (mapSpace (O ⋙ tensorRight S) Z) _⦋0⦌) :
    SSet.π₀.mk ((Local.member O Z S).app (op ⦋0⦌) (a, y)) =
      SSet.π₀.mk ((Local.member O Z S).app (op ⦋0⦌) (a', y)) := by
  have hc : ∀ b : S _⦋0⦌,
      (CartesianMonoidalCategory.lift (𝟙 S) (SSet.const y) ≫ Local.member O Z S).app (op ⦋0⦌) b =
        (Local.member O Z S).app (op ⦋0⦌) (b, y) := fun b ↦ by
    rw [NatTrans.comp_app_apply]
    refine congrArg _ (Prod.ext rfl ?_)
    change (mapSpace (O ⋙ tensorRight S) Z).map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op y = y
    rw [show SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 _ from by ext i; fin_cases i; rfl,
      op_id, Functor.map_id_apply]
  have h := congrArg
    (SSet.mapπ₀ (CartesianMonoidalCategory.lift (𝟙 S) (SSet.const y) ≫ Local.member O Z S)) e
  rwa [SSet.mapπ₀_mk, SSet.mapπ₀_mk, hc, hc] at h

/-- A family is over chosen components under every map as soon as one member in each component
is. -/
theorem mem_pointClasses_of_members {T : Set (SSet.π₀ (mapSpace O Z))}
    (w : O ⋙ tensorRight S ⟶ X)
    (h : ∀ a : S _⦋0⦌, ∃ (a' : S _⦋0⦌) (u : O ⟶ X), SSet.π₀.mk a' = SSet.π₀.mk a ∧
      mapSpace.ofHom u = (Local.member O X S).app (op ⦋0⦌) (a', mapSpace.ofHom w) ∧
      classesOver Z u T = Set.univ)
    (y : (mapSpace X Z) _⦋0⦌) :
    SSet.π₀.mk y ∈ classesOver Z w (pointClasses Z T S) := by
  obtain ⟨φ, rfl⟩ := Canon.mapSpace.ofHom_surjective y
  rw [Local.mk_mem_classesOver, Local.mk_mem_pointClasses]
  intro a
  obtain ⟨a', u, e, hu, hT⟩ := h a
  have hφ := Set.eq_univ_iff_forall.1 hT (SSet.π₀.mk (mapSpace.ofHom φ))
  rw [Local.mk_mem_classesOver, Canon.mapSpace.precomp_ofHom,
    ← Canon.mapSpace.postcomp_ofHom u φ, hu, ← Values.member_app_postcomp,
    Canon.mapSpace.postcomp_ofHom, ← Canon.mapSpace.precomp_ofHom] at hφ
  rwa [← π₀_mk_member_eq e]

end Members

variable {j k : ℕ} {C : Local.Diagram (j + 2)}

/-- **The first step of pairs**: maps over chosen components which lie over unit data extend. -/
theorem extendsOver_of_pairs (hC : IsTangleTarget k C) (hk : k ≤ j + 1)
    {S : SSet.{0}} {X X' : Local.Diagram (j + 2)}
    {w : (shape (cubeOld j)).toDiagram ⋙ tensorRight S ⟶ X} {inc : X ⟶ X'} [Mono inc]
    (h : Local.IsPairAttached w
      (Functor.whiskerRight (shapeMap (cubeOld_le_long j)) (tensorRight S))
      (Functor.whiskerRight (shapeMap (cubeLong_le j)) (tensorRight S)) inc)
    {U : Set (SSet.π₀ (mapSpace X (Canon.InjectiveReplacement.obj C)))}
    (hU : U ⊆ classesOver _ w (pointClasses _
      (cubeUnitClasses (Values.plane_replacement hC hk).1) S)) :
    Local.ExtendsOver (Canon.InjectiveReplacement.obj C) U inc := by
  have := Local.mono_whiskerRight (shapeMap (cubeLong_le j)) S
  exact h.extendsOver_family
    (Local.isTarget_replacement hC.isNFoldSegal.1 fun d ↦ hC.kanComplex d.unop)
    (Values.extendsOver_cubePair
      (Canon.InjectiveReplacement.isInjectivelyFibrant fun K ↦ hC.kanComplex K.unop)
      hC.replacement.isNFoldSegal (hC.replacement.satisfiesCSS _ hk)) hU

/-- **Every map out of the first step of pairs is forced**, when this step contains births at
every parameter and unit data on the first family lie over the chosen components. -/
theorem mem_classesOver_of_births (hC : IsTangleTarget k C) (hk : k ≤ j + 1)
    (hle : cubeOld j ≤ cubeRegion j) {S : SSet.{0}} {X Y : Local.Diagram (j + 2)}
    {u : (shape (cubeOld j)).toDiagram ⋙ tensorRight S ⟶ X} {inc : X ⟶ Y}
    {W : (shape (cubeRegion j)).toDiagram ⋙ tensorRight S ⟶ Y}
    {W' : (shape (cubeFaces j mirrorRegion)).toDiagram ⋙ tensorRight S ⟶ Y}
    (hu : Functor.whiskerRight (shapeMap hle) (tensorRight S) ≫ W = u ≫ inc)
    (hbirths : ∀ a : S _⦋0⦌, ∃ (w : (shape pairRegion).toDiagram ⟶ plane j Y)
      (w' : (shape mirrorRegion).toDiagram ⟶ plane j Y),
      mapSpace.ofHom w = (cubeReading j (s := pairRegion) (S := cubeRegion j) le_rfl Y).app _
          ((Local.member _ Y S).app (op ⦋0⦌) (a, mapSpace.ofHom W)) ∧
        mapSpace.ofHom w' = (cubeReading j (S := cubeFaces j mirrorRegion) le_rfl Y).app _
          ((Local.member _ Y S).app (op ⦋0⦌) (a, mapSpace.ofHom W')) ∧
        IsBirth w ∧ IsMirroredBirth w' ∧
          SSet.π₀.mk (mapSpace.ofHom (shiftedCorner ≫ w')) =
            SSet.π₀.mk (regionCorner (mapSpace.ofHom w)))
    {U : Set (SSet.π₀ (mapSpace X (Canon.InjectiveReplacement.obj C)))}
    (hU : classesOver _ u (pointClasses _
      (cubeUnitClasses (Values.plane_replacement hC hk).1) S) ⊆ U)
    (y : (mapSpace Y (Canon.InjectiveReplacement.obj C)) _⦋0⦌) :
    SSet.π₀.mk y ∈ classesOver (Canon.InjectiveReplacement.obj C) inc U := by
  have hy := Values.mem_pointClasses_of_births_replacement hC hk hle hu hbirths y
  rw [Local.classesOver_comp] at hy
  exact Set.preimage_mono hU hy

section Exchange

variable {j k : ℕ} {X Z : Local.Diagram (j + 3)}

/-- **The old data of an exchange**, seen from a target: in the plane of the last two directions
the regular boxes degenerate, and the corner is joined to one which every map to the target makes
a universal cap of the edge plane of the solid of the last three directions. -/
def IsExchangeMember (hZ : IsSolid (solid j Z))
    (u : (shape (cubeOld (j + 1))).toDiagram ⟶ X) : Prop :=
  ∃ (w : (shape pairOld).toDiagram ⟶ plane (j + 1) X)
    (c : (shape CobordismLow.Local.pairCorner).toDiagram ⟶ edgePlane (solid j X)),
    mapSpace.ofHom w = (cubeReading (j + 1) (cubeFaces_pairOld_le _) X).app (op ⦋0⦌)
      (mapSpace.ofHom u) ∧
    IsDegenerateBox w (SimplexCategory.mkOfLe (n := 3) 0 1 (by decide))
      (SimplexCategory.δ (2 : Fin 3))
      (pairFace_mem_old (pairFace_mem (by decide) (by decide)) (by decide) (by decide)
        (by decide)) ∧
    IsDegenerateBox w (SimplexCategory.mkOfLe (n := 3) 2 3 (by decide))
      (SimplexCategory.δ (0 : Fin 3))
      (pairFace_mem_old (pairFace_mem (by decide) (by decide)) (by decide) (by decide)
        (by decide)) ∧
    SSet.π₀.mk (mapSpace.ofHom (c ≫ eqToHom (Values.edgePlane_solid j X))) =
      SSet.π₀.mk (mapSpace.ofHom (shapeMap CobordismLow.Local.pairCorner_le_old ≫ w)) ∧
    ∀ φ : X ⟶ Z, SSet.π₀.mk (mapSpace.ofHom (c ≫
      Functor.whiskerLeft (consIndex (.mk 1) 2 ⋙ solidIndex j).op φ)) ∈
        Values.capClasses hZ.isPlane_edgePlane

/-- Every map puts the old data of an exchange in the chosen components. -/
theorem IsExchangeMember.classesOver_eq_univ {hZ : IsSolid (solid j Z)}
    {u : (shape (cubeOld (j + 1))).toDiagram ⟶ X} (hu : IsExchangeMember hZ u)
    (hY : IsPlane (plane (j + 1) Z)) :
    classesOver Z u (cubeUnitClasses hY) = Set.univ := by
  obtain ⟨w, c, hw, hleft, hright, hc, hcap⟩ := hu
  exact Values.classesOver_cubeUnitClasses_eq_univ_of_solid hY hZ hw hleft hright hc hcap

end Exchange

end TangleGeneral.Higher
