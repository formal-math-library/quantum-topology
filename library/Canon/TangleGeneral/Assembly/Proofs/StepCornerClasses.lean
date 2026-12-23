import Canon.TangleGeneral.Assembly.Proofs.StepValuesConfigurations
import Canon.TangleGeneral.Values.Proofs.Exports.Births
import Canon.TangleGeneral.Values.Proofs.ForcedUnits.AlignedBirths

/-!
# Unit data of pairs chosen by the caps in their corners

The old data of a pair with degenerate regular boxes have a unit exactly when their corner is a
universal cap.  So when the configurations with caps read the corners of the members of a family of
such data, the maps over its unit data are those whose configurations have universal caps there.

## Main results

* `TangleGeneral.classesOver_eq_sectionsThrough_of_members`: classes read member by member.
* `TangleGeneral.classesOver_unitClasses_of_corner`: **unit data are universal caps in the
  corners.**
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits HigherCat.Bridge
open HigherCat hiding cellIndex
open CobordismGeneral.Generation (cubeOld)
open CobordismLow.Local (pairCorner pairOld pairCorner_le_old)
open CobordismLow.DimensionTwo.DualPart (pairFace_mem pairFace_mem_old)
open Canon (mapSpace)
open TangleGeneral.Local (classesOver pointClasses insertAt)
open TangleGeneral.Glued (sectionSpace)
open TangleGeneral.DimensionOne (signedFamily lift_const_app)
open TangleGeneral.Values (shape shapeMap plane planeIndex cubeReading cubeUnitClasses capClasses
  cubeFaces_pairOld_le IsPlane IsDegenerateBox)

noncomputable section

namespace TangleGeneral

section

variable {J : Type} [SmallCategory J] {Z V A : J ⥤ SSet.{0}} {X T Q : SSet.{0}} {π : Q ⟶ T}
  (q : X ⟶ sectionSpace π) (γ : mapSpace V Z ⟶ X) {S : SSet.{0}} (f : S ⟶ T)
  (u : A ⋙ tensorRight S ⟶ V)

/-- Maps over classes of the members of a family are those with chosen configurations, when at
every map and parameter the member is in the classes exactly when the configuration is chosen. -/
theorem classesOver_eq_sectionsThrough_of_members (U : Set (SSet.π₀ (mapSpace A Z)))
    (U' : Set (SSet.π₀ (pullback f π)))
    (h : ∀ (s : S _⦋0⦌) (φ : V ⟶ Z), SSet.π₀.mk (mapSpace.ofHom (insertAt A s ≫ u ≫ φ)) ∈ U ↔
      SSet.π₀.mk ((signedFamily f q γ).app (op ⦋0⦌) (s, mapSpace.ofHom φ)) ∈ U') :
    classesOver Z u (pointClasses Z U S) = Values.sectionsThrough (signedFamily f q γ) U' := by
  ext c
  obtain ⟨y, rfl⟩ := SSet.π₀.mk_surjective c
  obtain ⟨φ, rfl⟩ := Canon.mapSpace.ofHom_surjective y
  simp only [Local.mk_mem_classesOver, Local.mk_mem_pointClasses, Values.sectionsThrough,
    Set.mem_iInter, Set.mem_preimage, SSet.mapπ₀_mk, lift_const_app]
  refine forall_congr' fun s ↦ ?_
  rw [Values.member_app_vertex, Canon.mapSpace.precomp_ofHom, Canon.mapSpace.precomp_ofHom]
  exact h s φ

end

variable {j : ℕ} {V Z : Local.Diagram (j + 2)} {X T Q : SSet.{0}} {π : Q ⟶ T}
  (q : X ⟶ sectionSpace π) (γ : mapSpace V Z ⟶ X) {S : SSet.{0}} (f : S ⟶ T)
  {u : (shape (cubeOld j)).toDiagram ⋙ tensorRight S ⟶ V} (hY : IsPlane (plane j Z))
  (w : ∀ _ : S _⦋0⦌, (shape pairOld).toDiagram ⟶ plane j V)
  (hw : ∀ s, mapSpace.ofHom (w s) = (cubeReading j (cubeFaces_pairOld_le _) V).app (op ⦋0⦌)
    (mapSpace.ofHom (insertAt _ s ≫ u)))
  (hleft : ∀ s, IsDegenerateBox (w s) (SimplexCategory.mkOfLe (n := 3) 0 1 (by decide))
    (SimplexCategory.δ (2 : Fin 3))
    (pairFace_mem_old (pairFace_mem (by decide) (by decide)) (by decide) (by decide) (by decide)))
  (hright : ∀ s, IsDegenerateBox (w s) (SimplexCategory.mkOfLe (n := 3) 2 3 (by decide))
    (SimplexCategory.δ (0 : Fin 3))
    (pairFace_mem_old (pairFace_mem (by decide) (by decide)) (by decide) (by decide) (by decide)))
  (r : pullback f π ⟶ mapSpace (shape pairCorner).toDiagram (plane j Z))
  (hr : ∀ (s : S _⦋0⦌) (φ : V ⟶ Z),
    SSet.π₀.mk (r.app (op ⦋0⦌) ((signedFamily f q γ).app (op ⦋0⦌) (s, mapSpace.ofHom φ))) =
      SSet.π₀.mk (mapSpace.ofHom (shapeMap pairCorner_le_old ≫ w s ≫
        Functor.whiskerLeft (planeIndex j).op φ)))

include hw hleft hright hr in
/-- **Unit data are universal caps in the corners**: over a family of old data with degenerate
regular boxes the maps are those whose configurations read universal caps in the corners. -/
theorem classesOver_unitClasses_of_corner :
    classesOver Z u (pointClasses Z (cubeUnitClasses hY) S) =
      Values.sectionsThrough (signedFamily f q γ) (SSet.mapπ₀ r ⁻¹' capClasses hY) :=
  classesOver_eq_sectionsThrough_of_members q γ f u _ _ fun s φ ↦ by
    rw [Set.mem_preimage, SSet.mapπ₀_mk, hr s φ, Values.mk_mem_cubeUnitClasses_iff,
      ← Category.assoc, ← Canon.mapSpace.postcomp_ofHom (insertAt _ s ≫ u) φ,
      ← NatTrans.comp_app_apply, Values.cubeReading_postcomp, NatTrans.comp_app_apply, ← hw s,
      Canon.mapSpace.postcomp_ofHom]
    constructor
    · intro h
      have h' := Values.mk_mem_capClasses_iff.2 h.corner
      rwa [Values.toCorner, Canon.mapSpace.precomp_ofHom] at h'
    · intro h
      refine Values.IsUnitData.of_corner (Values.isInvertibleBox_of_member (w s) _ hY (hleft s))
        (Values.isInvertibleBox_of_member (w s) _ hY (hright s))
        (Values.mk_mem_capClasses_iff.1 ?_)
      rwa [Values.toCorner, Canon.mapSpace.precomp_ofHom]

end TangleGeneral

end
