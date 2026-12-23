import Canon.TangleGeneral.Assembly.Proofs.StepCornerMembers
import Canon.TangleGeneral.Assembly.Proofs.StepMemberPaths
import Canon.TangleGeneral.Assembly.Proofs.StepMembers
import Canon.TangleGeneral.Assembly.Proofs.StepPathReadings

/-!
# Corners read from members in the band

Let the boundaries of caps lie as members in a family of diagrams over their labels, received at
the bottom as straight boundaries which a homotopy joins to the attaching map.  Over parameters let
the cube over the boundary of a corner lie in these members, extending them on the sides of the
square, and be joined at the bottom, over the homotopy, to the boundaries of corners whose cells
are the caps.  Then the configurations with paths read the corners of all old data with these
corners, and those with constant paths the corners glued from their boundaries and caps.

## Main definitions

* `TangleGeneral.graphValue`: restriction of the configurations to members, as maps out of a
  boundary.

## Main results

* `TangleGeneral.exists_reading_toCorner_of_bandMembers`: **the corners from members.**
* `TangleGeneral.exists_reading_pathEnd_of_bandMembers`: the same over parameters with paths.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits HomotopicalAlgebra
open HigherCat hiding cellIndex
open SSet.modelCategoryQuillen
open CobordismLow (Local.cornerBoundary Local.cornerBoundary_le Local.pairCorner)
open CobordismGeneral.Generation (cubeOld)
open Canon (mapSpace)
open TangleGeneral.Local (insertAt tensorMapIso toPairs prism)
open TangleGeneral.Glued (elementDegree element simplexOfParams memberSection receiveOver graphOver
  singOverValue singOverLabel prismedOver withPathsFst pathEndValue)
open TangleGeneral.DimensionOne (signedFamily pairsSection)
open TangleGeneral.Values (cube shape shapeMap plane cubeReading cubeFaces_pairOld_le cornerInOld
  cornerCell sidesInBoundary squareFace squareFace_mem faceTraceMap)

noncomputable section

namespace TangleGeneral

/-- Restriction of configurations to members, in the maps out of the boundary. -/
abbrev graphValue {N : ℕ} {T : SSet.{0}} {D : (Functor.Elements T)ᵒᵖ ⥤ Local.Diagram N}
    {A : Local.Diagram N} (Z : Local.Diagram N) (a : elementDegree T ⋙ prism A ⟶ D) :
    Glued.singOver (prismedOver D) Z ⟶ mapSpace A Z :=
  singOverValue Z (graphOver a)

variable {j : ℕ} {V₀ V : Local.Diagram (j + 2)} (Z : Local.Diagram (j + 2)) {T S : SSet.{0}}
  {D : (Functor.Elements T)ᵒᵖ ⥤ Local.Diagram (j + 2)} (rec : D ⟶ (Functor.const _).obj V₀)
  (a : elementDegree T ⋙
    prism (representableBoundary.{0} (HigherCat.cellIndex (j + 2) (j + 2))) ⟶ D)
  {straight att :
    representableBoundary.{0} (HigherCat.cellIndex (j + 2) (j + 2)) ⋙ tensorRight T ⟶ V₀}
  (ha : ∀ (l : SimplexCategory) (s : T.obj (op l)), a.app (element s) ≫ rec.app (element s) =
    simplexOfParams _ s ≫ straight)
  (H : (representableBoundary.{0} (HigherCat.cellIndex (j + 2) (j + 2)) ⋙ tensorRight T) ⋙
    tensorRight (Δ[1] : SSet.{0}) ⟶ V₀)
  (h₀ : ∀ i, SSet.ι₀ ≫ H.app i = straight.app i) (h₁ : ∀ i, SSet.ι₁ ≫ H.app i = att.app i)

include ha h₀ in
/-- The sections of configurations start at the straight boundaries. -/
theorem memberSection_straight :
    memberSection Z (receiveOver rec) ≫ Glued.sectionSpaceι _ ≫
        (ihom T).map (graphValue Z a) =
      memberPaths H Z ≫ (ihom T).map (pathSpace.ev _ 0) :=
  (Glued.memberSection_graphOver Z a rec straight ha).trans (memberPaths_ev_zero H Z h₀).symm

include h₁ in
/-- With paths they end at the attaching map. -/
theorem pathSection_attach :
    Glued.pathSection (memberSection Z (receiveOver rec)) (memberPaths H Z)
        (memberSection_straight Z rec a ha H h₀) ≫ Glued.sectionSpaceι _ ≫
          (ihom T).map (pathEndValue (graphValue Z a)) =
      mapSpace.precomp att Z ≫ (tensorMapIso _ Z T).hom :=
  (Glued.pathSection_value _ _ _).trans (memberPaths_ev_one H Z h₁)

variable {incl : V₀ ⟶ V}
  {c : HigherCat.representable.{0} (HigherCat.cellIndex (j + 2) (j + 2)) ⋙ tensorRight T ⟶ V}
  (hc : att ≫ incl =
    Functor.whiskerRight (HigherCat.representableBoundaryι _) (tensorRight T) ≫ c)
  (f : S ⟶ T)
  (b : elementDegree S ⋙ prism ((cube j).obj (shape Local.cornerBoundary).toDiagram) ⟶
    (CategoryOfElements.map f).op ⋙ D)
  {straightB Wb : (cube j).obj (shape Local.cornerBoundary).toDiagram ⋙ tensorRight S ⟶ V₀}
  (hb : ∀ (l : SimplexCategory) (s : S.obj (op l)),
    b.app (element s) ≫ rec.app (element (f.app (op l) s)) = simplexOfParams _ s ≫ straightB)
  (hba : ∀ (L : SimplexCategoryᵒᵖ) (s : S.obj L),
    Functor.whiskerRight ((cube j).map
        (faceTraceMap Local.cornerBoundary squareFace squareFace_mem))
          (tensorRight (SSet.stdSimplex.obj L.unop)) ≫ b.app (element s) =
      Functor.whiskerRight (sidesInBoundary j) (tensorRight (SSet.stdSimplex.obj L.unop)) ≫
        a.app (element (f.app L s)))
  (HB : ((cube j).obj (shape Local.cornerBoundary).toDiagram ⋙ tensorRight S) ⋙
    tensorRight (Δ[1] : SSet.{0}) ⟶ V₀)
  (hHB₀ : ∀ i, SSet.ι₀ ≫ HB.app i = straightB.app i)
  (hHB₁ : ∀ i, SSet.ι₁ ≫ HB.app i = Wb.app i)
  (hHB : Functor.whiskerRight (Functor.whiskerRight ((cube j).map
        (faceTraceMap Local.cornerBoundary squareFace squareFace_mem)) (tensorRight S))
          (tensorRight Δ[1]) ≫ HB =
      Functor.whiskerRight (Functor.whiskerRight (sidesInBoundary j) (tensorRight S) ≫
        Functor.whiskerLeft _ ((tensoringRight SSet.{0}).map f)) (tensorRight Δ[1]) ≫ H)
  {Wc : (cube j).obj (shape Local.pairCorner).toDiagram ⋙ tensorRight S ⟶ V}
  (hboundary : Functor.whiskerRight ((cube j).map (shapeMap Local.cornerBoundary_le))
    (tensorRight S) ≫ Wc = Wb ≫ incl)
  (hcell : Functor.whiskerRight (cornerCell j) (tensorRight S) ≫ Wc =
    Functor.whiskerLeft _ ((tensoringRight SSet.{0}).map f) ≫ c)

include hb hba hHB₀ hHB₁ hHB hboundary hcell in
/-- **The corners of old data are read from members in the band.** -/
theorem exists_reading_toCorner_of_bandMembers (hZ : Canon.IsInjectivelyFibrant Z)
    {u : (shape (cubeOld j)).toDiagram ⋙ tensorRight S ⟶ V}
    (hu : ∀ s : S _⦋0⦌, SSet.π₀.mk (mapSpace.ofHom (insertAt _ s ≫ Wc)) =
      SSet.π₀.mk (mapSpace.ofHom (cornerInOld j ≫ insertAt _ s ≫ u))) :
    ∃ r : pullback f (pullback.fst (pathEndValue (graphValue Z a))
        (mapSpace.precomp (HigherCat.representableBoundaryι _) Z) ≫
          withPathsFst (graphValue Z a) ≫ singOverLabel (prismedOver D) Z) ⟶
      mapSpace (shape Local.pairCorner).toDiagram (plane j Z),
      (∀ (s : S _⦋0⦌) (o : V ⟶ Z),
        SSet.π₀.mk (r.app (op ⦋0⦌) ((signedFamily f
          (pairsSection _ (pathSection_attach Z rec a ha H h₀ h₁)) (toPairs Z hc)).app
            (op ⦋0⦌) (s, mapSpace.ofHom o))) =
          SSet.π₀.mk ((Values.toCorner (plane j Z)).app (op ⦋0⦌)
            ((cubeReading j (cubeFaces_pairOld_le j) Z).app (op ⦋0⦌)
              (mapSpace.ofHom (insertAt _ s ≫ u ≫ o))))) ∧
      IsGlueReading f (singOverLabel (prismedOver D) Z) (graphValue Z a)
        (Glued.singOverAlong f (P := prismedOver D)
          (graphOver (D := (CategoryOfElements.map f).op ⋙ D) b) Z) r :=
  exists_reading_toCorner_of_cornerMembers f (memberSection Z (receiveOver rec))
    (memberSection_straight Z rec a ha H h₀) _ hc
    (g := Glued.singOverAlong f (P := prismedOver D)
      (graphOver (D := (CategoryOfElements.map f).op ⋙ D) b) Z)
    (Glued.singOverAlong_precomp b a _ _ hba) hboundary hcell (memberPaths HB Z)
    (by rw [← MonoidalClosed.uncurry_natural_right, memberPaths_ev_zero HB Z hHB₀]
        exact (Glued.singOverAlong_members b rec straightB hb).symm)
    (memberPaths_restrict f H HB Z _ _ hHB) (memberPaths_ev_one HB Z hHB₁) hZ hu

include hb hba hHB₀ hHB₁ hHB hboundary hcell in
/-- **The same over the parameters with paths**, for the old data along the starts of paths. -/
theorem exists_reading_pathEnd_of_bandMembers (hZ : Canon.IsInjectivelyFibrant Z)
    [SSet.KanComplex S] [SSet.KanComplex T]
    (hπ : Fibration (pullback.fst (pathEndValue (graphValue Z a))
        (mapSpace.precomp (HigherCat.representableBoundaryι _) Z) ≫
          withPathsFst (graphValue Z a) ≫ singOverLabel (prismedOver D) Z))
    {u : (shape (cubeOld j)).toDiagram ⋙ tensorRight S ⟶ V}
    (hu : ∀ s : S _⦋0⦌, SSet.π₀.mk (mapSpace.ofHom (insertAt _ s ≫ Wc)) =
      SSet.π₀.mk (mapSpace.ofHom (cornerInOld j ≫ insertAt _ s ≫ u))) :
    ∃ r : pullback (pathEndValue f) (pullback.fst (pathEndValue (graphValue Z a))
        (mapSpace.precomp (HigherCat.representableBoundaryι _) Z) ≫
          withPathsFst (graphValue Z a) ≫ singOverLabel (prismedOver D) Z) ⟶
      mapSpace (shape Local.pairCorner).toDiagram (plane j Z),
      (∀ (s : (Glued.withPaths f) _⦋0⦌) (o : V ⟶ Z),
        SSet.π₀.mk (r.app (op ⦋0⦌) ((signedFamily (pathEndValue f)
          (pairsSection _ (pathSection_attach Z rec a ha H h₀ h₁)) (toPairs Z hc)).app
            (op ⦋0⦌) (s, mapSpace.ofHom o))) =
          SSet.π₀.mk ((Values.toCorner (plane j Z)).app (op ⦋0⦌)
            ((cubeReading j (cubeFaces_pairOld_le j) Z).app (op ⦋0⦌)
              (mapSpace.ofHom (insertAt _ s ≫ (Functor.whiskerLeft _
                ((tensoringRight SSet.{0}).map (withPathsFst f)) ≫ u) ≫ o))))) ∧
      IsGlueReading f (singOverLabel (prismedOver D) Z) (graphValue Z a)
        (Glued.singOverAlong f (P := prismedOver D)
          (graphOver (D := (CategoryOfElements.map f).op ⋙ D) b) Z)
        (Glued.constPathCaps f _ ≫ r) := by
  have := Canon.mapSpace.kanComplex (X := (shape Local.pairCorner).toDiagram)
    (Values.isInjectivelyFibrant_plane j hZ)
  obtain ⟨r₀, hr₀, hg₀⟩ := exists_reading_toCorner_of_bandMembers Z rec a ha H h₀ h₁ hc f b hb hba
    HB hHB₀ hHB₁ hHB hboundary hcell hZ hu
  obtain ⟨r, he, hr⟩ := @exists_reading_withPaths _ _ _ _ _ _ _ _ _ f _
    (pairsSection _ (pathSection_attach Z rec a ha H h₀ h₁)) (toPairs Z hc) _ _ hπ _ r₀
  have e (s : (Glued.withPaths f) _⦋0⦌) :
      insertAt (shape (cubeOld j)).toDiagram s ≫ Functor.whiskerLeft _
          ((tensoringRight SSet.{0}).map (withPathsFst f)) =
        insertAt _ ((withPathsFst f).app (op ⦋0⦌) s) := by
    ext K : 2
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;>
      simp [insertAt, SSet.const_comp]
  refine ⟨r, fun s o ↦ (hr s _).trans ((hr₀ _ o).trans ?_), he ▸ hg₀⟩
  rw [Category.assoc, ← Category.assoc (insertAt _ s), e]

end TangleGeneral

end
