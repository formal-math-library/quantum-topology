import Canon.TangleGeneral.Assembly.Proofs.StepPoleCorner
import Canon.TangleGeneral.DimensionOne.Proofs.BaseWiring

/-!
# Configurations of a step read the corners of members

Let the configurations of a step have paths from their straight values to the boundaries of caps.
Over parameters of members of corners, whose cells are the caps, let the configurations be read in
the maps of the cube over the boundary of the corner, and let paths of such maps start at these
readings, lie over the paths of the configurations and end at the boundaries of the members.
Then the configurations of maps out of the step read the corners of these members in the plane,
so old data with corners in their components read them too.
Configurations with constant paths read the corners glued from their boundaries and caps.

## Main definitions

* `TangleGeneral.IsGlueReading`: readings of constant paths as glued corners.
* `TangleGeneral.cornerConfigurations`: configurations over parameters, as those of boundaries.

## Main results

* `TangleGeneral.exists_reading_of_cornerMembers`: **the configurations read the members.**
* `TangleGeneral.exists_reading_toCorner_of_cornerMembers`: they read the corners of old data.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits HomotopicalAlgebra
open MonoidalClosed (uncurry pre)
open HigherCat hiding cellIndex
open SSet.modelCategoryQuillen
open CobordismLow (Local.cornerBoundary Local.cornerBoundary_le Local.pairCorner)
open CobordismGeneral.Generation (cubeOld)
open Canon (mapSpace)
open TangleGeneral.Local (insertAt tensorMapIso toPairs)
open TangleGeneral.Glued (sectionSpace sectionSpaceι withPathsFst pathEndValue)
open TangleGeneral.DimensionOne (signedFamily pairsSection)
open TangleGeneral.Values (cube cubeMaps shape shapeMap plane cubeReading cubeFaces_pairOld_le
  cornerInOld cornerCell sidesInBoundary squareFace squareFace_mem faceTraceMap)

noncomputable section

namespace TangleGeneral

section Pairs

open DimensionOne

variable {J : Type} [SmallCategory J] {Z A B X₀ X₁ : J ⥤ SSet.{0}} {T Y : SSet.{0}} {i : A ⟶ B}
  {ρ : Y ⟶ T} {v : mapSpace X₀ Z ⟶ sectionSpace ρ} {β : Y ⟶ mapSpace A Z}
  {att : A ⋙ tensorRight T ⟶ X₀} {incl : X₀ ⟶ X₁} {c : B ⋙ tensorRight T ⟶ X₁}
  (hv : v ≫ sectionSpaceι ρ ≫ (ihom T).map β =
    mapSpace.precomp att Z ≫ (Local.tensorMapIso A Z T).hom)
  (hc : att ≫ incl = Functor.whiskerRight i (tensorRight T) ≫ c)

/-- The configurations of pairs of maps are those of the maps. -/
theorem toPairs_pairsSection_fst :
    toPairs Z hc ≫ pairsSection i hv ≫ sectionSpaceι _ ≫ (ihom T).map (pullback.fst β _) =
      mapSpace.precomp incl Z ≫ v ≫ sectionSpaceι ρ := by
  rw [pairsSection, Category.assoc, cappedSection_ι_fst, pairsIso, asIso_hom, pullback.map]
  erw [pullback.lift_fst_assoc]
  rw [Category.comp_id, toPairs]
  erw [pullback.lift_fst_assoc]

/-- The caps of pairs of maps are the maps on the cells. -/
theorem toPairs_pairsSection_snd :
    toPairs Z hc ≫ pairsSection i hv ≫ sectionSpaceι _ ≫ (ihom T).map (pullback.snd β _) =
      mapSpace.precomp c Z ≫ (Local.tensorMapIso B Z T).hom := by
  rw [pairsSection, Category.assoc, cappedSection_caps, pairsIso, asIso_hom, pullback.map]
  erw [pullback.lift_snd]
  rw [toPairs]
  erw [pullback.lift_snd_assoc]

end Pairs

variable {j : ℕ} {Z V₀ V : Local.Diagram (j + 2)} {T S Y₀ : SSet.{0}} (f : S ⟶ T) {ρ : Y₀ ⟶ T}
  {β : Y₀ ⟶
    mapSpace (representableBoundary.{0} (HigherCat.cellIndex (j + 2) (j + 2))) Z}
  (v : mapSpace V₀ Z ⟶ sectionSpace ρ)
  {h : mapSpace V₀ Z ⟶ (ihom T).obj
    (pathSpace (mapSpace (representableBoundary.{0} (HigherCat.cellIndex (j + 2) (j + 2))) Z))}
  (w : v ≫ sectionSpaceι ρ ≫ (ihom T).map β = h ≫ (ihom T).map (pathSpace.ev _ 0))
  {att : representableBoundary.{0} (HigherCat.cellIndex (j + 2) (j + 2)) ⋙ tensorRight T ⟶ V₀}
  (hatt : Glued.pathSection v h w ≫ sectionSpaceι _ ≫ (ihom T).map (pathEndValue β) =
    mapSpace.precomp att Z ≫ (tensorMapIso _ Z T).hom)
  {incl : V₀ ⟶ V}
  {c : HigherCat.representable.{0} (HigherCat.cellIndex (j + 2) (j + 2)) ⋙ tensorRight T ⟶ V}
  (hc : att ≫ incl =
    Functor.whiskerRight (HigherCat.representableBoundaryι _) (tensorRight T) ≫ c)
  {g : (pullback f ρ : SSet.{0}) ⟶
    mapSpace ((cube j).obj (shape Local.cornerBoundary).toDiagram) Z}
  (hg : g ≫ mapSpace.precomp ((cube j).map
      (faceTraceMap Local.cornerBoundary squareFace squareFace_mem)) Z =
    (pullback.snd f ρ ≫ β) ≫ mapSpace.precomp (sidesInBoundary j) Z)
  {Wb : (cube j).obj (shape Local.cornerBoundary).toDiagram ⋙ tensorRight S ⟶ V₀}
  {Wc : (cube j).obj (shape Local.pairCorner).toDiagram ⋙ tensorRight S ⟶ V}
  (hboundary : Functor.whiskerRight ((cube j).map (shapeMap Local.cornerBoundary_le))
    (tensorRight S) ≫ Wc = Wb ≫ incl)
  (hcell : Functor.whiskerRight (cornerCell j) (tensorRight S) ≫ Wc =
    Functor.whiskerLeft _ ((tensoringRight SSet.{0}).map f) ≫ c)
  (hB : mapSpace V₀ Z ⟶ (ihom S).obj
    (pathSpace (mapSpace ((cube j).obj (shape Local.cornerBoundary).toDiagram) Z)))
  (hB₀ : uncurry hB ≫ pathSpace.ev _ 0 = signedFamily f v (𝟙 _) ≫ g)
  (hBs : hB ≫ (ihom S).map ((ihom Δ[1]).map (mapSpace.precomp ((cube j).map
      (faceTraceMap Local.cornerBoundary squareFace squareFace_mem)) Z)) =
    h ≫ (pre f).app _ ≫ (ihom S).map ((ihom Δ[1]).map (mapSpace.precomp (sidesInBoundary j) Z)))
  (hB₁ : hB ≫ (ihom S).map (pathSpace.ev _ 1) =
    mapSpace.precomp Wb Z ≫ (tensorMapIso _ Z S).hom)

variable (ρ β g) in
/-- A reading reads configurations with constant paths as the corners glued from their boundaries
of the corner and their caps. -/
def IsGlueReading (r : pullback f (pullback.fst (pathEndValue β)
      (mapSpace.precomp (HigherCat.representableBoundaryι _) Z) ≫ withPathsFst β ≫ ρ) ⟶
    mapSpace (shape Local.pairCorner).toDiagram (plane j Z)) : Prop :=
  ∀ (e : (pullback f (pullback.fst (pathEndValue β)
        (mapSpace.precomp (HigherCat.representableBoundaryι _) Z) ≫ withPathsFst β ≫ ρ) :
          SSet.{0}) _⦋0⦌)
    (p : (pullback f ρ : SSet.{0}) _⦋0⦌)
    (z : (pullback β (mapSpace.precomp (HigherCat.representableBoundaryι _) Z) : SSet.{0}) _⦋0⦌)
    (u : (mapSpace ((cube j).obj (shape Local.pairCorner).toDiagram) Z) _⦋0⦌),
    (pullback.fst f _).app (op ⦋0⦌) e = (pullback.fst f ρ).app (op ⦋0⦌) p →
    (pullback.snd f _).app (op ⦋0⦌) e = (Glued.constPathCaps β _).app (op ⦋0⦌) z →
    (pullback.snd f ρ).app (op ⦋0⦌) p = (pullback.fst β _).app (op ⦋0⦌) z →
    (mapSpace.precomp ((cube j).map (shapeMap Local.cornerBoundary_le)) Z).app (op ⦋0⦌) u =
      g.app (op ⦋0⦌) p →
    (mapSpace.precomp (cornerCell j) Z).app (op ⦋0⦌) u = (pullback.snd β _).app (op ⦋0⦌) z →
    SSet.π₀.mk (r.app (op ⦋0⦌) e) = SSet.π₀.mk ((cubeMaps j _ Z).hom.app (op ⦋0⦌) u)

variable (ρ β) in
/-- The configurations with paths and caps over parameters, as those of the boundaries over the
parameters. -/
def cornerConfigurations :
    pullback f (pullback.fst (pathEndValue β)
        (mapSpace.precomp (HigherCat.representableBoundaryι _) Z) ≫ withPathsFst β ≫ ρ) ⟶
      pullback (pathEndValue (pullback.snd f ρ ≫ β))
        (mapSpace.precomp (HigherCat.representableBoundaryι _) Z) :=
  pullback.lift (pullback.lift (pullback.lift (pullback.fst f _)
      (pullback.snd f _ ≫ pullback.fst _ _ ≫ withPathsFst β) (by
        rw [pullback.condition]
        simp only [Category.assoc]))
    (pullback.snd f _ ≫ pullback.fst _ _ ≫ pullback.snd β _) (by
      simp only [pullback.lift_snd_assoc, Category.assoc, pullback.condition]))
    (pullback.snd f _ ≫ pullback.snd _ _) (by
      simp only [Category.assoc, pullback.lift_snd_assoc]
      rw [← pullback.condition])

include hg in
/-- Readings of paths read constant paths as glued corners. -/
theorem isGlueReading_cornerConfigurations
    {r : pullback (pathEndValue (pullback.snd f ρ ≫ β))
        (mapSpace.precomp (HigherCat.representableBoundaryι _) Z) ⟶
      mapSpace (shape Local.pairCorner).toDiagram (plane j Z)}
    (hr : ∀ (e : (pullback (pathEndValue (pullback.snd f ρ ≫ β))
          (mapSpace.precomp (HigherCat.representableBoundaryι _) Z) : SSet.{0}) _⦋0⦌)
        (y : (pathSpace (mapSpace ((cube j).obj (shape Local.cornerBoundary).toDiagram) Z)) _⦋0⦌)
        (u : (mapSpace ((cube j).obj (shape Local.pairCorner).toDiagram) Z) _⦋0⦌),
        (Glued.pathLift (mapSpace.precomp ((cube j).map
            (faceTraceMap Local.cornerBoundary squareFace squareFace_mem)) Z)).app (op ⦋0⦌) y =
          (pullback.fst _ _ ≫ Values.sidesStart (pullback.snd f ρ ≫ β) g hg).app (op ⦋0⦌) e →
        (mapSpace.precomp ((cube j).map (shapeMap Local.cornerBoundary_le)) Z).app (op ⦋0⦌) u =
          (pathSpace.ev _ 1).app (op ⦋0⦌) y →
        (mapSpace.precomp (cornerCell j) Z).app (op ⦋0⦌) u =
          (pullback.snd (pathEndValue (pullback.snd f ρ ≫ β))
            (mapSpace.precomp (HigherCat.representableBoundaryι _) Z)).app (op ⦋0⦌) e →
        SSet.π₀.mk (r.app (op ⦋0⦌) e) = SSet.π₀.mk ((cubeMaps j _ Z).hom.app (op ⦋0⦌) u)) :
    IsGlueReading f ρ β g (cornerConfigurations f ρ β ≫ r) := by
  intro e p z u hp hz hpz hu hu'
  obtain ⟨z', hz₁, hz₂⟩ := Types.exists_of_isPullback ((IsPullback.of_hasPullback
    (pullback.snd f ρ ≫ β) (mapSpace.precomp (HigherCat.representableBoundaryι _) Z)).map
    ((evaluation _ _).obj (op ⦋0⦌))) p ((pullback.snd β _).app _ z) (by
      simp only [evaluation_obj_map, NatTrans.comp_app_apply, hpz]
      rw [← NatTrans.comp_app_apply (pullback.fst β _), pullback.condition]
      rfl)
  simp only [evaluation_obj_map] at hz₁ hz₂
  have ext₀ {A B D : SSet.{0}} (k : A ⟶ D) (l : B ⟶ D) {c c' : (pullback k l : SSet.{0}) _⦋0⦌}
      (h₁ : (pullback.fst k l).app (op ⦋0⦌) c = (pullback.fst k l).app (op ⦋0⦌) c')
      (h₂ : (pullback.snd k l).app (op ⦋0⦌) c = (pullback.snd k l).app (op ⦋0⦌) c') : c = c' :=
    Types.ext_of_isPullback ((IsPullback.of_hasPullback k l).map
      ((evaluation _ _).obj (op ⦋0⦌))) h₁ h₂
  have hm : (cornerConfigurations f ρ β).app (op ⦋0⦌) e =
      (Glued.constPathCaps (pullback.snd f ρ ≫ β) _).app (op ⦋0⦌) z' := by
    refine ext₀ _ _ (ext₀ _ _ (ext₀ _ _ ?_ ?_) ?_) ?_ <;>
      simp only [cornerConfigurations, Glued.constPathCaps, Glued.withConstPaths, pullback.map,
        ← NatTrans.comp_app_apply, Category.assoc, pullback.lift_fst, pullback.lift_snd,
        Category.comp_id] <;>
      simp only [NatTrans.comp_app_apply, hz₁, hz₂]
    · exact hp
    all_goals
      erw [hz]
      simp only [Glued.constPathCaps, Glued.withConstPaths, pullback.map,
        ← NatTrans.comp_app_apply, Category.assoc, pullback.lift_fst, pullback.lift_snd,
        Category.comp_id]
    all_goals simp only [NatTrans.comp_app_apply, hpz]
  rw [NatTrans.comp_app_apply, hm]
  exact Values.π₀_mk_reading_constPathCaps (pullback.snd f ρ ≫ β) g hg hr z' u
    (hu.trans (by rw [hz₁])) (hu'.trans hz₂.symm)

include hg hboundary hcell hB₀ hBs hB₁ in
/-- **The configurations of maps read the corners of the members**, glued from the ends of the
paths and the caps. -/
theorem exists_reading_of_cornerMembers (hZ : Canon.IsInjectivelyFibrant Z) :
    ∃ r : pullback f (pullback.fst (pathEndValue β)
        (mapSpace.precomp (HigherCat.representableBoundaryι _) Z) ≫ withPathsFst β ≫ ρ) ⟶
      mapSpace (shape Local.pairCorner).toDiagram (plane j Z),
      (∀ (a : S _⦋0⦌) (o : V ⟶ Z),
        SSet.π₀.mk (r.app (op ⦋0⦌) ((signedFamily f (pairsSection _ hatt) (toPairs Z hc)).app
            (op ⦋0⦌) (a, mapSpace.ofHom o))) =
          SSet.π₀.mk ((cubeMaps j _ Z).hom.app (op ⦋0⦌)
            (mapSpace.ofHom (insertAt _ a ≫ Wc ≫ o)))) ∧
      IsGlueReading f ρ β g r := by
  let κ := mapSpace.precomp
    (HigherCat.representableBoundaryι (HigherCat.cellIndex (j + 2) (j + 2))) Z
  let π := pullback.fst (pathEndValue β) κ ≫ withPathsFst β ≫ ρ
  let β' := pullback.snd f ρ ≫ β
  obtain ⟨r, hr⟩ := Values.exists_cornerReading β' g hg hZ
  let m : pullback f π ⟶ pullback (pathEndValue β') κ := cornerConfigurations f ρ β
  refine ⟨m ≫ r, fun a o ↦ ?_, isGlueReading_cornerConfigurations f hg hr⟩
  let G := signedFamily f (pairsSection _ hatt) (toPairs Z hc)
  let F := G ≫ pullback.snd f π
  let Φ := toPairs Z hc ≫ pairsSection _ hatt ≫ sectionSpaceι _ ≫
    (pre f).app (pullback (pathEndValue β) κ)
  have hF : F = uncurry Φ := by
    refine (pullback.lift_snd _ _ _).trans ?_
    simp only [Φ, DimensionOne.sectionFamily, MonoidalClosed.uncurry_natural_left,
      MonoidalCategory.tensorHom_def, Category.assoc]
    rfl
  let Y := mapSpace.precomp incl Z ≫ hB
  let U := mapSpace.precomp Wc Z ≫ (tensorMapIso _ Z S).hom
  have hfst : Φ ≫ (ihom S).map (pullback.fst (pathEndValue β) κ) =
      mapSpace.precomp incl Z ≫ Glued.pathSection v h w ≫ sectionSpaceι _ ≫ (pre f).app _ := by
    have e := congrArg (· ≫ (pre f).app (Glued.withPaths β)) (toPairs_pairsSection_fst hatt hc)
    simp only [Category.assoc] at e
    simp only [Φ, Category.assoc, ← (pre f).naturality]
    exact e
  have hv₀ : Glued.pathSection v h w ≫ sectionSpaceι _ ≫ (pre f).app _ ≫
      (ihom S).map (withPathsFst β) = v ≫ sectionSpaceι ρ ≫ (pre f).app Y₀ := by
    rw [← (pre f).naturality, ← Glued.sectionSpaceMap_ι_assoc (withPathsFst β) rfl,
      reassoc_of% (Glued.pathSection_map v h w)]
  have hh₀ : Glued.pathSection v h w ≫ sectionSpaceι _ ≫ (pre f).app _ ≫
      (ihom S).map (pullback.snd β (pathSpace.ev _ 0)) = h ≫ (pre f).app _ := by
    rw [← (pre f).naturality, reassoc_of% (Glued.pathSection_paths v h w)]
  have hstart : G ≫ m ≫ pullback.fst _ κ ≫ withPathsFst β' =
      S ◁ mapSpace.precomp incl Z ≫ signedFamily f v (𝟙 _) := by
    have e : Φ ≫ (ihom S).map (pullback.fst _ κ ≫ withPathsFst β) =
        mapSpace.precomp incl Z ≫ v ≫ sectionSpaceι ρ ≫ (pre f).app Y₀ := by
      rw [Functor.map_comp, reassoc_of% hfst, hv₀]
    have e' := congrArg uncurry e
    rw [MonoidalClosed.uncurry_natural_right, ← hF] at e'
    simp only [F, κ, π] at e'
    refine pullback.hom_ext ?_ ?_
    · simp only [G, m, cornerConfigurations, κ, β', Category.assoc, pullback.lift_fst_assoc,
        pullback.lift_fst, CartesianMonoidalCategory.whiskerLeft_fst]
    · simp only [m, cornerConfigurations, κ, β', Category.assoc, pullback.lift_fst_assoc,
        pullback.lift_snd]
      refine ((Category.assoc _ _ _).symm.trans e').trans ?_
      simp only [DimensionOne.sectionFamily, MonoidalClosed.uncurry_natural_left,
        MonoidalCategory.tensorHom_id]
      rfl
  have hpath : uncurry Y ≫ Glued.pathLift _ =
      G ≫ m ≫ pullback.fst _ κ ≫ Values.sidesStart β' g hg := by
    refine pullback.hom_ext ?_ ?_
    · simp only [Y, Category.assoc, pullback.lift_fst, MonoidalClosed.uncurry_natural_left, hB₀]
      exact ((reassoc_of% hstart) g).symm
    · simp only [Category.assoc, pullback.lift_snd]
      have e : Φ ≫ (ihom S).map (pullback.fst _ κ ≫ pullback.snd β (pathSpace.ev _ 0) ≫
          (ihom Δ[1]).map (mapSpace.precomp (sidesInBoundary j) Z)) =
          Y ≫ (ihom S).map ((ihom Δ[1]).map (mapSpace.precomp ((cube j).map
            (faceTraceMap Local.cornerBoundary squareFace squareFace_mem)) Z)) := by
        simp only [Y, Category.assoc, hBs, Functor.map_comp]
        rw [reassoc_of% hfst, reassoc_of% hh₀]
      have e' := congrArg uncurry e
      rw [MonoidalClosed.uncurry_natural_right, MonoidalClosed.uncurry_natural_right, ← hF] at e'
      simp only [F, κ, π] at e'
      refine e'.symm.trans ?_
      simp only [m, cornerConfigurations, κ, β', Category.assoc, pullback.lift_fst_assoc,
        pullback.lift_snd_assoc]
  have hend : U ≫ (ihom S).map (mapSpace.precomp
      ((cube j).map (shapeMap Local.cornerBoundary_le)) Z) =
        Y ≫ (ihom S).map (pathSpace.ev _ 1) := by
    simp only [U, Y, Category.assoc, hB₁, ← Local.precomp_tensorMapIso]
    rw [← Category.assoc, ← Category.assoc (mapSpace.precomp incl Z),
      ← Canon.mapSpace.precomp_comp, ← Canon.mapSpace.precomp_comp, hboundary]
  have hfill : U ≫ (ihom S).map (mapSpace.precomp (cornerCell j) Z) =
      Φ ≫ (ihom S).map (pullback.snd (pathEndValue β) κ) := by
    simp only [U, Φ, Category.assoc, ← (pre f).naturality, ← Local.precomp_tensorMapIso]
    rw [reassoc_of% (toPairs_pairsSection_snd hatt hc), ← Category.assoc,
      ← Canon.mapSpace.precomp_comp, hcell, Canon.mapSpace.precomp_comp, Category.assoc,
      Local.precomp_tensor_tensorMapIso]
  let z : (S ⊗ mapSpace V Z : SSet.{0}) _⦋0⦌ := (a, mapSpace.ofHom o)
  have e₂ := congrArg uncurry hend
  have e₃ := congrArg uncurry hfill
  simp only [MonoidalClosed.uncurry_natural_right, ← hF] at e₂ e₃
  have hm : F ≫ pullback.snd (pathEndValue β) κ = (G ≫ m) ≫ pullback.snd (pathEndValue β') κ := by
    simp only [F, m, cornerConfigurations, κ, π, β', Category.assoc, pullback.lift_snd]
  have hU : (uncurry U).app (op ⦋0⦌) z = mapSpace.ofHom (insertAt _ a ≫ Wc ≫ o) := by
    simp only [U, MonoidalClosed.uncurry_natural_left, Local.tensorMapIso,
      MonoidalClosed.uncurry_curry]
    rw [NatTrans.comp_app_apply]
    refine (Values.member_app_vertex a _).trans ?_
    change (mapSpace.precomp _ Z).app (op ⦋0⦌) ((mapSpace.precomp Wc Z).app (op ⦋0⦌)
      (mapSpace.ofHom o)) = _
    rw [Canon.mapSpace.precomp_ofHom, Canon.mapSpace.precomp_ofHom]
  rw [NatTrans.comp_app_apply]
  refine (hr ((G ≫ m).app (op ⦋0⦌) z) ((uncurry Y).app (op ⦋0⦌) z) ((uncurry U).app (op ⦋0⦌) z)
    ?_ ?_ ?_).trans (congrArg (fun u ↦ SSet.π₀.mk ((cubeMaps j _ Z).hom.app (op ⦋0⦌) u)) hU)
  · exact congrArg (fun k ↦ k.app (op ⦋0⦌) z) hpath
  · exact congrArg (fun k ↦ k.app (op ⦋0⦌) z) e₂
  · exact congrArg (fun k ↦ k.app (op ⦋0⦌) z) (e₃.trans hm)

include hg hboundary hcell hB₀ hBs hB₁ in
/-- **The configurations read the corners of old data** which lie, at every parameter, in the
components of those of the members. -/
theorem exists_reading_toCorner_of_cornerMembers (hZ : Canon.IsInjectivelyFibrant Z)
    {u : (shape (cubeOld j)).toDiagram ⋙ tensorRight S ⟶ V}
    (hu : ∀ a : S _⦋0⦌, SSet.π₀.mk (mapSpace.ofHom (insertAt _ a ≫ Wc)) =
      SSet.π₀.mk (mapSpace.ofHom (cornerInOld j ≫ insertAt _ a ≫ u))) :
    ∃ r : pullback f (pullback.fst (pathEndValue β)
        (mapSpace.precomp (HigherCat.representableBoundaryι _) Z) ≫ withPathsFst β ≫ ρ) ⟶
      mapSpace (shape Local.pairCorner).toDiagram (plane j Z),
      (∀ (a : S _⦋0⦌) (o : V ⟶ Z),
        SSet.π₀.mk (r.app (op ⦋0⦌) ((signedFamily f (pairsSection _ hatt) (toPairs Z hc)).app
            (op ⦋0⦌) (a, mapSpace.ofHom o))) =
          SSet.π₀.mk ((Values.toCorner (plane j Z)).app (op ⦋0⦌)
            ((cubeReading j (cubeFaces_pairOld_le j) Z).app (op ⦋0⦌)
              (mapSpace.ofHom (insertAt _ a ≫ u ≫ o))))) ∧
      IsGlueReading f ρ β g r := by
  obtain ⟨r, hr, hr'⟩ := exists_reading_of_cornerMembers f v w hatt hc hg hboundary hcell hB hB₀
    hBs hB₁ hZ
  refine ⟨r, fun a o ↦ (hr a o).trans ?_, hr'⟩
  have e := congrArg (SSet.mapπ₀ (mapSpace.postcomp _ o ≫ (cubeMaps j _ Z).hom)) (hu a)
  simp only [SSet.mapπ₀_mk, NatTrans.comp_app_apply, Canon.mapSpace.postcomp_ofHom,
    Category.assoc] at e
  rw [e, ← NatTrans.comp_app_apply (cubeReading j _ Z), Values.cubeReading_toCorner,
    NatTrans.comp_app_apply, Canon.mapSpace.precomp_ofHom]

end TangleGeneral

end
