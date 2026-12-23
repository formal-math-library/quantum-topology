import Canon.TangleGeneral.DimensionOne.Proofs.BaseValues.AlignedCorner
import Canon.TangleGeneral.DimensionOne.Proofs.BaseValues.CornerSlideEnds
import Canon.TangleGeneral.DimensionOne.Proofs.Halves.LowerRowOld

/-!
# The corner at the end of the moving row

Values on a moving row of a minimum with the cap on its box at the start give a path from the cap
to their box at the end.  With the sliding ends away from the box this is a path from a based
square with the values of the aligned row to the values at the end on the corner.

## Main definitions

* `TangleGeneral.DimensionOne.familyEdge`: a family over the edge, as a path.
* `TangleGeneral.DimensionOne.cornerFamily r s`: the sliding ends on the cube over the boundary.

## Main results

* `TangleGeneral.DimensionOne.constFibre_cornerFamily_zero`: the start is the aligned row.
* `TangleGeneral.DimensionOne.mk_cubeMaps_eq_of_motion`: **the corner is the based square.**
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits HigherCat HigherBord HigherTangle
open CobordismLow (Local.pairIndex Local.pairCorner Local.cornerBoundary Local.cornerBoundary_le)
open CobordismGeneral.Generation (cubeIndex)
open TangleGeneral.Generation (forgetSign IsAligned axisStart signedTurnsVal)
open TangleGeneral.Local (Sub insertAt)
open TangleGeneral.Values
open Canon (mapSpace)

noncomputable section

namespace TangleGeneral.DimensionOne

/-- **A family over the edge, as a path of maps** between its two ends. -/
def familyEdge {N : ℕ} {X Z : Local.Diagram N} (m : X ⋙ tensorRight (Δ[1] : SSet.{0}) ⟶ Z) :
    SSet.Edge (X := mapSpace X Z) (mapSpace.ofHom (insertAt X (edgeVertex 0) ≫ m))
      (mapSpace.ofHom (insertAt X (edgeVertex 1) ≫ m)) :=
  SSet.Edge.mk m
    (diagram_hom_ext fun _ _ z ↦ congrArg (fun u ↦ ((m.app _).app _) (z.1, u))
      (SSet.stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _
        (funext fun p ↦ congrArg (SimplexCategory.δ (1 : Fin 2)).toOrderHom
          (Subsingleton.elim (α := Fin 1) ((SSet.stdSimplex.objEquiv z.2).toOrderHom p) 0))))))
    (diagram_hom_ext fun _ _ z ↦ congrArg (fun u ↦ ((m.app _).app _) (z.1, u))
      (SSet.stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _
        (funext fun p ↦ congrArg (SimplexCategory.δ (0 : Fin 2)).toOrderHom
          (Subsingleton.elim (α := Fin 1) ((SSet.stdSimplex.objEquiv z.2).toOrderHom p) 0))))))

/-- Maps into configurations which agree up to the empty ones give the same values. -/
theorem constFibre_precomp_eq {N : ℕ} {C : HigherCat.NUpleSimplicialSpace.{0} N} {x : C.Obj}
    {A₀ B X : Local.Diagram N} {ε : A₀ ⟶ B} (f f' : X ⟶ B) (φ : (constFibre ε x) _⦋0⦌)
    (h : ∀ {K : (Fin N → SimplexCategory)ᵒᵖ} {m : SimplexCategoryᵒᵖ} (z : (X.obj K).obj m),
      (f.app K).app m z = (f'.app K).app m z ∨
        (∃ a, (ε.app K).app m a = (f.app K).app m z) ∧
          ∃ a', (ε.app K).app m a' = (f'.app K).app m z) :
    (mapSpace.precomp f _).app (op ⦋0⦌) ((constFibreι ε x).app _ φ) =
      (mapSpace.precomp f' _).app (op ⦋0⦌) ((constFibreι ε x).app _ φ) :=
  diagram_hom_ext fun _ _ z ↦ constFibre_congr x ε φ (h z.1) z.2

variable {j : ℕ}

/-- **The sliding ends on the cube over the boundary of the corner.** -/
def cornerFamily (r s : Bool) :
    (cube j).obj (shape Local.cornerBoundary).toDiagram ⋙ tensorRight (Δ[1] : SSet.{0}) ⟶
      timedLabelled (k := j + 1) (n := 0) (basePlanes (j + 1) Bool) :=
  Functor.whiskerRight (cornerToSwitch j) (tensorRight Δ[1]) ≫
    switchFamily (cornerSlide r isGridIndex_planeIndex s)

/-- Its members. -/
theorem insertAt_cornerFamily (r s : Bool) (v : Fin 2) :
    insertAt _ (edgeVertex v) ≫ cornerFamily (j := j) r s =
      cornerToSwitch j ≫ switchMap (((timedLabelled (basePlanes (j + 1) Bool)).obj _).map
        (SimplexCategory.const ⦋0⦌ ⦋1⦌ v).op (cornerSlide r isGridIndex_planeIndex s)) := by
  rw [cornerFamily, ← Category.assoc, Local.whiskerRight_insertAt, Category.assoc,
    insertAt_switchFamily]

variable {C : NUpleSimplicialSpace.{0} (j + 1 + (0 + 1))} {x : C.Obj}

/-- **The start has the values of the aligned row.** -/
theorem constFibre_cornerFamily_zero (r s : Bool)
    (φ : (constFibre (timedEmpty (basePlanes (j + 1) Bool)) x) _⦋0⦌) :
    (mapSpace.precomp (insertAt _ (edgeVertex 0) ≫ cornerFamily r s) _).app (op ⦋0⦌)
        ((constFibreι _ x).app _ φ) =
      (mapSpace.precomp (cornerToSwitch j ≫ switchMap (pairRow j s)) _).app (op ⦋0⦌)
        ((constFibreι _ x).app _ φ) := by
  rw [insertAt_cornerFamily]
  refine constFibre_precomp_eq _ _ φ fun {K m} z ↦ ?_
  set f := ((cornerToSwitch j).app K).app m z
  change switchAt _ f = switchAt (pairRow j s) f ∨
    (∃ a, ((timedEmpty _).app K).app m a = switchAt _ f) ∧
      ∃ a', ((timedEmpty _).app K).app m a' = switchAt (pairRow j s) f
  rcases f.2 with h | h
  · refine Or.inl ?_
    rw [switchAt_of_isOn _ f h, switchAt_of_isOn _ f h]
    refine (elementPointMap_apply _ f.1).trans (Eq.trans ?_ (elementPointMap_apply _ f.1).symm)
    refine Prod.ext ?_ ?_
    · exact congrArg (fun σ : Labels.LabelledSimplex _ _ _ ↦
        (σ.spatial (SimplexCategory.const m.unop ⦋0⦌ 0).toOrderHom).reindex
          fun i : Fin (j + 1 + 0) ↦ (f.1.unop i.castSucc).toOrderHom) (cornerSlide_zero r s)
    · refine IntSimplex.ext (funext fun y ↦ funext fun p ↦ ?_) (funext fun y ↦ funext fun p ↦ ?_)
      · change 4 * (((f.1.unop (Fin.last (j + 1))).toOrderHom y : ℕ) : ℝ) - 3 =
          4 * ((1 : ℕ) : ℝ) - 3
        exact congrArg (fun n : ℕ ↦ 4 * (n : ℝ) - 3) (h y)
      · change 4 * (((f.1.unop (Fin.last (j + 1))).toOrderHom y : ℕ) : ℝ) - 1 =
          4 * ((1 : ℕ) : ℝ) - 1
        exact congrArg (fun n : ℕ ↦ 4 * (n : ℝ) - 1) (h y)
  · exact Or.inr ⟨⟨_, (switchAt_of_empty _ f h).symm⟩, _, (switchAt_of_empty _ f h).symm⟩

/-- The sides of the cell are its boundary. -/
theorem sidesInCell_mem {d : (Fin (j + 2) → SimplexCategory)ᵒᵖ} {l : SimplexCategoryᵒᵖ}
    (z : (((cube j).obj
      (faceTrace Local.cornerBoundary squareFace squareFace_mem).toDiagram).obj d).obj l) :
    ((sidesInCell j).app d).app l z ∈
      (representableBoundaryPresheaf.{0} (HigherCat.cellIndex (j + 2) (j + 2))).obj d := by
  refine (mem_cubeSides_squareCell_iff j _).1 ?_
  exact (congrArg (cubeSides j (faceTrace Local.cornerBoundary squareFace squareFace_mem)).Mem
    (congr_hom_app_app (squareCell j).inv_hom_id d l _)).mpr (cubeSides_map_ι j z)

/-- A side of the cell, as a face of the pair index. -/
theorem cornerToSwitch_sidesInCell {d : (Fin (j + 2) → SimplexCategory)ᵒᵖ}
    {l : SimplexCategoryᵒᵖ}
    (z : (((cube j).obj
      (faceTrace Local.cornerBoundary squareFace squareFace_mem).toDiagram).obj d).obj l) :
    (((cornerToSwitch j).app d).app l
        ((((cube j).map (faceTraceMap Local.cornerBoundary squareFace squareFace_mem)).app d).app l
          z)).1 = squarePair j (((sidesInCell j).app d).app l z).down := by
  let T := faceTrace Local.cornerBoundary squareFace squareFace_mem
  have hc : (cube j).map squareTrace ≫ (cube j).map (shape Local.cornerBoundary).ι ≫
        (cubeCorep j Local.pairIndex).hom =
      (cube j).map T.ι ≫ (cubeCorep j _).hom ≫
        mapSpace.corepMap ((planeIndex j).op.map squareFace) := by
    rw [← Values.cube_map_corepMap, ← Functor.map_comp_assoc, ← Functor.map_comp_assoc]
    rfl
  refine (congr_hom_app_app hc d l z).trans ?_
  refine congrArg (fun t ↦ (planeIndex j).op.map squareFace ≫ t)
    ((congrArg (((cubeCorep j _).hom.app d).app l)
      (congr_hom_app_app (squareCell j).inv_hom_id d l _).symm).trans ?_)
  exact congr_hom_app_app
    (cubeCorep j (CobordismLow.DimensionTwo.DualPart.cellIndex 1 1)).inv_hom_id d l _

section Motion

variable (x) (s : Bool) {r : Bool}
  {u : ∀ i, Fin ((cubeIndex (j + 2) i).len + 1) ↪o Fin ((rowIndex j i).len + 1)}
  (hu : IsExtremumBox r u) {S : Faces (rowIndex j)}
  (hS : S ≤ CobordismLow.Local.hullBoundary 1 (rowIndex j))
  (hmeet : ∀ G, CobordismLow.Local.embFace (q := cubeIndex (j + 2)) u
      (Function.Embedding.refl (Fin 1)) G ∈ S ↔
    G ∈ CobordismLow.Local.hullBoundary 1 (cubeIndex (j + 2)))

/-- The part of a row along the edge, in the faces times the edge. -/
def partFaces :
    (shape S).toDiagram ⋙ tensorRight (Δ[1] : SSet.{0}) ⟶
      (halfFaces (j + 1)).toDiagram ⋙ tensorRight (Δ[1] : SSet.{0}) where
  app K :=
    { app := fun M ↦ ↾fun z ↦
        (⟨(((Functor.whiskerRight ((shape S).ι ≫ rowToCut j) (tensorRight Δ[1]) ≫
            cutMotion j r true (r == s)).app K).app M z).1,
          mem_halfFaces_cutMotion r true (r == s) _
            (not_surjective_or_not_meetsExtremum hu hS (fun G ↦ (hmeet G).1) z.1.1 z.1.2)⟩,
          (((Functor.whiskerRight ((shape S).ι ≫ rowToCut j) (tensorRight Δ[1]) ≫
            cutMotion j r true (r == s)).app K).app M z).2)
      naturality := fun M M' f ↦ by
        ext z : 3
        have h := ConcreteCategory.congr_hom (((Functor.whiskerRight ((shape S).ι ≫ rowToCut j)
          (tensorRight Δ[1]) ≫ cutMotion j r true (r == s)).app K).naturality f) z
        exact Prod.ext (Subtype.ext (congrArg Prod.fst h :)) (congrArg Prod.snd h :) }
  naturality K K' a := by
    ext M z : 4
    have h := ConcreteCategory.congr_hom (NatTrans.congr_app ((Functor.whiskerRight
      ((shape S).ι ≫ rowToCut j) (tensorRight Δ[1]) ≫
        cutMotion j r true (r == s)).naturality a) M) z
    exact Prod.ext (Subtype.ext (congrArg Prod.fst h :)) (congrArg Prod.snd h :)

/-- It is the part of the row along the edge. -/
theorem partFaces_facesShifted :
    partFaces s hu hS hmeet ≫ facesShifted (halfLower (j + 1)).ι =
      partMotion hu (r == s) hS hmeet true :=
  rfl

include hmeet in
/-- The sides of the cell lie in the part. -/
theorem sidesInCell_extremumBox_mem {d : (Fin (j + 2) → SimplexCategory)ᵒᵖ}
    {l : SimplexCategoryᵒᵖ}
    (z : (((cube j).obj
      (faceTrace Local.cornerBoundary squareFace squareFace_mem).toDiagram).obj d).obj l) :
    (shape S).Mem (((sidesInCell j ≫ extremumBox u).app d).app l z) :=
  (congrArg (shape S).Mem (congr_hom_app_app (extremumBoxBoundary_ι hmeet) d l
    ⟨((sidesInCell j).app d).app l z, sidesInCell_mem z⟩)).mp
      (((extremumBoxBoundary hmeet).app d).app l
        ⟨((sidesInCell j).app d).app l z, sidesInCell_mem z⟩).2

/-- The sides of the cell, in the part. -/
def traceInPart :
    (cube j).obj (faceTrace Local.cornerBoundary squareFace squareFace_mem).toDiagram ⟶
      (shape S).toDiagram :=
  Sub.lift (sidesInCell j ≫ extremumBox u) (shape S) fun z ↦ sidesInCell_extremumBox_mem hmeet z

/-- It is that of the box. -/
theorem traceInPart_ι :
    traceInPart hmeet ≫ (shape S).ι = sidesInCell j ≫ extremumBox u :=
  Sub.lift_ι _ _ _

/-- **On the sides of the cell the sliding ends are those of the moving row.** -/
theorem traceInPart_faceEnds (a : (signedTurns (j + 1)) _⦋0⦌)
    (ha : IsAligned (signedTurnsVal a (ExtSimplex.vertex 0)).1)
    (hs : axisStart (signedTurnsVal a (ExtSimplex.vertex 0)).1 = signOf s) :
    Functor.whiskerRight (traceInPart hmeet) (tensorRight Δ[1]) ≫ partFaces s hu hS hmeet ≫
        insertAt _ a ≫ faceEnds (j + 1) =
      Functor.whiskerRight ((cube j).map
          (faceTraceMap Local.cornerBoundary squareFace squareFace_mem)) (tensorRight Δ[1]) ≫
        cornerFamily r s := by
  refine diagram_hom_ext fun K L z ↦ ?_
  refine faceEnds_eq_cornerSlide r s a ha hs (((sidesInCell j).app K).app L z.1)
    (((cornerToSwitch j).app K).app L ((((cube j).map
      (faceTraceMap Local.cornerBoundary squareFace squareFace_mem)).app K).app L z.1), z.2)
    (cornerToSwitch_sidesInCell z.1) _ ?_
  refine congrArg (fun g ↦ ((cutMotion j r true (r == s)).app K).app L (g, z.2)) ?_
  exact congr_hom_app_app (cellBox_rowToCut j hu) K L (((sidesInCell j).app K).app L z.1)

variable {g : (mapSpace (lowerFaces (j + 1)).toDiagram
    (Canon.InjectiveReplacement.obj (C : Local.Diagram (j + 2)))) _⦋0⦌}
  (v : (pullback (forgetSign 0 (j + 1))
    (cappedTurn (j + 1) (Canon.InjectiveReplacement.obj C)) : SSet.{0}) _⦋0⦌)
  (w : (pullback (alignedBoundary x s ≫ basedShapeTrace (targetPlane (C : Local.Diagram (j + 2)) x)
      (targetPoint (C : Local.Diagram (j + 2)) x) cornerBase_le_boundary squareFace squareFace_mem)
      (basedFaceBoundary (targetPlane (C : Local.Diagram (j + 2)) x)
        (targetPoint (C : Local.Diagram (j + 2)) x) cornerBase_le_boundary squareFace
        squareFace_mem) : SSet.{0}) _⦋0⦌)

include hu hS hmeet in
/-- **The corner at the end of the moving row is the based square**, when the moving values are
read from the configurations of the based square and have its cap at the start. -/
theorem mk_cubeMaps_eq_of_motion
    (hv : twoColouredAt v = (pullback.fst _ _ ≫ configToColours _ x ≫
      constFibreι (timedEmpty (basePlanes (j + 1) Bool)) x).app _ w)
    (hcap : (mapSpace.precomp (lowerMinimum (j + 1)) _).app _ g =
      (pullback.snd _ _ ≫ squareToCell _ _).app _ w)
    (hg : (mapSpace.precomp (facesShifted (halfLower (j + 1)).ι) _).app _ g =
      (shapeReading (forgetSign 0 (j + 1)) (Canon.InjectiveReplacement.obj C)
        (faceEnds (j + 1))).app _ v)
    (ha : IsAligned (signedTurnsVal
      ((pullback.fst (forgetSign 0 (j + 1))
        (cappedTurn (j + 1) (Canon.InjectiveReplacement.obj C))).app _ v)
      (ExtSimplex.vertex 0)).1)
    (hs : axisStart (signedTurnsVal
      ((pullback.fst (forgetSign 0 (j + 1))
        (cappedTurn (j + 1) (Canon.InjectiveReplacement.obj C))).app _ v)
      (ExtSimplex.vertex 0)).1 = signOf s)
    {G : (mapSpace (mapSpace.corep (op (rowIndex j)) ⋙ tensorRight (Δ[1] : SSet.{0}))
      (Canon.InjectiveReplacement.obj (C : Local.Diagram (j + 2)))) _⦋0⦌}
    (hpart : (mapSpace.precomp (Functor.whiskerRight (shape S).ι (tensorRight Δ[1])) _).app _ G =
      (mapSpace.precomp (partMotion hu (r == s) hS hmeet true) _).app _ g)
    (hbox : (mapSpace.precomp (extremumBox u ≫ insertAt _ (edgeVertex 0)) _).app _ G =
      (mapSpace.precomp (lowerMinimum (j + 1)) _).app _ g)
    (o : (mapSpace ((cube j).obj (shape Local.pairCorner).toDiagram)
      (Canon.InjectiveReplacement.obj (C : Local.Diagram (j + 2)))) _⦋0⦌)
    (hgrid : (mapSpace.precomp ((cube j).map (shapeMap Local.cornerBoundary_le)) _).app _ o =
      (mapSpace.precomp (insertAt _ (edgeVertex 1) ≫ cornerFamily r s) _).app _ (twoColouredAt v))
    (hcell : (mapSpace.precomp (cornerCell j) _).app _ o =
      (mapSpace.precomp (extremumBox u ≫ insertAt _ (edgeVertex 1)) _).app _ G) :
    SSet.π₀.mk ((cubeMaps j _ _).hom.app (op ⦋0⦌) o) =
      SSet.π₀.mk ((toBasedCorner x (alignedBoundary x s) ≫ pullback.fst _ _ ≫
        mapSpace.postcomp _ (basedPlaneIncl j _ _)).app (op ⦋0⦌) w) := by
  obtain ⟨ψ, hψ⟩ := Canon.mapSpace.ofHom_surjective (twoColouredAt v)
  obtain ⟨G', rfl⟩ := Canon.mapSpace.ofHom_surjective G
  let b := familyEdge (cornerFamily r s ≫ ψ)
  let c := familyEdge (Functor.whiskerRight (extremumBox u) (tensorRight Δ[1]) ≫ G')
  have hb : ∀ i, mapSpace.ofHom (insertAt _ (edgeVertex i) ≫ cornerFamily r s ≫ ψ) =
      (mapSpace.precomp (insertAt _ (edgeVertex i) ≫ cornerFamily r s) _).app _
        (twoColouredAt v) := fun i ↦ by
    rw [← hψ, Canon.mapSpace.precomp_ofHom, Category.assoc]
  have hc : ∀ i, mapSpace.ofHom (insertAt _ (edgeVertex i) ≫
      Functor.whiskerRight (extremumBox u) (tensorRight Δ[1]) ≫ G') =
      (mapSpace.precomp (extremumBox u ≫ insertAt _ (edgeVertex i)) _).app _
        (mapSpace.ofHom G') := fun i ↦ by
    rw [Canon.mapSpace.precomp_ofHom, ← Category.assoc (insertAt _ (edgeVertex i)),
      Local.whiskerRight_insertAt]
  have key : Functor.whiskerRight ((cube j).map
        (faceTraceMap Local.cornerBoundary squareFace squareFace_mem)) (tensorRight Δ[1]) ≫
        cornerFamily r s ≫ ψ =
      Functor.whiskerRight (sidesInCell j) (tensorRight Δ[1]) ≫
        Functor.whiskerRight (extremumBox u) (tensorRight Δ[1]) ≫ G' := by
    have h := congrArg
      ((mapSpace.precomp (Functor.whiskerRight (traceInPart hmeet) (tensorRight Δ[1])) _).app _)
      hpart
    rw [← partFaces_facesShifted s hu hS hmeet] at h
    simp only [Canon.mapSpace.precomp_comp, NatTrans.comp_app_apply] at h
    rw [hg, shapeReading_app_vertex, ← hψ] at h
    simp only [Canon.mapSpace.precomp_ofHom] at h
    have h' := Canon.mapSpace.ofHom_injective h
    rw [← Category.assoc, ← Functor.whiskerRight_comp, traceInPart_ι] at h'
    rw [← Category.assoc (Functor.whiskerRight (sidesInCell j) _), ← Functor.whiskerRight_comp]
    refine Eq.trans ?_ h'.symm
    rw [← reassoc_of% traceInPart_faceEnds s hu hS hmeet _ ha hs]
    simp only [Category.assoc]
  rw [← basedCorner_plane, NatTrans.comp_app_apply, ← SSet.mapπ₀_mk, ← SSet.mapπ₀_mk]
  refine congrArg _ (mk_eq_of_cornerEdges _ _
    (SSet.Edge.mk b.edge (b.src_eq.trans ?_) (b.tgt_eq.trans ((hb 1).trans hgrid.symm)))
    (SSet.Edge.mk c.edge (c.src_eq.trans ?_) (c.tgt_eq.trans ((hc 1).trans hcell.symm)))
    key).symm
  · rw [hb 0, hv, ← NatTrans.comp_app_apply (basedCornerMaps x (alignedBoundary x s)),
      basedCorner_boundary, alignedBoundary_cube]
    simp only [NatTrans.comp_app_apply]
    exact constFibre_cornerFamily_zero r s _
  · rw [hc 0, hbox, hcap, ← NatTrans.comp_app_apply (basedCornerMaps x (alignedBoundary x s)),
      basedCorner_cell]

end Motion

end TangleGeneral.DimensionOne
