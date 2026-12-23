import Canon.TangleGeneral.DimensionOne.Proofs.BaseValues.AlignedCaps
import Canon.TangleGeneral.DimensionOne.Proofs.BaseValues.AlignedRow
import Canon.TangleGeneral.DimensionOne.Proofs.BaseValues.Configurations
import Canon.TangleGeneral.DimensionOne.Proofs.BaseValues.CornerSwitch
import Canon.TangleGeneral.Slices.Proofs.RegularStrict
import Canon.TangleGeneral.Values.Proofs.Pointed.CubeFaces

/-!
# Configurations at an aligned turn as based boundary data

The row of the two ends of a minimum at an aligned turn, switched on at the upper index of time,
is a configuration over the cube on the boundary of the corner which is empty over the base.  So
maps out of configurations constant at an object on the empty ones give based maps out of the
boundary of the corner, and the values of these at the short edges are, up to homotopy, the values
in the two colours.

## Main definitions

* `TangleGeneral.DimensionOne.endValue`: the value at a configuration at the index of the cell.
* `TangleGeneral.DimensionOne.alignedBoundary`: **configurations as based boundary data.**

## Main results

* `TangleGeneral.DimensionOne.isHomotopic_alignedBoundary_left`,
  `isHomotopic_alignedBoundary_right`: **the short edges are the colours.**
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits
open HigherCat (NUpleSimplicialSpace)
open CobordismLow (Local.pairIndex Local.cornerBoundary)
open Canon (mapSpace)
open TangleGeneral.Pointed (constPoint)
open TangleGeneral.Values (IsConstant cube cubeSides cubeCorep planeIndex shape cornerBase
  basedOn basedRestrict cornerBase_le_boundary targetPlane targetPoint basedPlane basedPoint
  topEdge cubeBasedIso toPointedMaps labelledFace faceMap faceTrace basedEdgeToEnd basedFaceEval
  constVertex)

attribute [local instance] RealGrassmannian.topology

noncomputable section

namespace TangleGeneral.DimensionOne

section Bridge

/-- Equal maps of diagrams are equal at every simplex. -/
theorem congr_hom_app_app {N : ℕ} {A B : Local.Diagram N} {φ ψ : A ⟶ B} (h : φ = ψ)
    (d : (Fin N → SimplexCategory)ᵒᵖ) (l : SimplexCategoryᵒᵖ) (z : (A.obj d).obj l) :
    (φ.app d).app l z = (ψ.app d).app l z := by
  rw [h]

variable {N : ℕ} {C : Local.Diagram N} (x : NUpleSimplicialSpace.Obj C) {W W' : Local.Diagram N}

/-- Maps constant at an object on a part, as based maps into the replacement. -/
abbrev basedOfConst (S : Local.Sub W) :
    constFibre S.ι x ⟶ basedOn S (Canon.InjectiveReplacement.obj C)
      (imageObj (Canon.InjectiveReplacement.unit C) x) :=
  (pullback.congrHom rfl (Slices.constPoint_eq_const S.toDiagram C x)).hom

/-- They are the same maps. -/
theorem basedOfConst_fst (S : Local.Sub W) :
    basedOfConst x S ≫ pullback.fst _ _ = constFibreι S.ι x :=
  (pullback.lift_fst _ _ _).trans (Category.comp_id _)

/-- They are the pointed maps. -/
theorem basedOfConst_toPointedMaps (S : Local.Sub W) :
    basedOfConst x S ≫ toPointedMaps S C x = toPointedMapSpace x S.ι := by
  rw [toPointedMaps, toPointedMapSpace, ← Category.assoc, HigherCat.hoPullback.comp_lift,
    HigherCat.hoPullback.lift_map]
  refine HigherCat.hoPullback.lift_congr _ ?_ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
  rw [basedOfConst_fst]

/-- They commute with restriction. -/
theorem basedOfConst_restrict (g : W' ⟶ W) {S : Local.Sub W} {S' : Local.Sub W'}
    (h : ∀ {d : (Fin N → SimplexCategory)ᵒᵖ} {l : SimplexCategoryᵒᵖ} (z : (W'.obj d).obj l),
      S'.Mem z → S.Mem ((g.app d).app l z)) :
    basedOfConst x S ≫ basedRestrict g h (Canon.InjectiveReplacement.obj C)
        (imageObj (Canon.InjectiveReplacement.unit C) x) =
      constFibreMap (Local.Sub.lift (S'.ι ≫ g) S fun z ↦ h z.1 z.2) g
        (Local.Sub.lift_ι _ _ _).symm x ≫ basedOfConst x S' := by
  refine pullback.hom_ext ?_ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
  simp only [Category.assoc, pullback.lift_fst]
  rw [reassoc_of% basedOfConst_fst, basedOfConst_fst]
  exact (constFibreMap_ι _ _ _ x).symm

end Bridge

section Cell

variable {k : ℕ} {P : Type} [TopologicalSpace P]
  {a : C(P, RealGrassmannian (0 + k) (EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + 0))))}

/-- The diagram of an index, as the corepresented one. -/
def representableToCorep (R : Fin (k + (0 + 1)) → SimplexCategory) :
    HigherCat.representable.{0} R ⟶ mapSpace.corep (op R) where
  app _ := { app := fun _ ↦ ↾fun f ↦ f.down.op, naturality := fun _ _ _ ↦ rfl }
  naturality _ _ _ := rfl

/-- A map out of the diagram of an index is that of its value at the index. -/
theorem eq_representableToCorep_elementPointMap {R : Fin (k + (0 + 1)) → SimplexCategory}
    (v : HigherCat.representable.{0} R ⟶ timedLabelled a) :
    v = representableToCorep R ≫ elementPointMap ((v.app (op R)).app (op ⦋0⦌) ⟨𝟙 R⟩) := by
  refine diagram_hom_ext fun K L f ↦ ?_
  refine Eq.trans ?_ (elementPointMap_apply _ _).symm
  have e₁ := ConcreteCategory.congr_hom
    ((v.app (op R)).naturality (SimplexCategory.const L.unop ⦋0⦌ 0).op) ⟨𝟙 R⟩
  have e₂ := ConcreteCategory.congr_hom (NatTrans.congr_app (v.naturality f.down.op) L) ⟨𝟙 R⟩
  exact (congrArg (fun t ↦ (v.app K).app L t)
    (ULift.down_injective (Category.comp_id f.down).symm)).trans (e₂.trans
      (congrArg (fun t ↦ ((timedLabelled a).map f.down.op).app L t) e₁))

/-- The faces constant in a direction of space. -/
def constantPart (R : Fin (k + (0 + 1)) → SimplexCategory) : Local.Sub (mapSpace.corep (op R)) :=
  Local.Sub.ofMem (fun {_ _} f ↦ IsSpaceConstant f) (fun _ _ h ↦ h) fun g _ _ h ↦ h.comp g

/-- Every one of them is constant in a direction of space. -/
theorem hasConstant_constantPart (R : Fin (k + (0 + 1)) → SimplexCategory) :
    HasConstant (constantPart R) :=
  fun _ h ↦ h

/-- The boundary of the cell of a point, among the faces constant in a direction of space. -/
def pointBoundary (k : ℕ) :
    HigherCat.representableBoundary.{0} (HigherCat.cellIndex (k + (0 + 1)) k) ⟶
      (constantPart (HigherCat.cellIndex (k + (0 + 1)) k)).toDiagram :=
  Local.Sub.lift (HigherCat.representableBoundaryι _ ≫ representableToCorep _) _ fun z ↦ by
    obtain ⟨i, hi, h⟩ := (HigherCat.mem_cubeBoundary_iff _).1 z.2
    refine ⟨⟨i, hi⟩, ?_⟩
    have h1 : (HigherCat.cellIndex (k + (0 + 1)) k i).len = 1 := by
      simp [HigherCat.cellIndex, hi]
    have h' := (Values.not_surjective_iff_isConstant h1 _ rfl).1 h
    exact h'

/-- It is the boundary of the cell. -/
theorem pointBoundary_ι (k : ℕ) :
    pointBoundary k ≫ (constantPart (HigherCat.cellIndex (k + (0 + 1)) k)).ι =
      HigherCat.representableBoundaryι _ ≫ representableToCorep _ :=
  rfl

variable {C : NUpleSimplicialSpace.{0} (k + (0 + 1))} (x : C.Obj)

/-- **The value at a configuration at the index of the cell of a point.** -/
abbrev endValue (w : ((timedLabelled a).obj (op (HigherCat.cellIndex (k + (0 + 1)) k))) _⦋0⦌) :
    constFibre (timedEmpty a) x ⟶
      constFibre (HigherCat.representableBoundaryι.{0} (HigherCat.cellIndex (k + (0 + 1)) k)) x :=
  elementValue (hasConstant_constantPart _) x w ≫
    constFibreMap (pointBoundary k) (representableToCorep _) (pointBoundary_ι k).symm x

/-- The map of the value at a configuration. -/
theorem endValue_ι (w : ((timedLabelled a).obj (op (HigherCat.cellIndex (k + (0 + 1)) k))) _⦋0⦌) :
    endValue x w ≫ constFibreι _ x =
      constFibreι _ x ≫ mapSpace.precomp (representableToCorep _ ≫ elementPointMap w) _ := by
  rw [Category.assoc, constFibreMap_ι, constFibreMap_ι_assoc, ← Canon.mapSpace.precomp_comp]

/-- The values at the ends of an edge are homotopic. -/
theorem isHomotopic_endValue
    (w : ((timedLabelled a).obj (op (HigherCat.cellIndex (k + (0 + 1)) k))) _⦋1⦌) :
    Canon.IsHomotopic
      (endValue x (((timedLabelled a).obj _).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op w))
      (endValue x (((timedLabelled a).obj _).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op w)) :=
  (isHomotopic_elementValue (hasConstant_constantPart _) x w).postcomp _

/-- **The value in a colour** is that at the framed point with this colour. -/
theorem colourValue_eq_endValue (b : Bool) :
    colourValue (timedBoundary_timedEmpty (basePlanes k Bool)) x b =
      endValue x (((timedPointFamily (basePlanes k Bool)).app _).app (op ⦋0⦌)
        (⟨𝟙 _⟩, boolVertex b)) := by
  refine (cancel_mono (constFibreι _ x)).1 ?_
  rw [endValue_ι]
  refine (congrArg (· ≫ _) (boundaryFamilies_evVertex _ _ _ (boolVertex b) x)).trans
    ((constFibreMap_ι _ _ _ x).trans ?_)
  exact congrArg (fun v ↦ constFibreι _ x ≫ mapSpace.precomp v _)
    (eq_representableToCorep_elementPointMap
      (Local.insertAt _ (boolVertex b) ≫ timedPointFamily (basePlanes k Bool)))

end Cell

variable (j : ℕ)

/-- The pair index onto the index of a row: the first two vertices of the first direction
together, and the time forgotten. -/
def rowDegen : (planeIndex j).obj Local.pairIndex ⟶ alignedRowIndex j := fun i ↦
  SimplexCategory.Hom.mk
    { toFun := fun v ↦ ⟨if (i : ℕ) = j then v - 1 else if (i : ℕ) < j then v else 0, by
        have h₁ := len_alignedRowIndex j i
        have h₂ := Values.len_planeIndex j Local.pairIndex i
        have h₃ : (Local.pairIndex 0).len = 3 := rfl
        have := v.isLt
        split_ifs at * <;> omega⟩
      monotone' := fun v w h ↦ by
        have := Fin.le_def.1 h
        rw [Fin.le_def]
        dsimp only
        split_ifs <;> omega }

/-- The row of the two ends on the pair index. -/
def pairRow (s : Bool) : ((timedLabelled (basePlanes (j + 1) Bool)).obj
    (op ((planeIndex j).obj Local.pairIndex))) _⦋0⦌ :=
  ((timedLabelled (basePlanes (j + 1) Bool)).map (rowDegen j).op).app (op ⦋0⦌) (alignedRow j s)

variable {j} {C : NUpleSimplicialSpace.{0} (j + 1 + (0 + 1))} (x : C.Obj)

/-- Based maps out of the boundary of the corner, as boundary data. -/
abbrev cornerData :
    basedOn cornerPart (targetPlane (C : Local.Diagram (j + 2)) x)
        (targetPoint (C : Local.Diagram (j + 2)) x) ⟶
      boundaryData (C := (C : Local.Diagram (j + 2))) x :=
  pullback.map _ _ _ _ (𝟙 _) (𝟙 _)
    (mapSpace.precomp (Local.Sub.lift (Values.shapeMap cornerBase_le_boundary) cornerPart
      fun z ↦ z.2) (targetPlane C x))
    (by
      rw [Category.id_comp, ← Canon.mapSpace.precomp_comp]
      exact congrArg (mapSpace.precomp · _) (Local.Sub.lift_ι _ _ _))
    (by rw [Category.id_comp, Values.const_constVertex_precomp])

/-- **Values on configurations as based boundary data.** -/
def alignedData (s : Bool) :
    constFibre (timedEmpty (basePlanes (j + 1) Bool)) x ⟶
      boundaryData (C := (C : Local.Diagram (j + 2))) x :=
  switchValue (pairRow j s) x ≫
    constFibreMap (Local.Sub.lift ((cubeSides j cornerPart).ι ≫ cornerToSwitch j) _
      fun z ↦ cornerToSwitch_mem z.1 z.2) (cornerToSwitch j) (Local.Sub.lift_ι _ _ _).symm x ≫
    basedOfConst x (cubeSides j cornerPart) ≫
    (cubeBasedIso j cornerPart _ _).inv ≫
    cornerData x

/-- **Configurations over an object at an aligned turn, as based boundary data.** -/
def alignedBoundary (s : Bool) :
    pointedConfigurations (timedEmpty (basePlanes (j + 1) Bool)) x ⟶
      boundaryData (C := (C : Local.Diagram (j + 2))) x :=
  configToColours (timedEmpty (basePlanes (j + 1) Bool)) x ≫ alignedData x s

variable (f : op Local.pairIndex ⟶ op (CobordismLow.DimensionTwo.DualPart.cellIndex 1 0))
  (hf : labelledFace f ∈ Local.cornerBoundary)
  (hS : ∀ {J : (Fin 2 → SimplexCategory)ᵒᵖ} {l : SimplexCategoryᵒᵖ}
    (u : ((mapSpace.corep (op (CobordismLow.DimensionTwo.DualPart.cellIndex 1 0))).obj J).obj l),
    (faceTrace cornerBase f hf).Mem u ↔ IsConstant (u.unop 0))

/-- The index of the cell, over an edge of the boundary of the corner. -/
abbrev edgeInPair : op ((planeIndex j).obj Local.pairIndex) ⟶
    op (HigherCat.cellIndex (j + 1 + (0 + 1)) (j + 1)) :=
  (planeIndex j).op.map f ≫ (eqToHom (Values.planeIndex_edge j).symm).op

/-- A short edge of the data is the value at the face of the row over it. -/
theorem alignedData_edge (s : Bool) (hon : IsOn (k := j + 1) (edgeInPair f)) :
    alignedData x s ≫
      basedFaceEval (targetPlane C x) (targetPoint C x) cornerBase_le_boundary f hf ≫
        basedEdgeToEnd j _ hS C x =
      endValue x (((timedLabelled (basePlanes (j + 1) Bool)).map (edgeInPair f)).app (op ⦋0⦌)
          (pairRow j s)) ≫
        toPointedMapSpace x (HigherCat.representableBoundaryι
          (HigherCat.cellIndex (j + 1 + (0 + 1)) (j + 1))) := by
  have hmem : ∀ {d : (Fin 2 → SimplexCategory)ᵒᵖ} {l : SimplexCategoryᵒᵖ}
      (u : ((mapSpace.corep (op (CobordismLow.DimensionTwo.DualPart.cellIndex 1 0))).obj d).obj l),
      (faceTrace cornerBase f hf).Mem u → cornerPart.Mem (((faceMap f hf).app d).app l u) :=
    fun u hu ↦ hu
  have h₀ : cornerData x ≫
        basedFaceEval (targetPlane C x) (targetPoint C x) cornerBase_le_boundary f hf =
      basedRestrict (faceMap f hf) hmem (targetPlane C x) (targetPoint C x) :=
    pullback.hom_ext (by
      rw [Category.assoc]
      erw [pullback.lift_fst, pullback.lift_fst_assoc, pullback.lift_fst]
      rw [Category.comp_id]) (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
  simp only [alignedData, basedEdgeToEnd, Category.assoc]
  rw [reassoc_of% h₀, reassoc_of% Values.cubeBasedIso_restrict j (faceMap f hf) hmem,
    Iso.inv_hom_id_assoc, reassoc_of% basedOfConst_restrict,
    reassoc_of% basedOfConst_toPointedMaps]
  refine (congrArg (fun t ↦ _ ≫ _ ≫ _ ≫ t) (constFibreMap_toPointedMapSpace x
    (Values.boundaryCell j _ hS) (Values.cubeCell j).hom rfl).symm).trans ?_
  simp only [← Category.assoc]
  refine congrArg (· ≫ toPointedMapSpace x _) ?_
  refine (cancel_mono (constFibreι _ x)).1 ?_
  refine Eq.trans ?_ (endValue_ι x _).symm
  simp only [Category.assoc]
  refine (congrArg (fun t ↦ _ ≫ _ ≫ _ ≫ t) (constFibreMap_ι _ _ _ x)).trans ?_
  refine (congrArg (fun t ↦ _ ≫ _ ≫ t) (constFibreMap_ι_assoc _ _ _ x _)).trans ?_
  refine (congrArg (fun t ↦ _ ≫ t) (constFibreMap_ι_assoc _ _ _ x _)).trans ?_
  refine (constFibreMap_ι_assoc _ _ _ x _).trans ?_
  refine congrArg (constFibreι _ x ≫ ·) ?_
  simp only [← Canon.mapSpace.precomp_comp]
  refine congrArg (fun v ↦ mapSpace.precomp v _) ?_
  refine (eq_representableToCorep_elementPointMap _).trans ?_
  refine congrArg (fun z ↦ representableToCorep _ ≫ elementPointMap z) ?_
  let y : ((switchPart (k := j + 1) ((planeIndex j).obj Local.pairIndex)).toDiagram.obj
      (op (HigherCat.cellIndex (j + 1 + (0 + 1)) (j + 1)))).obj (op ⦋0⦌) :=
    ⟨edgeInPair f, Or.inl hon⟩
  have hc : (cube j).map (faceMap f hf) ≫ (cube j).map (shape Local.cornerBoundary).ι ≫
        (cubeCorep j Local.pairIndex).hom =
      (cubeCorep j _).hom ≫ mapSpace.corepMap ((planeIndex j).op.map f) := by
    rw [← Functor.map_comp_assoc]
    exact Values.cube_map_corepMap j f
  have hy : ((((Values.cubeCell j).hom ≫ (cube j).map (faceMap f hf)) ≫ cornerToSwitch j).app
      (op (HigherCat.cellIndex (j + 1 + (0 + 1)) (j + 1)))).app (op ⦋0⦌) ⟨𝟙 _⟩ = y := by
    refine Subtype.ext ?_
    have e := ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app
      (congrArg ((Values.cubeCell j).hom ≫ ·) hc)
      (op (HigherCat.cellIndex (j + 1 + (0 + 1)) (j + 1)))) (op ⦋0⦌)) ⟨𝟙 _⟩
    refine e.trans (congrArg (fun t ↦ (planeIndex j).op.map f ≫ t) ?_)
    refine (congr_hom_app_app (cubeCorep j
      (CobordismLow.DimensionTwo.DualPart.cellIndex 1 0)).inv_hom_id _ _ _).trans
      (congrArg Quiver.Hom.op (Category.id_comp _))
  refine (congrArg ((switchMap (pairRow j s)).app _ |>.app (op ⦋0⦌)) hy).trans ?_
  refine (switchAt_of_isOn _ y hon).trans ?_
  refine (elementPointMap_apply _ _).trans ?_
  exact congrArg (((timedLabelled _).map _).app _)
    ((congrArg (fun t ↦ (((timedLabelled (basePlanes (j + 1) Bool)).obj _).map t) (pairRow j s))
      (congrArg Quiver.Hom.op (SimplexCategory.eq_const_of_zero (𝟙 ⦋0⦌)).symm)).trans
        (((timedLabelled (basePlanes (j + 1) Bool)).obj _).map_id_apply _ _))

/-- The face of the row over a short edge. -/
theorem map_edgeInPair_pairRow (s upper : Bool)
    (hlo : ((f.unop 0).toOrderHom 0 : ℕ) = (bif upper then 2 else 1))
    (hhi : ((f.unop 0).toOrderHom 1 : ℕ) = (bif upper then 3 else 2)) :
    ((timedLabelled (basePlanes (j + 1) Bool)).map (edgeInPair f)).app (op ⦋0⦌) (pairRow j s) =
      ((timedLabelled (basePlanes (j + 1) Bool)).map (shortFace j upper).op).app (op ⦋0⦌)
        (alignedRow j s) := by
  rw [pairRow, ← NatTrans.comp_app_apply, ← Functor.map_comp]
  refine congrArg (fun t ↦ ((timedLabelled (basePlanes (j + 1) Bool)).map t).app (op ⦋0⦌)
    (alignedRow j s)) (Quiver.Hom.unop_inj (funext fun i ↦ ?_))
  refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun q ↦ Fin.ext ?_))
  let e : HigherCat.cellIndex (j + 1 + (0 + 1)) (j + 1) i ⟶
      (planeIndex j).obj (CobordismLow.DimensionTwo.DualPart.cellIndex 1 0) i :=
    (eqToHom (Values.planeIndex_edge j).symm : _ ⟶ _) i
  let q' := e.toOrderHom q
  have hq' : (q' : ℕ) = q := by
    simp only [q', e, Functor.eqToHom_proj]
    exact Values.val_eqToHom _ _
  change (if (i : ℕ) = j then (((planeIndex j).map f.unop i).toOrderHom q' : ℕ) - 1
    else if (i : ℕ) < j then (((planeIndex j).map f.unop i).toOrderHom q' : ℕ) else 0) =
    if (i : ℕ) = j ∧ upper = true then (q : ℕ) + 1 else q
  have hc := len_cellIndex j i
  have hq : (q : ℕ) < (HigherCat.cellIndex (j + 1 + (0 + 1)) (j + 1) i).len + 1 := q.isLt
  by_cases hj : (i : ℕ) = j
  · rw [if_pos hj]
    have hq2 : (q : ℕ) < 2 := by have := hc.trans (if_pos hj.le); omega
    rw [Values.val_planeIndex_map j f.unop i 0 (hj.trans (Nat.add_zero j).symm) q'
      (⟨q, hq2⟩ : Fin 2) hq'.symm]
    obtain h | h : (q : ℕ) = 0 ∨ (q : ℕ) = 1 := by omega
    · rw [show (⟨q, hq2⟩ : Fin 2) = 0 from Fin.ext h]
      refine (congrArg (· - 1) hlo).trans ?_
      cases upper <;> simp [hj, h]
    · rw [show (⟨q, hq2⟩ : Fin 2) = 1 from Fin.ext h]
      refine (congrArg (· - 1) hhi).trans ?_
      cases upper <;> simp [hj, h]
  · rw [if_neg hj]
    refine Eq.trans ?_ (if_neg fun h ↦ hj h.1).symm
    by_cases h : (i : ℕ) < j
    · rw [if_pos h, Values.val_planeIndex_map_far j f.unop i h, hq']
    · rw [if_neg h]
      have := hc.trans (if_neg (by omega))
      omega

/-- The left short edge is at the upper index of time. -/
theorem isOn_topEdge (lo hi : Fin 4) (h : lo ≤ hi) :
    IsOn (k := j + 1) (edgeInPair (j := j) (topEdge lo hi h)) := fun q ↦ by
  change ((((planeIndex j).map _ (Fin.last (j + 1))).toOrderHom _ : Fin _) : ℕ) = 1
  exact Values.val_planeIndex_map j (topEdge lo hi h).unop (Fin.last (j + 1)) 1
    (by simp [Fin.val_last]) _ (0 : Fin 1) (by
      have := (((eqToHom (Values.planeIndex_edge j).symm :
        HigherCat.cellIndex (j + 1 + (0 + 1)) (j + 1) ⟶ _) (Fin.last (j + 1))).toOrderHom q).isLt
      have hl := Values.len_planeIndex j (CobordismLow.DimensionTwo.DualPart.cellIndex 1 0)
        (Fin.last (j + 1))
      have h0 : (CobordismLow.DimensionTwo.DualPart.cellIndex 1 0 1).len = 0 := rfl
      simp [Fin.val_last] at hl this ⊢
      omega)

/-- **The left short edge is, up to homotopy, the colour of the lower end.** -/
theorem isHomotopic_alignedBoundary_left (s : Bool) :
    Canon.IsHomotopic
      (configToColours (timedEmpty (basePlanes (j + 1) Bool)) x ≫
        colourValue (timedBoundary_timedEmpty (basePlanes (j + 1) Bool)) x (!s) ≫
          toPointedMapSpace x (HigherCat.representableBoundaryι
            (HigherCat.cellIndex (j + 1 + (0 + 1)) (j + 1))))
      (alignedBoundary x s ≫ boundaryLeftEnd (C := (C : Local.Diagram (j + 2))) x) := by
  have e : alignedBoundary x s ≫ boundaryLeftEnd (C := (C : Local.Diagram (j + 2))) x = _ :=
    (Category.assoc _ _ _).trans (congrArg
      (configToColours (timedEmpty (basePlanes (j + 1) Bool)) x ≫ ·)
      ((alignedData_edge x _ _ Values.faceTrace_mem_iff_left s
          (isOn_topEdge 1 2 (by decide))).trans
        (congrArg (fun w ↦ endValue x w ≫ toPointedMapSpace x _)
          (map_edgeInPair_pairRow _ s false rfl rfl))))
  rw [e, colourValue_eq_endValue, ← pointSlide_zero j s]
  have h := ((isHomotopic_endValue x (pointSlide j s (!s))).postcomp
    (toPointedMapSpace x _)).precomp (configToColours (timedEmpty (basePlanes (j + 1) Bool)) x)
  rwa [pointSlide_one, show ((!s) == s) = false by cases s <;> rfl] at h

/-- **The right short edge is, up to homotopy, the colour of the upper end.** -/
theorem isHomotopic_alignedBoundary_right (s : Bool) :
    Canon.IsHomotopic
      (configToColours (timedEmpty (basePlanes (j + 1) Bool)) x ≫
        colourValue (timedBoundary_timedEmpty (basePlanes (j + 1) Bool)) x s ≫
          toPointedMapSpace x (HigherCat.representableBoundaryι
            (HigherCat.cellIndex (j + 1 + (0 + 1)) (j + 1))))
      (alignedBoundary x s ≫ boundaryRightEnd (C := (C : Local.Diagram (j + 2))) x) := by
  have e : alignedBoundary x s ≫ boundaryRightEnd (C := (C : Local.Diagram (j + 2))) x = _ :=
    (Category.assoc _ _ _).trans (congrArg
      (configToColours (timedEmpty (basePlanes (j + 1) Bool)) x ≫ ·)
      ((alignedData_edge x _ _ Values.faceTrace_mem_iff_right s
          (isOn_topEdge 2 3 (by decide))).trans
        (congrArg (fun w ↦ endValue x w ≫ toPointedMapSpace x _)
          (map_edgeInPair_pairRow _ s true rfl rfl))))
  rw [e, colourValue_eq_endValue, ← pointSlide_zero j s]
  have h := ((isHomotopic_endValue x (pointSlide j s s)).postcomp
    (toPointedMapSpace x _)).precomp (configToColours (timedEmpty (basePlanes (j + 1) Bool)) x)
  rwa [pointSlide_one, beq_self_eq_true] at h

end TangleGeneral.DimensionOne
