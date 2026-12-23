import Canon.TangleGeneral.DimensionOne.Proofs.BaseValues.AlignedMirrorOld
import Canon.TangleGeneral.DimensionOne.Proofs.Halves.GridOuter
import Canon.TangleGeneral.DimensionOne.Proofs.Halves.FarValue

/-!
# The far value over old data in the grid

The value at the far end of the paths is read from configurations through the outer part of the
shape.  So old data which are read on the grid have it at their long box as soon as the outer part
is the grid there.

## Main results

* `TangleGeneral.DimensionOne.precomp_long_eq_farOuterValue`
* `TangleGeneral.DimensionOne.far_of_gridValues`: the long box of grid data has the far value.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits HigherCat
open CartesianMonoidalCategory (lift)
open CobordismLow.Local (hullBoundary longVertices)
open CobordismGeneral.Generation (cubeBox cubeIndex cubePairIndex)
open TangleGeneral.Generation (relBoundary forgetSign cellIndex_eq_cubeIndex)
open TangleGeneral.Values (Faces shape shapeMap faceBoxBoundary endPart otherEndBoundary)
open Canon (mapSpace)

noncomputable section

namespace TangleGeneral.DimensionOne

variable {j : ℕ} {Z : Local.Diagram (j + 1 + 1)}
  (v : (pullback (forgetSign 0 (j + 1)) (cappedTurn (j + 1) Z) : SSet.{0}) _⦋0⦌)

/-- The part in the last two directions of a face of a box with a cube in front has its vertices
among those of the box. -/
theorem exists_eq_of_mem_lastFace {p : Fin 2 → SimplexCategory} :
    ∀ (j : ℕ) (u : ∀ i, Fin 2 ↪o Fin ((p i).len + 1))
      (G : CobordismLow.Local.Face 1 (cubeIndex (j + 2))) (i : Fin 2) (x : Fin ((p i).len + 1)),
      x ∈ (CobordismGeneral.Generation.lastFace j (CobordismLow.Local.embFace (cubeBox j u)
        (Function.Embedding.refl (Fin 1)) G)).1 i → ∃ y, u i y = x := by
  intro j u
  induction j with
  | zero => exact fun G i x hx ↦ let ⟨y, _, hy⟩ := Finset.mem_map.1 hx; ⟨y, hy⟩
  | succ j ih => exact fun G i x hx ↦ ih (fun i ↦ G.1 i.succ, G.2) i x hx

/-- A face of the long box misses the middle time. -/
theorem notMem_time_long {G : CobordismLow.Local.Face 1 (cubeIndex (j + 2))} :
    (1 : Fin 3) ∉ (CobordismGeneral.Generation.lastFace j (CobordismLow.Local.embFace
      (cubeBox j longVertices) (Function.Embedding.refl (Fin 1)) G)).1 1 := fun h ↦ by
  obtain ⟨y, hy⟩ := exists_eq_of_mem_lastFace j longVertices G 1 _ h
  exact (by decide : ∀ y : Fin 2, (![0, 2] : Fin 2 → Fin 3) y ≠ 1) y hy

/-- **The boundary of the long box lies in the old faces without the box of the minimum.** -/
theorem embFace_long_mem_cubeGridOld (G : CobordismLow.Local.Face 1 (cubeIndex (j + 2)))
    (hG : G ∈ hullBoundary 1 (cubeIndex (j + 2))) :
    CobordismLow.Local.embFace (cubeBox j longVertices) (Function.Embedding.refl (Fin 1)) G ∈
      cubeGridOld j := by
  obtain ⟨hr, h⟩ := (Values.cubeBox_long.2.1 G).2 hG
  exact ⟨hr, h.imp_left fun h ↦
    ⟨⟨h, fun e ↦ notMem_time_long (e.2.2
      (Finset.mem_insert_of_mem (Finset.mem_singleton.2 rfl)))⟩,
      fun e ↦ notMem_time_long (e.2.2
      (Finset.mem_insert_of_mem (Finset.mem_singleton.2 rfl)))⟩⟩

/-- **The boundary of the long box lies in the mirrored old faces without that box.** -/
theorem embFace_long_mem_cubeGridMirrorOld (G : CobordismLow.Local.Face 1 (cubeIndex (j + 2)))
    (hG : G ∈ hullBoundary 1 (cubeIndex (j + 2))) :
    CobordismLow.Local.embFace (cubeBox j longVertices) (Function.Embedding.refl (Fin 1)) G ∈
      cubeGridMirrorOld j := by
  obtain ⟨hr, h⟩ := (Values.cubeBox_mirrorLong.2.1 G).2 hG
  exact ⟨hr, h.imp_left fun h ↦
    ⟨⟨h, fun e ↦ notMem_time_long (e.2.2
      (Finset.mem_insert_of_mem (Finset.mem_singleton.2 rfl)))⟩,
      fun e ↦ notMem_time_long (e.2.2
      (Finset.mem_insert_of_mem (Finset.mem_singleton.2 rfl)))⟩⟩

variable {s S : Faces (cubePairIndex j)} (h : s ≤ S) {r : Bool}
  (hs : shape s ≤ gridPart (j := j) (cubePairIndex j) r)
  (hR : IsGridIndex (j := j) (cubePairIndex j)) (col : Fin 3 → Bool)

/-- **The far value at the long box of old data.**  If old data are the grid read at the
configurations on faces holding the boundary of the long box, and the outer part at the far end is
the grid there, then the long box of the data has the far value on its boundary. -/
theorem precomp_long_eq_farOuterValue
    (hmem : ∀ G ∈ hullBoundary 1 (cubeIndex (j + 2)),
      CobordismLow.Local.embFace (cubeBox j longVertices) (Function.Embedding.refl (Fin 1)) G ∈ s)
    (o : (mapSpace (shape S).toDiagram Z) _⦋0⦌)
    (ho : (mapSpace.precomp (shapeMap h) Z).app _ o = (mapSpace.precomp (Local.Sub.homOfLE hs ≫
      gridMember r hR col (basePlanes (j + 1) Bool)) Z).app _ (twoColouredAt v))
    (he : cellCorner (cellIndex_eq_cubeIndex j) ≫ faceBoxBoundary (cubeBox j longVertices) hmem ≫
        Local.Sub.homOfLE hs ≫ gridMember r hR col (basePlanes (j + 1) Bool) =
      otherEndBoundary _ 1 ≫ farToOuter (j + 1) ≫ Local.insertAt _
        ((pullback.fst (forgetSign 0 (j + 1)) (cappedTurn (j + 1) Z)).app _ v) ≫
          outerConfigurations (j + 1)) :
    (mapSpace.precomp (cellCorner (cellIndex_eq_cubeIndex j)) Z).app _
        ((mapSpace.precomp (faceBoxBoundary (cubeBox j longVertices) fun G hG ↦ h (hmem G hG))
          Z).app _ o) =
      (mapSpace.precomp (otherEndBoundary _ 1) Z).app _ (farOuterValue v) := by
  have e : faceBoxBoundary (cubeBox j longVertices) (fun G hG ↦ h (hmem G hG)) =
      faceBoxBoundary (cubeBox j longVertices) hmem ≫ shapeMap h := rfl
  rw [farOuterValue, outerReading_app_vertex, e]
  simp only [Canon.mapSpace.precomp_comp, NatTrans.comp_app_apply, ho]
  simpa only [Canon.mapSpace.precomp_comp, NatTrans.comp_app_apply] using
    congrArg (fun f ↦ (mapSpace.precomp f Z).app (op ⦋0⦌) (twoColouredAt v)) he

/-- The boundary of the cell, doubled in time, lies outside the interiors of the halves. -/
theorem mem_halvesBoundary_doubleTime {k : ℕ} {K : (Fin (k + 1) → SimplexCategory)ᵒᵖ}
    {L : SimplexCategoryᵒᵖ}
    (z : ((representableBoundary.{0} (cellIndex (k + 1) (k + 1))).obj K).obj L) :
    (halvesBoundary k).Mem (K := K) (l := L) (ULift.up (z.1.down ≫ doubleTime k)) := by
  obtain ⟨i, hi⟩ := (mem_representableBoundaryPresheaf_iff _).1 z.2
  cases i using Fin.lastCases with
  | last =>
    refine Or.inr fun x y ↦ Fin.ext ?_
    change ((z.1.down (Fin.last k)).toOrderHom x : ℕ) * _ =
      ((z.1.down (Fin.last k)).toOrderHom y : ℕ) * _
    by_contra hne
    refine hi fun u ↦ ?_
    have hu := u.isLt
    have hx := ((z.1.down (Fin.last k)).toOrderHom x).isLt
    have hy := ((z.1.down (Fin.last k)).toOrderHom y).isLt
    have hc : (cellIndex (k + 1) (k + 1) (Fin.last k)).len = 1 := by simp [cellIndex]
    have hne' : ((z.1.down (Fin.last k)).toOrderHom x : ℕ) ≠
        (z.1.down (Fin.last k)).toOrderHom y := fun e ↦ hne (congrArg (· * _) e)
    by_cases hu' : u = (z.1.down (Fin.last k)).toOrderHom x
    exacts [⟨x, hu'.symm⟩, ⟨y, Fin.ext (by omega)⟩]
  | cast i =>
    refine Or.inl ⟨i, fun h ↦ hi fun u ↦ ?_⟩
    have hf : timeFactor k i.castSucc = 1 := if_neg (Fin.castSucc_lt_last i).ne
    obtain ⟨x, hx⟩ := h ⟨(u : ℕ) * timeFactor k i.castSucc, mul_timeFactor_lt k i.castSucc u⟩
    refine ⟨x, Fin.ext ?_⟩
    have hx' : ((z.1.down i.castSucc).toOrderHom x : ℕ) * timeFactor k i.castSucc =
        (u : ℕ) * timeFactor k i.castSucc := congrArg Fin.val hx
    simpa only [hf, mul_one] using hx'

/-- **The boundary of the cell outside the interiors of the halves.** -/
def boundaryToHalves (k : ℕ) :
    representableBoundary.{0} (cellIndex (k + 1) (k + 1)) ⟶ (halvesBoundary k).toDiagram where
  app _ :=
    { app := fun _ ↦ ↾fun z ↦ ⟨ULift.up (z.1.down ≫ doubleTime k), mem_halvesBoundary_doubleTime z⟩
      naturality := fun _ _ _ ↦ rfl }
  naturality _ _ _ := rfl

/-- In the outer part it is the boundary at the near end. -/
theorem boundaryToHalves_halvesToOuter (k : ℕ) :
    boundaryToHalves k ≫ halvesToOuter k = otherEndBoundary _ 1 ≫ farToOuter k := by
  refine diagram_hom_ext fun K L z ↦ Subtype.ext ?_
  exact Prod.ext rfl (SSet.stdSimplex.ext _ _ fun _ ↦ rfl)

/-- The vertices of the long box are the stretched ends of the cell. -/
theorem val_cubeBox_long : ∀ (j : ℕ) (i : Fin (j + 2)) (x : Fin 2),
    (cubeBox j longVertices i x : ℕ) =
      x * (if (i : ℕ) = j + 1 then 2 else 1) * (if (i : ℕ) = j then 3 else 1) := by
  intro j
  induction j with
  | zero => exact fun i x ↦ by fin_cases i <;> fin_cases x <;> rfl
  | succ j ih =>
    intro i x
    induction i using Fin.cases with
    | zero =>
      rw [if_neg (by simp), if_neg (by simp), mul_one, mul_one]
      rfl
    | succ i =>
      simp only [Fin.val_succ, add_left_inj]
      exact ih i x

/-- The cell as the corepresented one keeps the values. -/
theorem val_cellCornerMap {q : Fin (j + 2) → SimplexCategory} (hq : q = cubeIndex (j + 2))
    {K : (Fin (j + 2) → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ}
    (f : ((representable.{0} q).obj K).obj L) (i : Fin (j + 2))
    (x : Fin ((K.unop i).len + 1)) :
    ((((cellCornerMap hq).app K).app L f).unop i).toOrderHom x =
      ((f.down i).toOrderHom x : ℕ) := by
  subst hq
  have e : ((Values.corepToRepresentable _).app K).app L
      (((Values.cellCorep (cubeIndex (j + 2))).app K).app L f) = f :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app
      (IsIso.inv_hom_id (Values.corepToRepresentable (cubeIndex (j + 2)))) K) L) f
  exact congrArg (fun g : ((representable.{0} (cubeIndex (j + 2))).obj K).obj L ↦
    ((g.down i).toOrderHom x : ℕ)) e

/-- In the grid it is the long box. -/
theorem boundaryToHalves_halvesToGrid
    (hmem : ∀ G ∈ hullBoundary 1 (cubeIndex (j + 2)),
      CobordismLow.Local.embFace (cubeBox j longVertices) (Function.Embedding.refl (Fin 1)) G ∈ s) :
    boundaryToHalves (j + 1) ≫ halvesToGrid hR r =
      cellCorner (cellIndex_eq_cubeIndex j) ≫ faceBoxBoundary (cubeBox j longVertices) hmem ≫
        Local.Sub.homOfLE hs := by
  refine diagram_hom_ext fun K L z ↦ Subtype.ext ?_
  have e := ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app
    (cellCorner_ι (cellIndex_eq_cubeIndex j)) K) L) z
  refine Eq.trans ?_ (congrArg (((Values.boxMap (cubeBox j longVertices)).app K).app L) e).symm
  refine Quiver.Hom.unop_inj (funext fun i ↦ SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _
    (funext fun x ↦ Fin.ext ?_)))
  refine Eq.trans ?_ (val_cubeBox_long j i _).symm
  exact congrArg (fun n : ℕ ↦ n * gridFactor i) (congrArg (fun n : ℕ ↦ n * timeFactor (j + 1) i)
    (val_cellCornerMap (cellIndex_eq_cubeIndex j) z.1 i x).symm) |>.trans (by
      simp only [gridFactor, timeFactor, Fin.ext_iff, Fin.val_last]; rfl)

/-- **The long box of grid data has the far value on its boundary**, over an aligned turn with
colours its sign and the opposite in the middle. -/
theorem far_of_gridValues {sgn : Bool}
    (ha : Generation.IsAligned (Generation.signedTurnsVal
      ((pullback.fst (forgetSign 0 (j + 1)) (cappedTurn (j + 1) Z)).app _ v)
        (HigherBord.ExtSimplex.vertex 0)).1)
    (hsgn : sgn = (Generation.signedTurnsVal
      ((pullback.fst (forgetSign 0 (j + 1)) (cappedTurn (j + 1) Z)).app _ v)
        (HigherBord.ExtSimplex.vertex 0)).2)
    (hr : signOf sgn * Generation.axisStart (Generation.signedTurnsVal
      ((pullback.fst (forgetSign 0 (j + 1)) (cappedTurn (j + 1) Z)).app _ v)
        (HigherBord.ExtSimplex.vertex 0)).1 = signOf r)
    (hmem : ∀ G ∈ hullBoundary 1 (cubeIndex (j + 2)),
      CobordismLow.Local.embFace (cubeBox j longVertices) (Function.Embedding.refl (Fin 1)) G ∈ s)
    (o : (mapSpace (shape S).toDiagram Z) _⦋0⦌)
    (ho : (mapSpace.precomp (shapeMap h) Z).app _ o = (mapSpace.precomp (Local.Sub.homOfLE hs ≫
      gridMember r hR (endColours sgn) (basePlanes (j + 1) Bool)) Z).app _ (twoColouredAt v)) :
    (mapSpace.precomp (cellCorner (cellIndex_eq_cubeIndex j)) Z).app _
        ((mapSpace.precomp (faceBoxBoundary (cubeBox j longVertices) fun G hG ↦ h (hmem G hG))
          Z).app _ o) =
      (mapSpace.precomp (otherEndBoundary _ 1) Z).app _ (farOuterValue v) := by
  refine precomp_long_eq_farOuterValue v h hs hR (endColours sgn) hmem o ho ?_
  rw [← reassoc_of% (boundaryToHalves_halvesToOuter (j + 1)),
    ← halvesToGrid_gridMember hR _ ha hsgn hr,
    reassoc_of% (boundaryToHalves_halvesToGrid hs hR hmem)]

end TangleGeneral.DimensionOne
