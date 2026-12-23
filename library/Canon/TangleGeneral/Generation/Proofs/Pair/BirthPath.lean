import Canon.CobordismGeneral.Generation.Proofs.Pairs.Cube
import Canon.TangleGeneral.Generation.Proofs.BirthPath
import Canon.TangleGeneral.Generation.Proofs.Pair.CellCube
import Canon.TangleGeneral.Generation.Proofs.Pair.Families

/-!
# The birth paths at aligned turns

With the sign of a chirality aligned turns are turns with smooth starts and signs, so they carry
paths of births.  The long boxes of the configuration of a pair and of the mirrored one lie over
the intervals of the cell of these paths, so the path of each chirality starts at the long box of
its configuration: its member at the start of the edge is the member of the configuration there.

## Main definitions

* `TangleGeneral.Generation.longMap`: the long box, as a map of multi-indices.
* `TangleGeneral.Generation.alignedInclusion`: aligned turns among the turns with signs.
* `TangleGeneral.Generation.alignedBirth`: the paths of births of a chirality.
* `TangleGeneral.Generation.longBox`: the cell in a configuration.

## Main results

* `TangleGeneral.Generation.configuration_longBox`: **the paths start at the long boxes.**
-/

open CategoryTheory MonoidalCategory Opposite Simplicial HigherBord HigherTangle HigherCat
open CobordismLow (MovingGrid)
open CobordismLow.Sites (pairProfile)
open CobordismGeneral.Generation (cubePairIndex cubeRegion cubeIndex cubeBox cubeFaces pairCubeGrid
  prefixIndex prefixGrid prefixGrid_cubeBox_last)
open CobordismGeneral.Values (mirrorRegion revMap revMap_self revMap_of_ne)
open TangleGeneral.Local (Sub)

noncomputable section

namespace TangleGeneral.Generation

/-- The cell as the cube. -/
def cellCube (m : ℕ) : HigherCat.cellIndex (m + 2) (m + 2) ⟶ cubeIndex (m + 2) :=
  eqToHom (cellIndex_eq_cubeIndex m)

/-- The long box, as a map of multi-indices. -/
def longMap (m : ℕ) : HigherCat.cellIndex (m + 2) (m + 2) ⟶ cubePairIndex m :=
  cellCube m ≫ fun i ↦ SimplexCategory.Hom.mk
    (cubeBox m CobordismLow.Local.longVertices i).toOrderHom

variable {m : ℕ} {K : Fin (m + 2) → SimplexCategory}

/-- The faces of the long box lie in the configuration. -/
theorem spannedFace_comp_longMap_mem (g : K ⟶ HigherCat.cellIndex (m + 2) (m + 2)) :
    spannedFace (g ≫ longMap m) ∈ cubeRegion m := by
  have h := CobordismGeneral.Generation.longCube_mem m (d := CobordismLow.Local.Index.mk 1 K)
    (l := op ⦋0⦌) (CobordismLow.Local.vertexIndex 1 (g ≫ cellCube m))
  change CobordismLow.Local.face (CobordismLow.Local.faceHom
    (cubeBox m CobordismLow.Local.longVertices) (Function.Embedding.refl (Fin 1)) ≫
      CobordismLow.Local.vertexIndex 1 (g ≫ cellCube m)) ∈ cubeRegion m at h
  rw [CobordismLow.Local.faceHom_refl _ (fun i ↦ SimplexCategory.Hom.mk
    (cubeBox m CobordismLow.Local.longVertices i).toOrderHom) (fun _ _ ↦ rfl),
    CobordismLow.Local.vertexIndex_comp] at h
  rw [longMap, ← Category.assoc]
  exact h

/-- The cell and the cube have the same vertices. -/
theorem cellCube_val (i : Fin (m + 2))
    (x : Fin ((HigherCat.cellIndex (m + 2) (m + 2) i).len + 1)) :
    ((cellCube m i).toOrderHom x : ℕ) = x := by
  have key : ∀ {a b : Fin (m + 2) → SimplexCategory} (e : a = b) (x : Fin ((a i).len + 1)),
      ((eqToHom e i).toOrderHom x : ℕ) = x := by
    rintro a b rfl x
    rfl
  exact key _ x

/-- The ends of the cube times a box are the two intervals of the cube. -/
theorem prefixGrid_cubeBox_side {p : Fin 2 → SimplexCategory}
    (D : MovingGrid PUnit.{1} fun r ↦ (p r).len) (v : ∀ r, Fin 2 ↪o Fin ((p r).len + 1)) :
    ∀ (j : ℕ) (i : Fin (j + 2)), (i : ℕ) < j → ∀ x : Fin 2,
      (prefixGrid D j).lo i (cubeBox j v i x) PUnit.unit = (![-9, 8] : Fin 2 → ℝ) x ∧
        (prefixGrid D j).hi i (cubeBox j v i x) PUnit.unit = (![-8, 9] : Fin 2 → ℝ) x := by
  intro j
  induction j with
  | zero => exact fun _ h ↦ absurd h (Nat.not_lt_zero _)
  | succ j ih =>
    intro i h x
    induction i using Fin.cases with
    | zero => exact ⟨rfl, rfl⟩
    | succ i => exact ih i (by simp at h; omega) x

/-- The long box read backwards is the long box. -/
theorem rev_longVertices (x : Fin 2) : (CobordismLow.Local.longVertices 0 x).rev =
    CobordismLow.Local.longVertices 0 x.rev := by
  revert x
  decide

/-- In the second last direction the long box is symmetric. -/
theorem cubeBox_rev : ∀ (j : ℕ) (x : Fin 2),
    (cubeBox j CobordismLow.Local.longVertices (axisIndex j) x).rev =
      cubeBox j CobordismLow.Local.longVertices (axisIndex j) x.rev := by
  intro j
  induction j with
  | zero => exact rev_longVertices
  | succ j ih => exact ih

/-- The vertices of the long box read backwards are those of the long box. -/
theorem revMap_longMap : revMap (axisIndex m) (longMap m) = longMap m := by
  funext i
  rcases eq_or_ne i (axisIndex m) with rfl | h
  · rw [revMap_self]
    refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun x ↦ ?_))
    change (cubeBox m CobordismLow.Local.longVertices (axisIndex m)
        ((cellCube m (axisIndex m)).toOrderHom x.rev)).rev =
      cubeBox m CobordismLow.Local.longVertices (axisIndex m)
        ((cellCube m (axisIndex m)).toOrderHom x)
    refine (cubeBox_rev m _).trans (congrArg (cubeBox m _ (axisIndex m)) (Fin.ext ?_))
    change 2 - ((((cellCube m (axisIndex m)).toOrderHom x.rev : Fin _) : ℕ) + 1) = _
    have h₁ := x.isLt
    have h₂ : (HigherCat.cellIndex (m + 2) (m + 2) (axisIndex m)).len = 1 := cellLengths_eq _
    have h₃ : (x.rev : ℕ) =
        (SimplexCategory.rev.obj (HigherCat.cellIndex (m + 2) (m + 2) (axisIndex m))).len + 1 -
          ((x : ℕ) + 1) := Fin.val_rev x
    change (x.rev : ℕ) = (HigherCat.cellIndex (m + 2) (m + 2) (axisIndex m)).len + 1 -
          ((x : ℕ) + 1) at h₃
    rw [cellCube_val, cellCube_val, h₃]
    have h₄ : (x : ℕ) < 2 := by
      change (x : ℕ) < (HigherCat.cellIndex (m + 2) (m + 2) (axisIndex m)).len + 1 at h₁
      omega
    omega
  · exact revMap_of_ne _ _ h

/-- The faces of the long box lie in the mirrored configuration. -/
theorem spannedFace_comp_longMap_mem_mirror (g : K ⟶ HigherCat.cellIndex (m + 2) (m + 2)) :
    spannedFace (g ≫ longMap m) ∈ cubeFaces m mirrorRegion := by
  rw [← reflectFaces_cubeRegion, Values.mem_reflectFaces]
  refine (congrArg (· ∈ cubeRegion m) (Values.labelledFace_revOp_map (axisIndex m) (J := op K)
    (g ≫ longMap m).op)).mp ?_
  change spannedFace ((CobordismGeneral.Values.revDirections (axisIndex m)).map (g ≫ longMap m)) ∈ _
  rw [Functor.map_comp]
  change spannedFace (_ ≫ revMap (axisIndex m) (longMap m)) ∈ _
  rw [revMap_longMap]
  exact spannedFace_comp_longMap_mem _

variable {l : ℕ}

/-- The intervals of the configuration on the long box are those of the paths of births. -/
theorem pairIntervals_longMap (i : Fin (m + 2)) (x : Fin (cellLengths (m + 1) i + 1))
    (s : ExtSimplex l) :
    (pairIntervals (longMap m) l i).a x s = (BirthPath.intervals (m + 1) l i).a x s ∧
      (pairIntervals (longMap m) l i).b x s = (BirthPath.intervals (m + 1) l i).b x s := by
  change (pairCubeGrid PUnit.{1} m).lo i (cubeBox m _ i ((cellCube m i).toOrderHom x)) PUnit.unit =
      (2 * BirthPath.wall i + 1) * ((x : ℕ) : ℝ) - BirthPath.wall i - 1 ∧
    (pairCubeGrid PUnit.{1} m).hi i (cubeBox m _ i ((cellCube m i).toOrderHom x)) PUnit.unit =
      (2 * BirthPath.wall i + 1) * ((x : ℕ) : ℝ) - BirthPath.wall i
  rw [← cellCube_val i x]
  generalize (cellCube m i).toOrderHom x = y
  change Fin 2 at y
  rcases lt_trichotomy (i : ℕ) m with h | h | h
  · have hw : BirthPath.wall i = 8 := by
      rw [BirthPath.wall, if_neg fun e ↦ by simp [e] at h, if_neg (by omega)]
    rw [pairCubeGrid, (prefixGrid_cubeBox_side _ _ m i h y).1,
      (prefixGrid_cubeBox_side _ _ m i h y).2, hw]
    fin_cases y <;> norm_num
  · have hw : BirthPath.wall i = 3 := by
      rw [BirthPath.wall, if_neg fun e ↦ by simp [e] at h, if_pos (by omega)]
    have h' := prefixGrid_cubeBox_last (CobordismLow.Sites.pairGrid PUnit.{1})
      CobordismLow.Local.longVertices m i 0 (by simpa using h) y
    rw [pairCubeGrid, h'.1, h'.2, hw]
    change (![-4, -5 / 8, -1 / 32, 3] : Fin 4 → ℝ) (CobordismLow.Local.longVertices 0 y) = _ ∧
      (![-3, -3 / 8, -1 / 64, 4] : Fin 4 → ℝ) (CobordismLow.Local.longVertices 0 y) = _
    rw [show (CobordismLow.Local.longVertices 0 y : Fin 4) = (![0, 3] : Fin 2 → Fin 4) y by
      fin_cases y <;> rfl]
    fin_cases y <;> exact ⟨by norm_num [Matrix.cons_val_two, Matrix.cons_val_three],
      by norm_num [Matrix.cons_val_two, Matrix.cons_val_three]⟩
  · obtain rfl : i = Fin.last (m + 1) := Fin.ext (by have := i.isLt; simp; omega)
    have h' := prefixGrid_cubeBox_last (CobordismLow.Sites.pairGrid PUnit.{1})
      CobordismLow.Local.longVertices m (Fin.last (m + 1)) 1 (by simp) y
    rw [pairCubeGrid, h'.1, h'.2, BirthPath.wall_last]
    change (![-3, 1 / 16, 2] : Fin 3 → ℝ) (CobordismLow.Local.longVertices 1 y) = _ ∧
      (![-2, 1 / 8, 3] : Fin 3 → ℝ) (CobordismLow.Local.longVertices 1 y) = _
    rw [show (CobordismLow.Local.longVertices 1 y : Fin 3) = (![0, 2] : Fin 2 → Fin 3) y by
      fin_cases y <;> rfl]
    fin_cases y <;> exact ⟨by norm_num [Matrix.cons_val_two, Matrix.cons_val_three],
      by norm_num [Matrix.cons_val_two, Matrix.cons_val_three]⟩

/-- On a face of the long box the intervals of the configuration are those of the cell. -/
theorem pairIntervals_comp_longMap (g : K ⟶ HigherCat.cellIndex (m + 2) (m + 2)) :
    pairIntervals (g ≫ longMap m) l =
      fun i ↦ (BirthPath.intervals (m + 1) l i).reindex (g i).toOrderHom :=
  funext fun i ↦ IntSimplex.ext (funext fun j ↦ funext fun s ↦
      (pairIntervals_longMap i ((g i).toOrderHom j) s).1)
    (funext fun j ↦ funext fun s ↦ (pairIntervals_longMap i ((g i).toOrderHom j) s).2)

/-- On a face of the long box the intervals of the mirrored configuration are those of the cell. -/
theorem mirrorGrid_comp_longMap (g : K ⟶ HigherCat.cellIndex (m + 2) (m + 2)) :
    faceIntervals (mirrorGrid m) (g ≫ longMap m) l =
      fun i ↦ (BirthPath.intervals (m + 1) l i).reindex (g i).toOrderHom := by
  have e : revMap (axisIndex m) (g ≫ longMap m) = revMap (axisIndex m) g ≫ longMap m :=
    ((CobordismGeneral.Values.revDirections (axisIndex m)).map_comp g (longMap m)).trans
      (congrArg (revMap (axisIndex m) g ≫ ·) revMap_longMap)
  have hs : ∀ (x : Fin (cellLengths (m + 1) (axisIndex m) + 1)) (s : ExtSimplex l),
      (BirthPath.intervals (m + 1) l (axisIndex m)).b x.rev s =
          -(BirthPath.intervals (m + 1) l (axisIndex m)).a x s ∧
        (BirthPath.intervals (m + 1) l (axisIndex m)).a x.rev s =
          -(BirthPath.intervals (m + 1) l (axisIndex m)).b x s := fun x s ↦ by
    have h₁ := x.isLt
    have h₂ := cellLengths_eq (k := m + 1) (axisIndex m)
    simp only [BirthPath.intervals, Fin.val_rev]
    rcases (show (x : ℕ) = 0 ∨ (x : ℕ) = 1 by omega) with h | h <;>
      simp [h, h₂] <;> ring_nf <;> simp
  refine funext fun i ↦ IntSimplex.ext (funext fun j ↦ funext fun s ↦ ?_)
    (funext fun j ↦ funext fun s ↦ ?_)
  · rw [(mirrorGrid_faceIntervals _ i j s).1, e, pairIntervals_comp_longMap]
    change _ = (BirthPath.intervals (m + 1) l i).a ((g i).toOrderHom j) s
    split_ifs with h
    · subst h
      change -(BirthPath.intervals (m + 1) l _).b ((revMap _ g _).toOrderHom j.rev) s = _
      rw [revMap_self]
      change -(BirthPath.intervals (m + 1) l _).b ((g _).toOrderHom j.rev.rev).rev s = _
      rw [Fin.rev_rev, (hs _ s).1, neg_neg]
    · change (BirthPath.intervals (m + 1) l i).a ((revMap _ g i).toOrderHom j) s = _
      rw [revMap_of_ne _ g h]
  · rw [(mirrorGrid_faceIntervals _ i j s).2, e, pairIntervals_comp_longMap]
    change _ = (BirthPath.intervals (m + 1) l i).b ((g i).toOrderHom j) s
    split_ifs with h
    · subst h
      change -(BirthPath.intervals (m + 1) l _).a ((revMap _ g _).toOrderHom j.rev) s = _
      rw [revMap_self]
      change -(BirthPath.intervals (m + 1) l _).a ((g _).toOrderHom j.rev.rev).rev s = _
      rw [Fin.rev_rev, (hs _ s).2, neg_neg]
    · change (BirthPath.intervals (m + 1) l i).b ((revMap _ g i).toOrderHom j) s = _
      rw [revMap_of_ne _ g h]

variable (m) in
/-- **Aligned turns among the turns with signs**, for a chirality. -/
def alignedInclusion (c : Bool) : alignedSet m ⟶ signedTurnSet 0 (m + 1) where
  app _ := ↾fun B ↦ (alignedSigned c).comp B
  naturality _ _ _ := rfl

/-- Their starts are smooth. -/
theorem hasSmoothStarts_alignedInclusion (c : Bool) :
    BirthPath.HasSmoothStarts (alignedInclusion m c) := fun _ B i ↦
  (alignedData B c (fun _ ↦ 0) contDiff_const fun _ ↦ ⟨le_rfl, zero_le_one⟩).smooth_start i

variable (m) in
/-- **The paths of births at aligned turns** of a chirality. -/
abbrev alignedBirth (c : Bool) : cellWith (m + 1) (alignedSet m ⊗ Δ[1]) ⟶ Marked (m + 1) :=
  BirthPath.pathMap (alignedInclusion m c) (hasSmoothStarts_alignedInclusion c)

variable (m) in
/-- The cell as the long box of the multi-index of the configuration. -/
def longBoxMap : HigherCat.representable.{0} (HigherCat.cellIndex (m + 2) (m + 2)) ⟶
    Canon.mapSpace.corep (op (cubePairIndex m)) where
  app K :=
    { app := fun _ ↦ ↾fun x ↦
        (ULift.down (α := K.unop ⟶ HigherCat.cellIndex (m + 2) (m + 2)) x ≫ longMap m).op
      naturality := fun _ _ _ ↦ rfl }
  naturality _ _ _ := by
    ext l x
    rfl

/-- **The cell in a configuration**, as the long box, with parameters. -/
def longBox (R : Values.Faces (cubePairIndex m))
    (hR : ∀ {K : Fin (m + 2) → SimplexCategory} (g : K ⟶ HigherCat.cellIndex (m + 2) (m + 2)),
      spannedFace (g ≫ longMap m) ∈ R) :
    cellWith (m + 1) (alignedSet m) ⟶ (Values.shape R).toDiagram ⋙ tensorRight (alignedSet m) :=
  Functor.whiskerRight
    (Sub.lift (longBoxMap m) (Values.shape R) fun {d _} x ↦ hR
      (ULift.down (α := d.unop ⟶ HigherCat.cellIndex (m + 2) (m + 2)) x))
    (tensorRight _)

/-- A configuration over the intervals of the cell has the start of a path on its long box. -/
theorem configuration_longBox {D : MovingGrid PUnit.{1} fun i ↦ (cubePairIndex m i).len}
    {R : Values.Faces (cubePairIndex m)} {c : Bool} (hD : IsConfiguration D R c)
    (hR : ∀ {K : Fin (m + 2) → SimplexCategory} (g : K ⟶ HigherCat.cellIndex (m + 2) (m + 2)),
      spannedFace (g ≫ longMap m) ∈ R)
    (hI : ∀ {K : Fin (m + 2) → SimplexCategory} (g : K ⟶ HigherCat.cellIndex (m + 2) (m + 2))
      (l : ℕ), faceIntervals D (g ≫ longMap m) l =
        fun i ↦ (BirthPath.intervals (m + 1) l i).reindex (g i).toOrderHom)
    {K : (Fin (m + 2) → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ}
    (z : ((cellWith (m + 1) (alignedSet m)).obj K).obj L) :
    ((longBox R hR ≫ configuration hD).app K).app L z =
      ((alignedBirth m c).app K).app L
        (z.1, z.2, SSet.stdSimplex.objEquiv.symm (SimplexCategory.const L.unop ⦋1⦌ 0)) := by
  let E := alignedData z.2 c (fun _ ↦ 0) contDiff_const fun _ ↦ ⟨le_rfl, zero_le_one⟩
  let D' := BirthPath.pathData (alignedInclusion m c) (hasSmoothStarts_alignedInclusion c)
    (l := L) (z.2, SSet.stdSimplex.objEquiv.symm (SimplexCategory.const L.unop ⦋1⦌ 0))
  have e : D'.family = E.family.spatial id := E.family_spatial D' id
    (fun s ↦ by rw [ExtSimplex.map_id]; rfl) fun s ↦ by
      change edgeTime _ (SSet.stdSimplex.objEquiv (SSet.stdSimplex.objEquiv.symm _)) s.1 = 0
      rw [Equiv.apply_symm_apply, edgeTime_const]
      simp
  rw [MarkedSimplex.spatial_id] at e
  change configurationSimplex hD (z.1.down ≫ longMap m) (hR _) z.2 =
    D'.family.reindex fun i ↦ (z.1.down i).toOrderHom
  rw [e, BirthPath.Data.family, E.marked_reindex E.isPlaced _ (E.isPlaced.reindex _ _)]
  exact E.marked_congr _ (hI z.1.down L.unop.len) _

end TangleGeneral.Generation
