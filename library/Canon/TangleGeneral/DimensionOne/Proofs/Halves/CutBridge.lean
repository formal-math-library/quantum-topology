import Canon.TangleGeneral.DimensionOne.Proofs.Halves.CutRowValues
import Canon.TangleGeneral.DimensionOne.Proofs.Halves.CutShape
import Canon.TangleGeneral.DimensionOne.Proofs.AlignedFibre
import Canon.TangleGeneral.DimensionOne.Proofs.Halves.PinnedRegion
import Canon.TangleGeneral.DimensionOne.Proofs.Halves.ReadingOverTurns
import Canon.TangleGeneral.Generation.Proofs.Pair.CellCube

/-!
# A row of a configuration as a moving row

The multi-index of a row is that of the moving rows.  So a row times the edge maps to the shifted
source of the halves, its box of the extremum at the start being the centred extremum, and the
faces which leave out the interior of this box landing in the faces.  The maps out of the
configuration over old data are all fillers of the upper left box, and so of the box of the upper
row.

## Main definitions

* `TangleGeneral.DimensionOne.rowToCut`, `cutToRow`: a row as the row of a cut.
* `TangleGeneral.DimensionOne.rowMotion j d b sgn`: a moving row.

## Main results

* `TangleGeneral.DimensionOne.mem_lowerFaces_rowMotion`: faces off the box land in the faces.
* `TangleGeneral.DimensionOne.cellBox_rowToCut`: a box of an extremum is that of the moving row.
* `TangleGeneral.DimensionOne.isLocal_desc_cellBox`: with a part it generates the row from the
  cell.
* `TangleGeneral.DimensionOne.isWeakEquivalence_regionUpperLeft`: all fillers of the box.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits HigherCat HigherBord HigherTangle
open CobordismLow.Local (Face hullBoundary topFace embFace upperLeftVertices)
open CobordismGeneral.Generation (cubeIndex cubeBox cubeCell cubeOld cubeRegion cubeOld_le
  cubeCell_le)
open TangleGeneral.Local (Sub IsLocal insertAt)
open TangleGeneral.Values (Faces shape shapeMap boxMap labelledFace regionOver regionUpperLeft
  faceBox faceBoxBoundary corepToRepresentable cubeBox_upperLeft)
open Canon (mapSpace IsInjectivelyFibrant)

noncomputable section

namespace TangleGeneral.DimensionOne

variable (j : ℕ)

/-- The lengths of a row. -/
theorem len_rowIndex (i : Fin (j + 1 + 1)) :
    (rowIndex j i).len = if i = (Fin.last j).castSucc then 2 else 1 := by
  induction j with
  | zero => fin_cases i <;> rfl
  | succ j ih =>
    induction i using Fin.cases with
    | zero => rw [if_neg fun h ↦ by simpa using congrArg Fin.val h]; rfl
    | succ i =>
      refine (ih i).trans ?_
      simp only [show (Fin.last (j + 1)).castSucc = ((Fin.last j).castSucc).succ from
        Fin.ext (by simp), Fin.succ_inj]

/-- **A row is the row of a cut.** -/
theorem rowIndex_eq_cutCell : rowIndex j = cutCell j :=
  funext fun i ↦ SimplexCategory.ext
    (Eq.trans (len_rowIndex j i) (Eq.trans rfl (len_cutCell i).symm))

/-- A row as the row of a cut, on values. -/
theorem val_eqToHom_rowIndex {a b : Fin (j + 1 + 1) → SimplexCategory} (h : a = b)
    (i : Fin (j + 1 + 1)) (x : Fin ((a i).len + 1)) :
    (((eqToHom h : a ⟶ b) i).toOrderHom x : ℕ) = x := by
  subst h
  rfl

/-- **The row as the row of a cut.** -/
def rowToCut : mapSpace.corep (op (rowIndex j)) ⟶ representable.{0} (cutCell j) where
  app _ := { app := fun _ ↦ ↾fun g ↦ ULift.up (g.unop ≫ eqToHom (rowIndex_eq_cutCell j))
             naturality := fun _ _ _ ↦ rfl }
  naturality K K' a := by
    ext M g
    exact ULift.ext _ _ (Category.assoc _ _ _)

/-- The row of a cut as a row. -/
def cutToRow : representable.{0} (cutCell j) ⟶ mapSpace.corep (op (rowIndex j)) where
  app _ := { app := fun _ ↦ ↾fun g ↦ (g.down ≫ eqToHom (rowIndex_eq_cutCell j).symm).op
             naturality := fun _ _ _ ↦ rfl }
  naturality K K' a := by
    ext M g
    exact Quiver.Hom.unop_inj (Category.assoc _ _ _)

/-- The two undo each other. -/
theorem cutToRow_rowToCut : cutToRow j ≫ rowToCut j = 𝟙 _ := by
  ext K M g
  refine ULift.ext _ _ ?_
  change (g.down ≫ eqToHom _) ≫ eqToHom _ = g.down
  simp

variable (d b sgn : Bool)

/-- **A moving row.** -/
abbrev rowMotion :
    mapSpace.corep (op (rowIndex j)) ⋙ tensorRight (Δ[1] : SSet.{0}) ⟶
      halfSource (j + 1) ⋙ tensorRight (Δ[1] : SSet.{0}) :=
  Functor.whiskerRight (rowToCut j) (tensorRight Δ[1]) ≫ cutMotion j d b sgn

/-- At a vertex of the edge it is the moving row there. -/
theorem insertAt_rowMotion (v : Fin 2) :
    insertAt _ (edgeVertex v) ≫ rowMotion j d b sgn =
      rowToCut j ≫ insertAt _ (edgeVertex v) ≫ cutMotion j d b sgn := by
  rw [← Category.assoc, Local.whiskerRight_insertAt, Category.assoc]

variable {j} {d}

/-- A box of the extremum of the side `d` in a row. -/
def IsExtremumBox (d : Bool)
    (w : ∀ i, Fin ((cubeIndex (j + 2) i).len + 1) ↪o Fin ((rowIndex j i).len + 1)) : Prop :=
  ∀ i x, (w i x : ℕ) = (x : ℕ) + if i = (Fin.last j).castSucc ∧ d = true then 1 else 0

/-- **Faces of a part off the interior of the box miss an end of the time or the extremum.** -/
theorem not_surjective_or_not_meetsExtremum
    {w : ∀ i, Fin ((cubeIndex (j + 2) i).len + 1) ↪o Fin ((rowIndex j i).len + 1)}
    (hw : IsExtremumBox d w) {s : Faces (rowIndex j)} (hs : s ≤ hullBoundary 1 (rowIndex j))
    (hmeet : ∀ G, embFace (q := cubeIndex (j + 2)) w (Function.Embedding.refl (Fin 1)) G ∈ s →
      G ∈ hullBoundary 1 (cubeIndex (j + 2)))
    {K : (Fin (j + 1 + 1) → SimplexCategory)ᵒᵖ} (g : op (rowIndex j) ⟶ K)
    (hg : labelledFace g ∈ s) :
    ¬ Function.Surjective
        ((g.unop ≫ eqToHom (rowIndex_eq_cutCell j)) (Fin.last (j + 1))).toOrderHom ∨
      ¬ MeetsExtremum d (g.unop ≫ eqToHom (rowIndex_eq_cutCell j)) := by
  by_contra hn
  obtain ⟨ht, ho, h₀, h₁⟩ := not_or.1 hn |>.imp not_not.1 not_not.1
  have val : ∀ i x, (((g.unop ≫ eqToHom (rowIndex_eq_cutCell j)) i).toOrderHom x : ℕ) =
      ((g.unop i).toOrderHom x : ℕ) := fun i x ↦
    val_eqToHom_rowIndex j (rowIndex_eq_cutCell j) i ((g.unop i).toOrderHom x)
  let e : ℕ := if d then 1 else 0
  have he : e ≤ 1 := by simp only [e]; split_ifs <;> omega
  replace h₀ : ((g.unop (Fin.last j).castSucc).toOrderHom 0 : ℕ) ≤ e :=
    (val (Fin.last j).castSucc 0).symm.trans_le h₀
  replace h₁ : e < ((g.unop (Fin.last j).castSucc).toOrderHom (Fin.last _) : ℕ) :=
    h₁.trans_eq (val (Fin.last j).castSucc (Fin.last _))
  -- the other directions are spanned
  have hspan : ∀ i, i ≠ (Fin.last j).castSucc → ∀ y : ℕ, y ≤ 1 →
      ∃ x, ((g.unop i).toOrderHom x : ℕ) = y := by
    intro i hi y hy
    have hlen : (cutCell j i).len = 1 := (len_cutCell i).trans (if_neg hi)
    have hsur : Function.Surjective
        ((g.unop ≫ eqToHom (rowIndex_eq_cutCell j)) i).toOrderHom := by
      induction i using Fin.lastCases with
      | last => exact ht
      | cast i => exact ho i fun e ↦ hi (congrArg Fin.castSucc e)
    obtain ⟨x, hx⟩ := hsur ⟨y, by omega⟩
    exact ⟨x, (val i x).symm.trans (congrArg Fin.val hx)⟩
  have hlast : ((g.unop (Fin.last j).castSucc).toOrderHom (Fin.last _) : ℕ) <
      (rowIndex j (Fin.last j).castSucc).len + 1 :=
    ((g.unop (Fin.last j).castSucc).toOrderHom (Fin.last _)).isLt
  have haxis : (rowIndex j (Fin.last j).castSucc).len = 2 := by rw [len_rowIndex, if_pos rfl]
  by_cases hfull : ((g.unop (Fin.last j).castSucc).toOrderHom 0 : ℕ) = 0 ∧
      ((g.unop (Fin.last j).castSucc).toOrderHom (Fin.last _) : ℕ) = 2
  · refine hs hg ⟨fun i ↦ ?_, Values.labelledFace_snd g⟩
    by_cases hi : i = (Fin.last j).castSucc
    · subst hi
      exact ⟨Finset.mem_image.2 ⟨0, Finset.mem_univ _, Fin.ext hfull.1⟩,
        Finset.mem_image.2 ⟨_, Finset.mem_univ _, Fin.ext (hfull.2.trans haxis.symm)⟩⟩
    · have hlen : (rowIndex j i).len = 1 := by rw [len_rowIndex, if_neg hi]
      obtain ⟨x, hx⟩ := hspan i hi 0 (Nat.zero_le 1)
      obtain ⟨y, hy⟩ := hspan i hi 1 le_rfl
      exact ⟨Finset.mem_image.2 ⟨x, Finset.mem_univ _, Fin.ext hx⟩,
        Finset.mem_image.2 ⟨y, Finset.mem_univ _, Fin.ext (hy.trans hlen.symm)⟩⟩
  have hval : ((g.unop (Fin.last j).castSucc).toOrderHom 0 : ℕ) = e ∧
      ((g.unop (Fin.last j).castSucc).toOrderHom (Fin.last _) : ℕ) = e + 1 := by
    omega
  -- so the face is in the box
  have hrange : ∀ i x, ∃ y : Fin ((cubeIndex (j + 2) i).len + 1),
      w i y = (g.unop i).toOrderHom x := by
    intro i x
    have hx : ((g.unop i).toOrderHom x : ℕ) < (rowIndex j i).len + 1 :=
      ((g.unop i).toOrderHom x).isLt
    by_cases hi : i = (Fin.last j).castSucc
    · subst hi
      have l₀ : ((g.unop (Fin.last j).castSucc).toOrderHom 0 : ℕ) ≤ _ :=
        (g.unop (Fin.last j).castSucc).toOrderHom.monotone (Fin.zero_le x)
      have l₁ : ((g.unop (Fin.last j).castSucc).toOrderHom x : ℕ) ≤
          (g.unop (Fin.last j).castSucc).toOrderHom (Fin.last _) :=
        (g.unop (Fin.last j).castSucc).toOrderHom.monotone (Fin.le_last x)
      refine ⟨⟨((g.unop (Fin.last j).castSucc).toOrderHom x : ℕ) - e, ?_⟩, Fin.ext ?_⟩
      · change _ < 1 + 1
        omega
      · rw [hw]
        simp only [true_and]
        change _ - e + e = _
        omega
    · have hlen : (rowIndex j i).len = 1 := by rw [len_rowIndex, if_neg hi]
      refine ⟨⟨((g.unop i).toOrderHom x : ℕ), ?_⟩, Fin.ext ?_⟩
      · change _ < 1 + 1
        omega
      · rw [hw, if_neg fun h ↦ hi h.1, add_zero]
  obtain ⟨g', hg'⟩ := Values.exists_boxMap_eq (v := w) (l := op ⦋0⦌) g (Prod.le_def.2
    ⟨fun i z hz ↦ by
      obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hz
      obtain ⟨y, hy⟩ := hrange i x
      exact Finset.mem_map.2 ⟨y, Finset.mem_univ _, hy⟩,
    fun β _ ↦ Finset.mem_map.2 ⟨β, Finset.mem_univ β, rfl⟩⟩)
  -- and spans it
  subst hg'
  refine hmeet (labelledFace g') ((congrArg (· ∈ s) (Values.labelledFace_boxMap g')).mp hg)
    ⟨fun i ↦ ?_, Values.labelledFace_snd g'⟩
  have key : ∀ (y : Fin ((cubeIndex (j + 2) i).len + 1)),
      (∃ x, ((((boxMap w).app K).app (op ⦋0⦌) g').unop i).toOrderHom x = w i y) →
        y ∈ (labelledFace g').1 i := by
    rintro y ⟨x, hx⟩
    exact Finset.mem_image.2 ⟨x, Finset.mem_univ _, (w i).injective hx⟩
  refine ⟨key _ ?_, key _ ?_⟩
  · by_cases hi : i = (Fin.last j).castSucc
    · subst hi
      exact ⟨0, Fin.ext (hval.1.trans (by rw [hw]; simp [e]))⟩
    · obtain ⟨x, hx⟩ := hspan i hi 0 (Nat.zero_le 1)
      exact ⟨x, Fin.ext (hx.trans (by rw [hw, if_neg fun h ↦ hi h.1]; rfl))⟩
  · by_cases hi : i = (Fin.last j).castSucc
    · subst hi
      refine ⟨Fin.last _, Fin.ext (hval.2.trans ?_)⟩
      rw [hw]
      simp only [true_and, Fin.val_last]
      change _ = 1 + e
      omega
    · obtain ⟨x, hx⟩ := hspan i hi 1 le_rfl
      exact ⟨x, Fin.ext (hx.trans (by rw [hw, if_neg fun h ↦ hi h.1]; rfl))⟩

/-- **Faces of a part off the interior of the box land in the faces of the halves.** -/
theorem mem_lowerFaces_rowMotion
    {w : ∀ i, Fin ((cubeIndex (j + 2) i).len + 1) ↪o Fin ((rowIndex j i).len + 1)}
    (hw : IsExtremumBox d w) {s : Faces (rowIndex j)} (hs : s ≤ hullBoundary 1 (rowIndex j))
    (hmeet : ∀ G, embFace (q := cubeIndex (j + 2)) w (Function.Embedding.refl (Fin 1)) G ∈ s →
      G ∈ hullBoundary 1 (cubeIndex (j + 2)))
    {K : (Fin (j + 1 + 1) → SimplexCategory)ᵒᵖ} {M : SimplexCategoryᵒᵖ}
    (z : (((shape s).toDiagram ⋙ tensorRight (Δ[1] : SSet.{0})).obj K).obj M) :
    (lowerFaces (j + 1)).Mem (((Functor.whiskerRight (shape s).ι (tensorRight Δ[1]) ≫
      rowMotion j d b sgn).app K).app M z) :=
  Or.inl (mem_halfFaces_cutMotion d b sgn _
    (not_surjective_or_not_meetsExtremum hw hs hmeet z.1.1 z.1.2))

/-! ### The box of the maximum -/

variable (j)

/-- The values of the left box. -/
theorem isExtremumBox_leftInRow :
    IsExtremumBox (j := j) false (cubeBox j leftInRow) := by
  intro i x
  simp only [Bool.false_eq_true, and_false, if_false, add_zero]
  induction j with
  | zero => fin_cases i <;> fin_cases x <;> rfl
  | succ j ih =>
    induction i using Fin.cases with
    | zero => rfl
    | succ i => exact ih i x

/-- The values of the right box. -/
theorem isExtremumBox_rightInRow : IsExtremumBox (j := j) true (cubeBox j rightInRow) := by
  intro i x
  induction j with
  | zero => fin_cases i <;> fin_cases x <;> rfl
  | succ j ih =>
    induction i using Fin.cases with
    | zero =>
      rw [if_neg fun h ↦ by simpa using congrArg Fin.val h.1]
      rfl
    | succ i =>
      refine (ih i x).trans (congrArg ((x : ℕ) + ·) ?_)
      simp only [show (Fin.last (j + 1)).castSucc = ((Fin.last j).castSucc).succ from
        Fin.ext (by simp), Fin.succ_inj]

variable {w : ∀ i, Fin ((cubeIndex (j + 2) i).len + 1) ↪o Fin ((rowIndex j i).len + 1)}
  {s : Faces (rowIndex j)}

/-- A boundary in a part of the row, from the cell. -/
theorem cellCornerBox_ι
    {a : (shape (hullBoundary 1 (cubeIndex (j + 2)))).toDiagram ⟶ (shape s).toDiagram}
    (ha : a ≫ (shape s).ι = (shape (hullBoundary 1 (cubeIndex (j + 2)))).ι ≫ boxMap w) :
    (cellCorner (Generation.cellIndex_eq_cubeIndex j) ≫ a) ≫ (shape s).ι =
      cellEdgeι (j + 1) ≫ cellCornerMap (Generation.cellIndex_eq_cubeIndex j) ≫ boxMap w := by
  rw [Category.assoc, ha, ← Category.assoc, cellCorner_ι, Category.assoc]

omit j in
/-- The corner of a cell, on selections. -/
theorem cellCornerMap_app {j : ℕ} {q : Fin (j + 2) → SimplexCategory} (hq : q = cubeIndex (j + 2))
    {K : (Fin (j + 2) → SimplexCategory)ᵒᵖ} {M : SimplexCategoryᵒᵖ}
    (g : ((representable.{0} q).obj K).obj M) :
    ((cellCornerMap hq).app K).app M g = (g.down ≫ eqToHom hq).op := by
  subst hq
  have h := ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app
    (IsIso.inv_hom_id (corepToRepresentable (cubeIndex (j + 2)))) K) M) g
  refine Quiver.Hom.unop_inj (Eq.trans ?_ (Category.comp_id _).symm)
  exact congrArg ULift.down h

/-- A box of an extremum, from the cell, is the box of the extremum of the moving row. -/
theorem cellBox_rowToCut {d : Bool} (hw : IsExtremumBox d w) :
    (cellCornerMap (Generation.cellIndex_eq_cubeIndex j) ≫ boxMap w) ≫ rowToCut j =
      cutBoxFace j d := by
  refine diagram_hom_ext fun K M g ↦ ULift.ext _ _ (funext fun i ↦
    SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun x ↦ Fin.ext ?_)))
  have h := congrArg (fun f ↦ (((boxMap w).app K).app M f))
    (cellCornerMap_app (Generation.cellIndex_eq_cubeIndex j) g)
  refine (val_eqToHom_rowIndex j (rowIndex_eq_cutCell j) i _).trans ?_
  refine (congrArg (fun f : op (rowIndex j) ⟶ K ↦ ((f.unop i).toOrderHom x : ℕ)) h).trans ?_
  refine (hw i _).trans ?_
  exact congrArg (· + _) (val_eqToHom_rowIndex j (Generation.cellIndex_eq_cubeIndex j) i _)

/-- The corner of a cell is an isomorphism. -/
theorem isIso_cellCornerMap {q : Fin (j + 2) → SimplexCategory} (hq : q = cubeIndex (j + 2)) :
    IsIso (cellCornerMap hq) ∧ IsIso (cellCorner hq) := by
  subst hq
  exact ⟨inferInstanceAs (IsIso (Values.cellCorep _)),
    inferInstanceAs (IsIso (Values.boundaryCorner j))⟩

/-- A box from the cell meets a part where the box does. -/
theorem mem_range_of_cellBox_mem {K : (Fin (j + 1 + 1) → SimplexCategory)ᵒᵖ}
    {M : SimplexCategoryᵒᵖ} (g : ((topCell (j + 1)).obj K).obj M)
    (h : ((cellCornerMap (Generation.cellIndex_eq_cubeIndex j)).app K).app M g ∈
      Set.range (((shape (hullBoundary 1 (cubeIndex (j + 2)))).ι.app K).app M)) :
    g ∈ Set.range (((cellEdgeι (j + 1)).app K).app M) := by
  obtain ⟨h₁, h₂⟩ := isIso_cellCornerMap j (Generation.cellIndex_eq_cubeIndex j)
  obtain ⟨y, hy⟩ := h
  obtain ⟨x, rfl⟩ := ((isIso_iff_bijective
    (((cellCorner (Generation.cellIndex_eq_cubeIndex j)).app K).app M)).1 inferInstance).2 y
  refine ⟨x, Local.injective_app_of_mono
    (cellCornerMap (Generation.cellIndex_eq_cubeIndex j)) K M ?_⟩
  exact (ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app
    (cellCorner_ι (Generation.cellIndex_eq_cubeIndex j)) K) M) x).symm.trans hy

/-- **A part and a box generate a row from the cell** as soon as they do. -/
theorem isLocal_desc_cellBox
    {a : (shape (hullBoundary 1 (cubeIndex (j + 2)))).toDiagram ⟶ (shape s).toDiagram}
    (ha : a ≫ (shape s).ι = (shape (hullBoundary 1 (cubeIndex (j + 2)))).ι ≫ boxMap w)
    (h : IsLocal (pushout.desc (shape s).ι (boxMap w) ha))
    (hb : (cellCorner (Generation.cellIndex_eq_cubeIndex j) ≫ a) ≫ (shape s).ι =
      cellEdgeι (j + 1) ≫ cellCornerMap (Generation.cellIndex_eq_cubeIndex j) ≫ boxMap w) :
    IsLocal (pushout.desc (shape s).ι
      (cellCornerMap (Generation.cellIndex_eq_cubeIndex j) ≫ boxMap w) hb) := by
  obtain ⟨h₁, h₂⟩ := isIso_cellCornerMap j (Generation.cellIndex_eq_cubeIndex j)
  let t := pushout.map (cellCorner (Generation.cellIndex_eq_cubeIndex j) ≫ a) (cellEdgeι (j + 1)) a
    (shape (hullBoundary 1 (cubeIndex (j + 2)))).ι (𝟙 _)
    (cellCornerMap (Generation.cellIndex_eq_cubeIndex j))
    (cellCorner (Generation.cellIndex_eq_cubeIndex j))
    (Category.comp_id _) (cellCorner_ι (Generation.cellIndex_eq_cubeIndex j)).symm
  have e : pushout.desc (shape s).ι
      (cellCornerMap (Generation.cellIndex_eq_cubeIndex j) ≫ boxMap w) hb =
      t ≫ pushout.desc (shape s).ι (boxMap w) ha := by
    refine pushout.hom_ext ?_ ?_
    · rw [pushout.inl_desc, pushout.inl_desc_assoc, Category.id_comp, pushout.inl_desc]
    · rw [pushout.inr_desc, pushout.inr_desc_assoc, Category.assoc, pushout.inr_desc]
  rw [e]
  exact (Local.isLocal_of_isIso t).comp h

/-- **The long face of a row at the end is the half of the zigzag.** -/
theorem cutLongFace_rowMotion (d b sgn : Bool) (a : (signedTurns (j + 1)) _⦋0⦌)
    (ha : Generation.IsAligned (Generation.signedTurnsVal a (ExtSimplex.vertex 0)).1)
    (hsgn : sgn = (Generation.signedTurnsVal a (ExtSimplex.vertex 0)).2)
    (hd : signOf b * signOf sgn *
      Generation.axisStart (Generation.signedTurnsVal a (ExtSimplex.vertex 0)).1 =
        signOf d) :
    cutLongFace j ≫ cutToRow j ≫ insertAt _ (edgeVertex 1) ≫ rowMotion j d b sgn =
      Local.sigmaι (X := fun _ : Bool ↦ topCell (j + 1)) b ≫ insertAt _ a ≫
        halfConfigurations (j + 1) := by
  rw [insertAt_rowMotion, ← Category.assoc (cutToRow j), cutToRow_rowToCut, Category.id_comp]
  exact cutLongFace_cutMotion d b sgn a ha hsgn hd

variable {j} {Z : Local.Diagram (j + 2)}

/-- **The maps out of the configuration over old data are all fillers of the upper left box.** -/
theorem isWeakEquivalence_regionUpperLeft (hf : IsInjectivelyFibrant Z) (hS : IsNFoldSegal Z)
    (hc : SatisfiesCSS Z (Fin.last (j + 1)))
    (o : (mapSpace (shape (cubeOld j)).toDiagram Z) _⦋0⦌) :
    Canon.IsWeakEquivalence (regionUpperLeft o) :=
  (Canon.IsWeakEquivalence.of_isIso _).comp
    (Values.isWeakEquivalence_fibreAtCubeUpperLeft hf hS hc o)

/-- **The maps out of the configuration over old data are all fillers of the box of the
maximum.** -/
theorem isWeakEquivalence_upperBoxFillers (hf : IsInjectivelyFibrant Z) (hS : IsNFoldSegal Z)
    (hc : SatisfiesCSS Z (Fin.last (j + 1)))
    (o : (mapSpace (shape (cubeOld j)).toDiagram Z) _⦋0⦌)
    {y : (mapSpace (cellEdge (j + 1)) Z) _⦋0⦌}
    (h : (mapSpace.precomp (cellCorner (Generation.cellIndex_eq_cubeIndex j)) Z).app _
      ((mapSpace.precomp (faceBoxBoundary (cubeBox j upperLeftVertices)
        fun G hG ↦ (cubeBox_upperLeft.2.1 G).2 hG) Z).app _ o) = y) :
    Canon.IsWeakEquivalence (regionUpperLeft o ≫
      Values.fillersMap (cellCorner_ι (Generation.cellIndex_eq_cubeIndex j)) h) := by
  obtain ⟨h₁, h₂⟩ := isIso_cellCornerMap j (Generation.cellIndex_eq_cubeIndex j)
  exact (isWeakEquivalence_regionUpperLeft hf hS hc o).comp
    (Values.isWeakEquivalence_fillersMap (cellCorner_ι (Generation.cellIndex_eq_cubeIndex j)) h)

end TangleGeneral.DimensionOne
