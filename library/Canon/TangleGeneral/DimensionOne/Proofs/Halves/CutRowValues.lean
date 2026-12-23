import Canon.TangleGeneral.DimensionOne.Proofs.Halves.CutRows
import Canon.TangleGeneral.DimensionOne.Proofs.Halves.StandardCells
import Canon.TangleGeneral.Generation.Proofs.Pair.AlignedMember

/-!
# The ends and faces of the moving row

At the end of the edge the long face of a moving row is the half of the zigzag of an aligned turn,
when the extremum is on the side given by the half and the turn.  At the start the box of the
extremum is the centred extremum of the cells.  Selections leaving the extremum out, or missing an
end of the time, land in the faces of the source.

## Main definitions

* `TangleGeneral.DimensionOne.cutLongFace j`, `cutBoxFace j d`: the long face and the box of the
  extremum of a row.

## Main results

* `TangleGeneral.DimensionOne.cutLongFace_cutMotion`: **the half of the zigzag at the end.**
* `TangleGeneral.DimensionOne.cutBoxFace_cutMotion`: **the centred extremum at the start.**
* `TangleGeneral.DimensionOne.mem_halfFaces_cutMotion`: **what lands in the faces.**
-/

open CategoryTheory MonoidalCategory Simplicial Opposite InfinityCat HigherBord HigherTangle
  HigherCat
open TangleGeneral.DimensionZero
open TangleGeneral.Generation (edgeTime edgeTime_const IsAligned axisStart)
open TangleGeneral.Labels (LabelledSimplex points)
open TangleGeneral.Local (insertAt tensorFst sigmaι)

noncomputable section

namespace TangleGeneral.DimensionOne

/-- A vertex of the edge, at a simplex, is the constant map. -/
theorem objEquiv_const (L : SimplexCategoryᵒᵖ) (i : Fin 2) :
    SSet.stdSimplex.objEquiv ((Δ[1] : SSet.{0}).map (SimplexCategory.const L.unop ⦋0⦌ 0).op
      (SSet.stdSimplex.obj₀Equiv.symm i)) = SimplexCategory.const L.unop ⦋1⦌ i :=
  SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun _ ↦ rfl))

variable {j : ℕ} (d b sgn : Bool) {L : SimplexCategory} (φ : L ⟶ ⦋1⦌)

/-- The points of a row are the two moving points. -/
theorem mem_cutPair_M (x : Total 0 (j + 1 + 0) L.len) :
    x ∈ (cutPair (j := j) d φ b sgn).M ↔ ∃ e, x.2.1 = (cutCurve d φ e).toFun x.2.2 := by
  classical
  change (∃ q ∈ ((cutColoured d φ b sgn).uncolour.points.image Prod.fst),
    x.2.1 = q.toFun x.2.2) ↔ _
  simp only [Finset.mem_image, ColouredSpread.mem_uncolour, mem_cutColoured]
  constructor
  · rintro ⟨_, ⟨p, ⟨u, e, he⟩, rfl⟩, hx⟩
    exact ⟨e, by rw [hx, ← congrArg (fun y ↦ y.2.1) he]⟩
  · rintro ⟨e, hx⟩
    exact ⟨_, ⟨_, ⟨_, e, rfl⟩, rfl⟩, hx⟩

/-- The label of a point is its colour and radius. -/
theorem cutPair_label {e : Bool} (q : points (cutPair (j := j) d φ b sgn).M)
    (hq : (fun i ↦ q.1.1 (Sum.inr i)) = (cutCurve d φ e).toFun q.1.2) :
    (cutPair (j := j) d φ b sgn).label q = cutColour φ b sgn e q.1.2 :=
  curveColour_eq _ _ _ ((mem_cutColoured d φ b sgn).2 ⟨e, rfl⟩) q hq

variable {K : Fin (j + 1 + 1) → SimplexCategory} (g : K ⟶ cutCell j)

/-- The points of a selected row are the moving points in its box. -/
theorem mem_cutSelected_M (x : Total 0 (j + 1 + 0) L.len) :
    x ∈ (cutSelected d φ b sgn g).M ↔ (∃ e, x.2.1 = (cutCurve d φ e).toFun x.2.2) ∧
      x.2 ∈ boxFamily fun i ↦ (cutBox d φ i).reindex (g i.castSucc).toOrderHom :=
  and_congr (mem_cutPair_M d b sgn φ x) Iff.rfl

/-- Their labels are the colours and radii. -/
theorem cutSelected_label {e : Bool} (q : points (cutSelected d φ b sgn g).M)
    (hq : (fun i ↦ q.1.1 (Sum.inr i)) = (cutCurve d φ e).toFun q.1.2) :
    (cutSelected d φ b sgn g).label q = cutColour φ b sgn e q.1.2 :=
  cutPair_label d b sgn φ ⟨q.1, q.2.1⟩ hq

/-- The value of the moving row at a vertex of the edge. -/
theorem insertAt_cutMotion_app {K : (Fin (j + 1 + 1) → SimplexCategory)ᵒᵖ} {M : SimplexCategoryᵒᵖ}
    (i : Fin 2) (g : ((representable.{0} (cutCell j)).obj K).obj M) :
    (((insertAt _ (SSet.stdSimplex.obj₀Equiv.symm i) ≫ cutMotion j d b sgn).app K).app M
        g).1.1.1 = cutSelected d (SimplexCategory.const M.unop ⦋1⦌ i) b sgn g.down :=
  congrArg (fun φ ↦ cutSelected d φ b sgn g.down) (objEquiv_const M i)

/-! ### The two faces -/

variable (j)

/-- A stretched gap of the cell is one of the cell of a row. -/
theorem mul_axisFactor_lt (i : Fin (j + 1 + 1))
    (x : Fin ((cellIndex (j + 1 + 1) (j + 1 + 1) i).len + 1)) :
    (x : ℕ) * axisFactor j i < (cutCell j i).len + 1 := by
  have hx := x.isLt
  have hc : (cellIndex (j + 1 + 1) (j + 1 + 1) i).len = 1 := by simp [cellIndex, i.isLt]
  rw [len_cutCell, Nat.lt_succ_iff]
  exact (Nat.mul_le_mul_right _ (show (x : ℕ) ≤ 1 by omega)).trans (one_mul _).le

/-- The cell as the long edge of the axis of a row. -/
def cutLong : cellIndex (j + 1 + 1) (j + 1 + 1) ⟶ cutCell j := fun i ↦
  SimplexCategory.Hom.mk
    ⟨fun x ↦ ⟨(x : ℕ) * axisFactor j i, mul_axisFactor_lt j i x⟩,
      fun _ _ h ↦ Nat.mul_le_mul_right _ h⟩

/-- A shifted gap of the cell is one of the cell of a row. -/
theorem add_boxShift_lt (i : Fin (j + 1 + 1))
    (x : Fin ((cellIndex (j + 1 + 1) (j + 1 + 1) i).len + 1)) :
    (x : ℕ) + (if i = (cutAxis j).castSucc ∧ d = true then 1 else 0) < (cutCell j i).len + 1 := by
  have hx := x.isLt
  have hc : (cellIndex (j + 1 + 1) (j + 1 + 1) i).len = 1 := by simp [cellIndex, i.isLt]
  rw [len_cutCell, axisFactor]
  by_cases h : i = (cutAxis j).castSucc
  · simp only [h, true_and, if_true]
    split_ifs <;> omega
  · simp only [h, false_and, if_false]
    omega

/-- The cell as the box of the extremum of a row. -/
def cutBoxSelection : cellIndex (j + 1 + 1) (j + 1 + 1) ⟶ cutCell j := fun i ↦
  SimplexCategory.Hom.mk
    ⟨fun x ↦ ⟨(x : ℕ) + (if i = (cutAxis j).castSucc ∧ d = true then 1 else 0),
      add_boxShift_lt j d i x⟩,
      fun _ _ h ↦ Nat.add_le_add_right h _⟩

/-- **The long face of a row.** -/
def cutLongFace : topCell (j + 1) ⟶ representable.{0} (cutCell j) :=
  Functor.whiskerRight (Functor.whiskerRight (yoneda.map (cutLong j)) uliftFunctor.{0, 0})
    (SimplicialObject.const (Type 0))

/-- **The box of the extremum of a row.** -/
def cutBoxFace : topCell (j + 1) ⟶ representable.{0} (cutCell j) :=
  Functor.whiskerRight (Functor.whiskerRight (yoneda.map (cutBoxSelection j d)) uliftFunctor.{0, 0})
    (SimplicialObject.const (Type 0))

variable {j}

/-! ### The start -/

/-- The interval of a direction at the start, in the box of the extremum. -/
theorem cutBox_boxSelection_zero {M : SimplexCategoryᵒᵖ} (i : Fin (j + 1 + 0)) :
    (cutBox d (SimplexCategory.const M.unop ⦋1⦌ 0) i).reindex
        (cutBoxSelection j d i.castSucc).toOrderHom =
      standardIntervals (cellIndex (j + 1 + 1) (j + 1 + 1) i.castSucc).len M.unop.len := by
  have key : ∀ x : Fin ((cellIndex (j + 1 + 1) (j + 1 + 1) i.castSucc).len + 1),
      (x : ℕ) = 0 ∨ (x : ℕ) = 1 := fun x ↦ by
    have := x.isLt
    simp [cellIndex] at this
    omega
  by_cases h : i = cutAxis j
  · subst h
    refine IntSimplex.ext (funext fun x ↦ funext fun s ↦ ?_) (funext fun x ↦ funext fun s ↦ ?_) <;>
      simp only [IntSimplex.reindex, cutBox, if_true, cutIntervals, standardIntervals,
        edgeTime_const, cutBoxSelection] <;>
      rcases key x with hx | hx <;> cases d <;>
      simp [clampThree, cutLeft, cutRight, hx] <;> norm_num
  · refine IntSimplex.ext (funext fun x ↦ funext fun s ↦ ?_) (funext fun x ↦ funext fun s ↦ ?_) <;>
      simp [IntSimplex.reindex, cutBox, h, standardIntervals, cutBoxSelection,
        Fin.castSucc_inj]

/-- At the start the box of the extremum is the interval from minus three to three. -/
theorem cutBox_boxSelection_zero_ends {M : SimplexCategoryᵒᵖ} (i : Fin (j + 1 + 0))
    (s : ExtSimplex M.unop.len) :
    ((cutBox d (SimplexCategory.const M.unop ⦋1⦌ 0) i).reindex
      (cutBoxSelection j d i.castSucc).toOrderHom).a 0 s = -3 ∧
    ((cutBox d (SimplexCategory.const M.unop ⦋1⦌ 0) i).reindex
      (cutBoxSelection j d i.castSucc).toOrderHom).b (Fin.last _) s = 3 := by
  rw [cutBox_boxSelection_zero]
  generalize hn : (cellIndex (j + 1 + 1) (j + 1 + 1) i.castSucc).len = n
  obtain rfl : n = 1 := by rw [← hn]; simp [cellIndex]
  norm_num [standardIntervals]

/-- At the start the extremum is at the origin, and the strand outside its box. -/
theorem cutCurve_zero {M : SimplexCategoryᵒᵖ} (e : Bool) (s : ExtSimplex M.unop.len) :
    (cutCurve (j := j) d (SimplexCategory.const M.unop ⦋1⦌ 0) e).toFun s =
      fun i ↦ if i = cutAxis j ∧ e = false then (if d then -4 else 4 : ℝ) else 0 := by
  funext i
  cases e <;> cases d <;>
    simp [cutCurve, cutPlace, edgeTime_const, signOf]

/-- The top value of the box of the extremum at the start is the selected row. -/
theorem topValue_cutBoxFace (M : SimplexCategoryᵒᵖ) :
    (topValue (cutBoxFace j d ≫ insertAt _ (SSet.stdSimplex.obj₀Equiv.symm 0) ≫
        cutMotion j d b sgn ≫ tensorFst _ _) M).1.1 =
      cutSelected d (SimplexCategory.const M.unop ⦋1⦌ 0) b sgn
        (𝟙 (cellIndex (j + 1 + 1) (j + 1 + 1)) ≫ cutBoxSelection j d) :=
  (congrArg (fun z ↦ z.1.1.1) (show
    (((cutBoxFace j d ≫ insertAt _ (SSet.stdSimplex.obj₀Equiv.symm 0) ≫ cutMotion j d b sgn).app
      (op (cellIndex (j + 1 + 1) (j + 1 + 1)))).app M (ULift.up (𝟙 _))) =
    ((insertAt _ (SSet.stdSimplex.obj₀Equiv.symm 0) ≫ cutMotion j d b sgn).app _).app M
      (ULift.up (𝟙 (cellIndex (j + 1 + 1) (j + 1 + 1)) ≫ cutBoxSelection j d)) from rfl)).trans
    (insertAt_cutMotion_app d b sgn 0 _)

/-- The box of the extremum at the start is a cell of standard points. -/
theorem isStandardCell_cutBoxFace :
    IsStandardCell b (cutBoxFace j d ≫ insertAt _ (SSet.stdSimplex.obj₀Equiv.symm 0) ≫
      cutMotion j d b sgn ≫ tensorFst _ _) where
  time M x := by
    change (x : ℕ) + (if Fin.last (j + 1) = (cutAxis j).castSucc ∧ d = true then 1 else 0) = x
    rw [if_neg fun h ↦ (Fin.castSucc_lt_last _).ne' h.1, add_zero]
  intervals M i :=
    (congrArg (fun σ : LabelledSimplex _ _ _ ↦ σ.I i) (topValue_cutBoxFace d b sgn M)).trans
      (cutBox_boxSelection_zero d i)
  points M x := by
    refine (Iff.of_eq (congrArg (fun σ : LabelledSimplex _ _ _ ↦ x ∈ σ.M)
      (topValue_cutBoxFace d b sgn M))).trans ((mem_cutSelected_M d b sgn _ _ x).trans ?_)
    constructor
    · rintro ⟨⟨e, he⟩, hB⟩
      rw [he, cutCurve_zero]
      funext i
      cases e with
      | true => simp
      | false =>
        exfalso
        obtain ⟨h₁, h₂⟩ := hB (cutAxis j)
        replace h₁ := (cutBox_boxSelection_zero_ends d (cutAxis j) x.2.2).1.symm.trans_lt h₁
        replace h₂ := h₂.trans_eq (cutBox_boxSelection_zero_ends d (cutAxis j) x.2.2).2
        rw [he, cutCurve_zero] at h₁ h₂
        cases d <;> simp at h₁ h₂ <;> linarith
    · intro hx
      refine ⟨⟨true, by rw [hx, cutCurve_zero]; funext i; simp⟩, fun i ↦ ⟨?_, ?_⟩⟩
      · refine (cutBox_boxSelection_zero_ends d i x.2.2).1.trans_lt ?_
        rw [hx]
        norm_num
      · refine lt_of_lt_of_eq ?_ (cutBox_boxSelection_zero_ends d i x.2.2).2.symm
        rw [hx]
        norm_num
  label M := by
    have key : ∀ σ, σ = cutSelected d (SimplexCategory.const M.unop ⦋1⦌ 0) b sgn
        (𝟙 (cellIndex (j + 1 + 1) (j + 1 + 1)) ≫ cutBoxSelection j d) →
        ∀ q, σ.label q = (Sum.inr b, 1 / 2) := by
      rintro _ rfl q
      obtain ⟨⟨e, he⟩, hB⟩ := (mem_cutSelected_M d b sgn _ _ _).1 q.2
      cases e with
      | true =>
        refine (cutSelected_label d b sgn _ _ q he).trans ?_
        simp [cutColour, cutRadius, edgeTime_const]
      | false =>
        exfalso
        obtain ⟨h₁, h₂⟩ := hB (cutAxis j)
        replace h₁ := (cutBox_boxSelection_zero_ends d (cutAxis j) q.1.2).1.symm.trans_lt h₁
        replace h₂ := h₂.trans_eq (cutBox_boxSelection_zero_ends d (cutAxis j) q.1.2).2
        rw [he, cutCurve_zero] at h₁ h₂
        cases d <;> simp at h₁ h₂ <;> linarith
    exact key _ (topValue_cutBoxFace d b sgn M)

/-- Cells of standard points of one side are equal. -/
theorem IsStandardCell.eq {k : ℕ} {up : Bool} {κ κ' : topCell k ⟶ halfSource k}
    (h : IsStandardCell up κ) (h' : IsStandardCell up κ') : κ = κ' := by
  refine diagram_hom_ext fun K M g ↦ ?_
  rw [app_eq_map_topValue (κ := κ), app_eq_map_topValue (κ := κ')]
  refine congrArg (((halfSource k).map g.down.op).app M) ?_
  refine Prod.ext (Subtype.ext (LabelledSimplex.ext_label (PBordSimplex.ext
    (funext fun i ↦ (h.intervals M i).trans (h'.intervals M i).symm)
    (Set.ext fun x ↦ (h.points M x).trans (h'.points M x).symm)) fun q _ _ ↦ ?_)) ?_
  · exact (h.label M _).trans (h'.label M _).symm
  · exact ULift.ext _ _ (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun x ↦
      Fin.ext ((h.time M x).trans (h'.time M x).symm))))

/-- **At the start the box of the extremum is the centred extremum.** -/
theorem cutBoxFace_cutMotion :
    cutBoxFace j d ≫ insertAt _ (SSet.stdSimplex.obj₀Equiv.symm 0) ≫ cutMotion j d b sgn =
      halfCell (j + 1) b ≫ shiftStart _ := by
  have h := IsStandardCell.eq (isStandardCell_cutBoxFace d b sgn)
    (isStandardCell_halfCell (k := j + 1) b)
  refine diagram_hom_ext fun K M g ↦ Prod.ext ?_ ?_
  · change ((cutBoxFace j d ≫ insertAt _ (SSet.stdSimplex.obj₀Equiv.symm 0) ≫
        cutMotion j d b sgn ≫ tensorFst _ _).app K).app M g = ((halfCell (j + 1) b).app K).app M g
    rw [h]
  · cases b <;> rfl

/-! ### The end -/

/-- The value of the configurations of the halves at one turn with a sign. -/
theorem sigmaι_halfConfigurations_app {k : ℕ} (a : (signedTurns k) _⦋0⦌)
    {K : (Fin (k + 1) → SimplexCategory)ᵒᵖ} {M : SimplexCategoryᵒᵖ}
    (g : ((topCell k).obj K).obj M) :
    (((sigmaι (X := fun _ : Bool ↦ topCell k) b ≫ insertAt _ a ≫
        halfConfigurations k).app K).app M g).1.1.1 =
      ((halfPair (Generation.signedTurnsVal ((signedTurns k).map
          (SimplexCategory.const M.unop ⦋0⦌ 0).op a))
        ((signedTurns k).map (SimplexCategory.const M.unop ⦋0⦌ 0).op a).2 b).reindex
          fun i ↦ (selectSpace g.down i).toOrderHom :
        LabelledSimplex (withRadius (halfPlanes k))
          (fun i : Fin (k + 0) ↦ (K.unop i.castSucc).len) M.unop.len) :=
  rfl

/-- **At the end the long face is the half of the zigzag** of an aligned turn with the extremum
on the side given by the half and the direction of the turn. -/
theorem cutLongFace_cutMotion (a : (signedTurns (j + 1)) _⦋0⦌)
    (ha : IsAligned (Generation.signedTurnsVal a (ExtSimplex.vertex 0)).1)
    (hsgn : sgn = (Generation.signedTurnsVal a (ExtSimplex.vertex 0)).2)
    (hd : signOf b * signOf sgn *
      axisStart (Generation.signedTurnsVal a (ExtSimplex.vertex 0)).1 = signOf d) :
    cutLongFace j ≫ insertAt _ (SSet.stdSimplex.obj₀Equiv.symm 1) ≫ cutMotion j d b sgn =
      sigmaι (X := fun _ : Bool ↦ topCell (j + 1)) b ≫ insertAt _ a ≫
        halfConfigurations (j + 1) := by
  refine diagram_hom_ext fun K M g ↦ Prod.ext (Prod.ext (Subtype.ext ?_) ?_) ?_
  rotate_left
  · refine ULift.ext _ _ (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun x ↦
      Fin.ext ?_)))
    change ((g.down (Fin.last (j + 1))).toOrderHom x : ℕ) * axisFactor j (Fin.last (j + 1)) =
      ((g.down (Fin.last (j + 1))).toOrderHom x : ℕ)
    rw [axisFactor, if_neg (Fin.castSucc_lt_last _).ne', mul_one]
  · cases b <;> rfl
  have hγ : ∀ s, Generation.signedTurnsVal ((signedTurns (j + 1)).map
      (SimplexCategory.const M.unop ⦋0⦌ 0).op a) s =
      Generation.signedTurnsVal a (ExtSimplex.vertex 0) := fun s ↦
    congrArg (Generation.signedTurnsVal a) (Subsingleton.elim _ _)
  refine (insertAt_cutMotion_app d b sgn 1 _).trans
    (Eq.trans ?_ (sigmaι_halfConfigurations_app b a g).symm)
  have hI : ∀ i, (cutBox d (SimplexCategory.const M.unop ⦋1⦌ 1) i).reindex
      ((g.down ≫ cutLong j) i.castSucc).toOrderHom =
        (standardIntervals 1 M.unop.len).reindex (selectSpace g.down i).toOrderHom := by
    intro i
    have key : ∀ x, ((g.down i.castSucc).toOrderHom x : ℕ) = 0 ∨
        ((g.down i.castSucc).toOrderHom x : ℕ) = 1 := fun x ↦ by
      have := ((g.down i.castSucc).toOrderHom x).isLt
      have hlen := len_cellTop (k := j + 1) i.castSucc
      change ((g.down i.castSucc).toOrderHom x : ℕ) <
        (cellIndex (j + 1 + (0 + 1)) (j + 1 + (0 + 1)) i.castSucc).len + 1 at this
      omega
    have val : ∀ x, (((g.down ≫ cutLong j) i.castSucc).toOrderHom x : ℕ) =
        ((g.down i.castSucc).toOrderHom x : ℕ) * axisFactor j i.castSucc := fun _ ↦ rfl
    have sel : ∀ x, ((selectSpace g.down i).toOrderHom x : ℕ) =
        ((g.down i.castSucc).toOrderHom x : ℕ) := fun _ ↦ rfl
    by_cases h : i = cutAxis j
    · subst h
      refine IntSimplex.ext (funext fun x ↦ funext fun s ↦ ?_)
        (funext fun x ↦ funext fun s ↦ ?_) <;>
        simp only [IntSimplex.reindex, cutBox, if_true, cutIntervals, standardIntervals, val, sel,
          edgeTime_const, clampThree, axisFactor] <;>
        rcases key x with hx | hx <;> cases d <;> simp [cutLeft, cutRight, hx] <;> norm_num
    · refine IntSimplex.ext (funext fun x ↦ funext fun s ↦ ?_)
        (funext fun x ↦ funext fun s ↦ ?_) <;>
        simp [IntSimplex.reindex, cutBox, h, standardIntervals, cutLong, selectSpace, select,
          axisFactor, Fin.castSucc_inj] <;> rfl
  have hcur : ∀ e (s : ExtSimplex M.unop.len),
      (cutCurve (j := j) d (SimplexCategory.const M.unop ⦋1⦌ 1) e).toFun s =
        fun i ↦ halfPlace b e sgn * Generation.startVector
          (Generation.signedTurnsVal a (ExtSimplex.vertex 0)).1 (Sum.inr i.castSucc) := by
    intro e s
    funext i
    by_cases h : i = cutAxis j
    · subst h
      change (cutCurve d _ e).toFun s (cutAxis j) = halfPlace b e sgn *
        axisStart (Generation.signedTurnsVal a (ExtSimplex.vertex 0)).1
      simp only [cutCurve, if_true, halfPlace, edgeTime_const, cutPlace, ← hd]
      cases e <;> norm_num <;> ring
    · simp only [cutCurve, if_neg h]
      exact (mul_eq_zero_of_right _ (ha.2 i h)).symm
  refine LabelledSimplex.ext_label (PBordSimplex.ext (funext hI) (Set.ext fun x ↦ ?_))
    fun q hq hq' ↦ ?_
  · refine (mem_cutSelected_M d b sgn _ _ x).trans
      (and_congr ?_ (Iff.of_eq (congrArg (fun J ↦ x.2 ∈ boxFamily J) (funext hI))))
    refine Iff.trans ?_ (mem_cellPoints_M (a := withRadius (halfPlanes (j + 1))) _ _ x).symm
    refine exists_congr fun e ↦ ?_
    rw [hcur]
    simp only [halfPoints, halfCurve, hγ, ← hsgn]
  · obtain ⟨⟨e, he⟩, -⟩ := (mem_cutSelected_M d b sgn _ _ _).1 hq
    refine (cutSelected_label d b sgn _ _ ⟨q, hq⟩ he).trans
      (Eq.trans ?_ (cellPoints_label _ _ ⟨q, hq'.1⟩ (j := e) (he.trans ?_)).symm)
    · cases e
      · exact Prod.ext (congrArg Sum.inl (hsgn.trans (congrArg Prod.snd (hγ q.2)).symm)) rfl
      · simp [cutColour, cutRadius, halfColour, edgeTime_const]
        norm_num
    · rw [hcur]
      simp only [halfPoints, halfCurve, hγ, ← hsgn]

/-! ### The faces -/

/-- A selection contains the box of the extremum: all of the other directions of the space, and in
the axis an index up to the gap of the extremum and one beyond it. -/
def MeetsExtremum {K : Fin (j + 1 + 1) → SimplexCategory} (g : K ⟶ cutCell j) : Prop :=
  (∀ i : Fin (j + 1 + 0), i ≠ cutAxis j → Function.Surjective (g i.castSucc).toOrderHom) ∧
    ((g (cutAxis j).castSucc).toOrderHom 0 : ℕ) ≤ (if d then 1 else 0) ∧
      (if d then 1 else 0) < ((g (cutAxis j).castSucc).toOrderHom (Fin.last _) : ℕ)

/-- **Selections leaving the extremum out, or missing an end of the time, land in the faces.** -/
theorem mem_halfFaces_cutMotion {K : (Fin (j + 1 + 1) → SimplexCategory)ᵒᵖ}
    {M : SimplexCategoryᵒᵖ}
    (z : ((representable.{0} (cutCell j) ⋙ tensorRight (Δ[1] : SSet.{0})).obj K).obj M)
    (hz : ¬ Function.Surjective (z.1.down (Fin.last (j + 1))).toOrderHom ∨
      ¬ MeetsExtremum d z.1.down) :
    (halfFaces (j + 1)).Mem (((cutMotion j d b sgn).app K).app M z).1 := by
  rcases hz with hz | hz
  · refine Or.inl fun h ↦ hz fun y ↦ ?_
    obtain ⟨x, hx⟩ := h (Fin.cast (congrArg (· + 1) len_cutCell_last) y)
    exact ⟨x, Fin.cast_injective _ hx⟩
  refine Or.inr fun q ↦ ?_
  obtain ⟨⟨e, he⟩, hB⟩ := (mem_cutSelected_M d b sgn _ _ _).1 q.2
  refine (congrArg (fun v ↦ v.1.isLeft) (cutSelected_label d b sgn _ _ q he)).trans ?_
  cases e with
  | false => rfl
  | true =>
    exfalso
    set φ := SSet.stdSimplex.objEquiv z.2
    have hτ := edgeTime_mem φ q.1.2.1
    refine hz ⟨fun i hi ↦ ?_, ?_⟩
    · obtain ⟨h₁, h₂⟩ := hB i
      change (cutBox d φ i).a ((z.1.down i.castSucc).toOrderHom 0) _ < _ at h₁
      change _ < (cutBox d φ i).b ((z.1.down i.castSucc).toOrderHom (Fin.last _)) _ at h₂
      rw [he] at h₁ h₂
      simp [cutBox, hi, cutCurve, standardIntervals] at h₁ h₂
      have h0 := ((z.1.down i.castSucc).toOrderHom 0).isLt
      have h1 := ((z.1.down i.castSucc).toOrderHom (Fin.last _)).isLt
      have hlen : (cutCell j i.castSucc).len = 1 := len_cutShape_of_ne hi
      have e₀ : ((z.1.down i.castSucc).toOrderHom 0 : ℕ) = 0 := by
        by_contra hne
        rw [show ((z.1.down i.castSucc).toOrderHom 0 : ℕ) = 1 by omega] at h₁
        norm_num at h₁
      have e₁ : ((z.1.down i.castSucc).toOrderHom (Fin.last _) : ℕ) = 1 := by
        by_contra hne
        rw [show ((z.1.down i.castSucc).toOrderHom (Fin.last _) : ℕ) = 0 by omega] at h₂
        norm_num at h₂
      intro y
      have hy := y.isLt
      by_cases hy0 : (y : ℕ) = 0
      · exact ⟨0, Fin.ext (e₀.trans hy0.symm)⟩
      · exact ⟨_, Fin.ext (e₁.trans (by omega))⟩
    · obtain ⟨h₁, h₂⟩ := hB (cutAxis j)
      change (cutBox d φ _).a ((z.1.down (cutAxis j).castSucc).toOrderHom 0) _ < _ at h₁
      change _ < (cutBox d φ _).b ((z.1.down (cutAxis j).castSucc).toOrderHom (Fin.last _)) _ at h₂
      rw [he] at h₁ h₂
      simp only [cutBox, if_true, cutIntervals, cutCurve] at h₁ h₂
      have hl : ∀ y : Fin 3, (if d then 1 else 0) < (y : ℕ) →
          cutPlace d (edgeTime M.unop φ q.1.2.1) true ≤
            cutLeft d (edgeTime M.unop φ q.1.2.1) y := by
        intro y hy
        fin_cases y <;> cases d <;> simp [cutLeft, cutPlace, signOf] at hy ⊢ <;>
          linarith [hτ.1, hτ.2]
      have hr : ∀ y : Fin 3, (y : ℕ) ≤ (if d then 1 else 0) →
          cutRight d (edgeTime M.unop φ q.1.2.1) y ≤
            cutPlace d (edgeTime M.unop φ q.1.2.1) true := by
        intro y hy
        fin_cases y <;> cases d <;> simp [cutRight, cutPlace, signOf] at hy ⊢ <;>
          linarith [hτ.1, hτ.2]
      constructor
      · by_contra hlt
        refine (hl _ ?_).not_gt h₁
        change _ < min _ 2
        cases d <;> simp only [Bool.false_eq_true, if_false, if_true] at hlt ⊢ <;> omega
      · by_contra hlt
        refine (hr _ ?_).not_gt h₂
        change min _ 2 ≤ _
        cases d <;> simp only [Bool.false_eq_true, if_false, if_true] at hlt ⊢ <;> omega

end TangleGeneral.DimensionOne
