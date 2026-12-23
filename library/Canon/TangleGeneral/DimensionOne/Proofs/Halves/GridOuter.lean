import Canon.TangleGeneral.DimensionOne.Proofs.Halves.CutGrid
import Canon.TangleGeneral.DimensionOne.Proofs.Halves.OuterConfigurations
import Canon.TangleGeneral.Generation.Proofs.Pair.AlignedMember

/-!
# The outer part of the shape at an aligned turn, in the grid of the cuts

At an aligned turn the strands of the outer part of the shape of a birth lie on the axis, at the
places of the three ends of the grid.  So with the axis of the long cell stretched over the three
cuts the outer part at the start is the grid in two colours: the middle strand has the sign
opposite to that of the turn, and the chirality is the sign times the direction of the turn.

## Main definitions

* `TangleGeneral.DimensionOne.halvesToGrid hR r`: the outer part at the start, in the grid.
* `TangleGeneral.DimensionOne.halvesToOuter k`: the same in the outer part of the shape.
* `TangleGeneral.DimensionOne.endColours sgn`: the colours of the three ends.

## Main results

* `TangleGeneral.DimensionOne.halvesToGrid_gridMember`: **the outer configurations are the grid.**
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherBord HigherTangle HigherCat
open InfinityCat
open TangleGeneral.Generation (forgetSign edgeTime edgeTime_const IsAligned axisStart
  signedTurnsVal)
open TangleGeneral.Labels (LabelledSimplex points)
open TangleGeneral.DimensionZero
open TangleGeneral.Local (Sub insertAt)
open Canon (mapSpace)

noncomputable section

namespace TangleGeneral.DimensionOne

variable {j : ℕ} {R : Fin (j + 1 + (0 + 1)) → SimplexCategory}

/-- The stretch of a direction: three in the axis, one in the others. -/
def gridFactor (i : Fin (j + 1 + 1)) : ℕ :=
  if (i : ℕ) = j then 3 else 1

/-- A stretched gap of the long cell is one of the grid. -/
theorem mul_gridFactor_lt (hR : IsGridIndex R) (i : Fin (j + 1 + 1))
    (x : Fin ((longCell (j + 1) i).len + 1)) : (x : ℕ) * gridFactor i < (R i).len + 1 := by
  have hx := x.isLt
  rw [hR, gridFactor]
  cases i using Fin.lastCases with
  | last =>
    simp only [len_longCell_last] at hx
    simp only [Fin.val_last, if_neg (show ¬(j + 1 < j) by omega), if_neg (show j + 1 ≠ j by omega)]
    omega
  | cast i =>
    simp only [len_longCell_castSucc] at hx
    have hi := i.isLt
    simp only [Fin.val_castSucc]
    split_ifs <;> omega

/-- **The long cell with its axis stretched over the three cuts.** -/
def longToGrid (hR : IsGridIndex R) : longCell (j + 1) ⟶ R := fun i ↦
  SimplexCategory.Hom.mk
    ⟨fun x ↦ ⟨(x : ℕ) * gridFactor i, mul_gridFactor_lt hR i x⟩,
      fun _ _ h ↦ Nat.mul_le_mul_right _ h⟩

variable (hR : IsGridIndex R) {K : Fin (j + 1 + (0 + 1)) → SimplexCategory}
  (g : K ⟶ longCell (j + 1))

/-- The stretched time is the time. -/
theorem val_longToGrid_last (x : Fin ((K (Fin.last (j + 1))).len + 1)) :
    (((g ≫ longToGrid hR) (Fin.last (j + 1))).toOrderHom x : ℕ) = timeSelect g x := by
  change ((g (Fin.last (j + 1))).toOrderHom x : ℕ) * gridFactor (Fin.last (j + 1)) = _
  rw [gridFactor, if_neg (by simp), mul_one]
  rfl

/-- The stretched space is the space, stretched in the axis. -/
theorem val_longToGrid_castSucc (i : Fin (j + 1 + 0)) (x : Fin ((K i.castSucc).len + 1)) :
    (((g ≫ longToGrid hR) i.castSucc).toOrderHom x : ℕ) =
      (spaceSelect g i x : ℕ) * if i = cutAxis j then 3 else 1 := by
  change ((g i.castSucc).toOrderHom x : ℕ) * gridFactor i.castSucc = _
  rw [gridFactor]
  simp only [Fin.val_castSucc, Fin.ext_iff, Fin.val_last]
  rfl

/-- The boxes are the standard ones of the long cell. -/
theorem gridBox_longToGrid (l : ℕ) (i : Fin (j + 1 + 0)) :
    (gridBox R l i).reindex ((g ≫ longToGrid hR) i.castSucc).toOrderHom =
      (standardIntervals 1 l).reindex (spaceSelect g i) := by
  have hx : ∀ x, (spaceSelect g i x : ℕ) = 0 ∨ (spaceSelect g i x : ℕ) = 1 := fun x ↦ by
    omega
  by_cases h : i = cutAxis j
  · refine IntSimplex.ext (funext fun x ↦ funext fun s ↦ ?_)
      (funext fun x ↦ funext fun s ↦ ?_) <;>
      simp only [IntSimplex.reindex, gridBox, h, gridIntervals, standardIntervals,
        clampFour] <;>
      simp only [val_longToGrid_castSucc, if_true] <;>
      subst h <;> rcases hx x with e | e <;> simp [gridLeft, gridRight, e] <;> norm_num
  · refine IntSimplex.ext (funext fun x ↦ funext fun s ↦ ?_)
      (funext fun x ↦ funext fun s ↦ ?_) <;>
      simp only [IntSimplex.reindex, gridBox, h, if_false, standardIntervals,
        val_longToGrid_castSucc, mul_one]

/-- The ends are in the open cube. -/
theorem abs_gridCurve_lt (l : ℕ) (e : Fin 3) (s : ExtSimplex l) (i : Fin (j + 1 + 0)) :
    |(gridCurve l e).toFun s i| < 1 := by
  simp only [gridCurve]
  split_ifs
  · fin_cases e <;> norm_num [gridPlace]
  · norm_num

/-- A box of a selection missing an end of the space meets no point of the open cube. -/
theorem one_le_abs_of_mem_box {l : ℕ} {i : Fin (j + 1)}
    (hi : ¬ Function.Surjective (g i.castSucc).toOrderHom) {y : ℝ} {s : ExtSimplex l}
    (h₁ : ((standardIntervals 1 l).reindex (spaceSelect g i)).a 0 s < y)
    (h₂ : y < ((standardIntervals 1 l).reindex (spaceSelect g i)).b (Fin.last _) s) :
    ¬|y| < 1 := fun habs ↦ by
  have e : spaceSelect g i (Fin.last _) = spaceSelect g i 0 := by
    by_contra hn
    refine not_surjective_spaceSelect (g := g) hi fun x ↦ ?_
    by_cases hx : x = spaceSelect g i 0
    exacts [⟨0, hx.symm⟩, ⟨Fin.last _, by omega⟩]
  simp only [IntSimplex.reindex, e] at h₁ h₂
  exact not_mem_standardIntervals _ _ habs ⟨h₁.le, h₂.le⟩

/-- A selection of one time is constant in the grid. -/
theorem val_longToGrid_eq (h : ∀ x y, (g (Fin.last (j + 1))).toOrderHom x =
      (g (Fin.last (j + 1))).toOrderHom y) (x : Fin ((K (Fin.last (j + 1))).len + 1)) :
    (((g ≫ longToGrid hR) (Fin.last (j + 1))).toOrderHom x : ℕ) = timeSelect g 0 :=
  (val_longToGrid_last hR g x).trans (congrArg
    (fun t ↦ ((Fin.cast (congrArg (· + 1) (len_longCell_last (j + 1))) t : Fin 3) : ℕ)) (h x 0))

variable (r sgn : Bool)

/-- Outside the interiors of the halves no end changes within its box. -/
theorem mem_gridPart_longToGrid {L : SimplexCategoryᵒᵖ}
    {g : ((representable.{0} (longCell (j + 1))).obj (op K)).obj L}
    (hg : (halvesBoundary (j + 1)).Mem g) :
    (gridPart R r).Mem (K := op K) (l := L) (g.down ≫ longToGrid hR).op := by
  intro e he
  rcases hg with ⟨i, hi⟩ | h
  · exfalso
    obtain ⟨h₁, h₂⟩ := he i
    exact one_le_abs_of_mem_box g.down hi
      (lt_of_eq_of_lt (congrArg (fun J : IntSimplex _ 0 ↦ J.a 0 (ExtSimplex.vertex 0))
        (gridBox_longToGrid hR g.down 0 i)).symm h₁)
      (lt_of_lt_of_eq h₂ (congrArg (fun J : IntSimplex _ 0 ↦ J.b (Fin.last _) (ExtSimplex.vertex 0))
        (gridBox_longToGrid hR g.down 0 i))) (abs_gridCurve_lt 0 e (ExtSimplex.vertex 0) i)
  · by_cases hs : gridSide r e (timeSelect g.down 0)
    · exact Or.inl fun x ↦ (val_longToGrid_eq hR g.down h x).symm ▸ hs
    · exact Or.inr fun x hx ↦ hs ((val_longToGrid_eq hR g.down h x) ▸ hx)

/-- **The outer part at the start, in the grid.** -/
def halvesToGrid : (halvesBoundary (j + 1)).toDiagram ⟶ (gridPart R r).toDiagram where
  app _ :=
    { app := fun _ ↦ ↾fun z ↦
        ⟨(z.1.down ≫ longToGrid hR).op, mem_gridPart_longToGrid hR r z.2⟩
      naturality := fun _ _ _ ↦ rfl }
  naturality _ _ _ := rfl

/-- **The outer part at the start, in the outer part of the shape.** -/
def halvesToOuter (k : ℕ) : (halvesBoundary k).toDiagram ⟶ (birthShapeOuter k).toDiagram :=
  Sub.lift ((halvesBoundary k).ι ≫ shapeStart k) (birthShapeOuter k) fun z ↦
    Or.inl ⟨atStart_shapeStart k _, z.2⟩

/-- The colours of the three ends: the sign of the turn, and its opposite in the middle. -/
def endColours (e : Fin 3) : Bool :=
  if e = 1 then !sgn else sgn

variable {r sgn} (a : (signedTurns (j + 1)) _⦋0⦌)

/-- The end of a strand with a coefficient at an aligned turn. -/
theorem smul_turnDirections (ha : IsAligned (signedTurnsVal a (ExtSimplex.vertex 0)).1)
    {l : SimplexCategoryᵒᵖ} (s : ExtSimplex l.unop.len) (c : ℝ) :
    c • (turnDirections ((forgetSign 0 (j + 1)).app l
        ((signedTurns (j + 1)).map (SimplexCategory.const l.unop ⦋0⦌ 0).op a))).curve.toFun s =
      fun i ↦ if i = cutAxis j then c * axisStart (signedTurnsVal a (ExtSimplex.vertex 0)).1
        else 0 := by
  have hs : ExtSimplex.map (SimplexCategory.const l.unop ⦋0⦌ 0).toOrderHom s =
      ExtSimplex.vertex 0 := Subsingleton.elim _ _
  funext i
  change c * Generation.startVector (signedTurnsVal a
    (ExtSimplex.map (SimplexCategory.const l.unop ⦋0⦌ 0).toOrderHom s)).1 (Sum.inr i.castSucc) = _
  rw [hs]
  by_cases h : i = cutAxis j
  · subst h
    rw [if_pos rfl]
    rfl
  · rw [if_neg h]
    exact mul_eq_zero_of_right _ (ha.2 i h)

/-- The strands at a time are the ends present there. -/
theorem exists_gridPlace_iff {ax : ℝ} (hr : signOf sgn * ax = signOf r) (t : Fin 3) (x : ℝ) :
    (∃ e, gridSide r e t ∧ x = gridPlace e) ↔
      if t = 1 then ∃ i, x = middleCoefficient i * ax
      else x = ((t : ℕ) - 1 : ℝ) * (signOf sgn / 2) * ax := by
  have hax : ax = signOf sgn * signOf r := by
    rw [← hr, ← mul_assoc, signOf_mul_self, one_mul]
  subst hax
  simp only [Fin.exists_fin_succ, IsEmpty.exists_iff, or_false, gridSide, gridPlace,
    middleCoefficient]
  cases r <;> cases sgn <;> fin_cases t <;> simp [signOf] <;> norm_num <;> tauto

/-- The ends present in a box of the outer part at the start are the strands there. -/
theorem mem_outerPoints_iff (ha : IsAligned (signedTurnsVal a (ExtSimplex.vertex 0)).1)
    (hr : signOf sgn * axisStart (signedTurnsVal a (ExtSimplex.vertex 0)).1 = signOf r)
    {L : SimplexCategoryᵒᵖ}
    (hg : (halvesBoundary (j + 1)).Mem (K := op K) (l := L) (ULift.up g))
    {w : (Δ[1] : SSet.{0}).obj L}
    (hb : firstSign (ContinuousMap.snd.comp (signedTurnsVal ((signedTurns (j + 1)).map
      (SimplexCategory.const L.unop ⦋0⦌ 0).op a))) = signOf sgn)
    (hτ : ∀ s : ExtSimplex L.unop.len, edgeTime L.unop (SSet.stdSimplex.objEquiv w) s.1 = 0)
    {x : Total 0 (j + 1 + 0) L.unop.len}
    (hx : x.2 ∈ boxFamily (fun i : Fin (j + 1 + 0) ↦
      (standardIntervals 1 L.unop.len).reindex (spaceSelect g i))) :
    let b := (signedTurns (j + 1)).map (SimplexCategory.const L.unop ⦋0⦌ 0).op a
    (∃ e, GridKeep r (g ≫ longToGrid hR) e ∧ x.2.1 = (gridCurve L.unop.len e).toFun x.2.2) ↔
      x ∈ (outerPoints (turnDirections ((forgetSign 0 (j + 1)).app L b)) (timeSelect g 0)
        (ContinuousMap.snd.comp (signedTurnsVal b)) (SSet.stdSimplex.objEquiv w)).M := by
  intro b
  replace hb : firstSign (ContinuousMap.snd.comp (signedTurnsVal b)) = signOf sgn := hb
  rcases hg with ⟨i, hi⟩ | h
  · -- nothing lies in a box missing an end of the space
    have hno := one_le_abs_of_mem_box g hi (hx i).1 (hx i).2
    refine iff_of_false (fun ⟨e, _, he⟩ ↦ hno ?_) fun h ↦ hno ?_
    · rw [he]
      exact abs_gridCurve_lt _ _ _ _
    · rw [outerPoints] at h
      split_ifs at h <;>
      · obtain ⟨e, he⟩ := (mem_cellPoints_M _ _ _).1 h
        rw [he]
        exact CubePoints.abs_lt _ _ _ _
  have hkeep : ∀ e, GridKeep r (g ≫ longToGrid hR) e ↔ gridSide r e (timeSelect g 0) := fun e ↦
    ⟨fun he ↦ val_longToGrid_eq hR g h 0 ▸ he 0,
      fun he y ↦ (val_longToGrid_eq hR g h y).symm ▸ he⟩
  simp only [hkeep]
  have hline : ∀ c : ℝ, (x.2.1 = fun i ↦ if i = cutAxis j then c else 0) ↔
      (x.2.1 (cutAxis j) = c ∧ ∀ i, i ≠ cutAxis j → x.2.1 i = 0) := fun c ↦
    ⟨fun e ↦ ⟨by rw [e]; exact if_pos rfl, fun i hi ↦ by rw [e]; exact if_neg hi⟩,
      fun ⟨e₁, e₂⟩ ↦ funext fun i ↦ by
        by_cases hi : i = cutAxis j
        · rw [if_pos hi, hi, e₁]
        · rw [if_neg hi, e₂ i hi]⟩
  have hu : ∀ c : ℝ,
      c • (turnDirections ((forgetSign 0 (j + 1)).app L b)).curve.toFun x.2.2 =
        fun i ↦ if i = cutAxis j then
          c * axisStart (signedTurnsVal a (ExtSimplex.vertex 0)).1 else 0 :=
    fun c ↦ smul_turnDirections a ha x.2.2 c
  have E := exists_gridPlace_iff hr (timeSelect g 0) (x.2.1 (cutAxis j))
  rw [outerPoints]
  by_cases ht : timeSelect g 0 = 1
  · rw [if_pos ht] at E ⊢
    rw [mem_cellPoints_M]
    simp only [middlePoints, linePoints, lineCurve, hu, gridCurve, hline]
    simp only [← and_assoc, exists_and_right]
    rw [E]
  · rw [if_neg ht] at E ⊢
    rw [mem_cellPoints_M]
    simp only [sidePoints, linePoints, lineCurve, hu, gridCurve, hline,
      sideCoefficient, hb, hτ, sub_zero, mul_one, exists_const]
    simp only [← and_assoc, exists_and_right]
    rw [E]

/-- **An end of the grid among the strands has the colour of the strand.** -/
theorem endColours_eq_label (ha : IsAligned (signedTurnsVal a (ExtSimplex.vertex 0)).1)
    (hsgn : sgn = (signedTurnsVal a (ExtSimplex.vertex 0)).2)
    (hr : signOf sgn * axisStart (signedTurnsVal a (ExtSimplex.vertex 0)).1 = signOf r)
    {L : SimplexCategoryᵒᵖ} {w : (Δ[1] : SSet.{0}).obj L} {e : Fin 3}
    (hside : gridSide r e (timeSelect g 0))
    {σ : LabelledSimplex (basePlanes (j + 1) Bool) (fun _ : Fin (j + 1 + 0) ↦ 1) L.unop.len}
    (hσ : σ = outerPoints (turnDirections ((forgetSign 0 (j + 1)).app L
        ((signedTurns (j + 1)).map (SimplexCategory.const L.unop ⦋0⦌ 0).op a)))
      (timeSelect g 0) (ContinuousMap.snd.comp (signedTurnsVal
        ((signedTurns (j + 1)).map (SimplexCategory.const L.unop ⦋0⦌ 0).op a)))
      (SSet.stdSimplex.objEquiv w))
    (q' : points σ.M)
    (hx : (fun i ↦ q'.1.1 (Sum.inr i)) = (gridCurve L.unop.len e).toFun q'.1.2) :
    endColours sgn e = σ.label q' := by
  let b := (signedTurns (j + 1)).map (SimplexCategory.const L.unop ⦋0⦌ 0).op a
  have hax : axisStart (signedTurnsVal a (ExtSimplex.vertex 0)).1 ≠ 0 := fun h ↦ by
    rw [h, mul_zero] at hr
    exact signOf_ne_zero r hr.symm
  have hsg : ∀ y, (signedTurnsVal b y).2 = sgn := fun y ↦
    (congrArg (fun v ↦ (signedTurnsVal a v).2) (Subsingleton.elim _ _)).trans hsgn.symm
  have hb' : ∀ y, (ContinuousMap.snd.comp (signedTurnsVal b)) y = sgn := hsg
  have hmid : e = 1 → timeSelect g 0 = 1 := fun h' ↦ Fin.ext (by
    subst h'
    cases r <;> simpa [gridSide] using hside)
  by_cases ht : timeSelect g 0 = 1
  · rw [outerPoints, if_pos ht] at hσ
    subst hσ
    obtain ⟨i, hi⟩ := (mem_cellPoints_M (a := basePlanes (j + 1) Bool) _ _ _).1 q'.2
    refine Eq.trans ?_ (cellPoints_label _ _ q' hi).symm
    have hi' := congrFun (hx.symm.trans hi) (cutAxis j)
    simp only [middlePoints, linePoints, lineCurve] at hi'
    erw [smul_turnDirections a ha] at hi'
    simp only [gridCurve, if_true] at hi'
    have hie : i = 1 ↔ e = 1 := by
      revert hi'
      fin_cases e <;> fin_cases i <;> norm_num [gridPlace, middleCoefficient, hax]
    simp only [endColours, middleColour, ContinuousMap.comp_apply, ContinuousMap.coe_mk]
    simp only [hie]
    split_ifs <;> simp only [b, ← ContinuousMap.comp_apply, hb']
  · rw [outerPoints, if_neg ht] at hσ
    subst hσ
    obtain ⟨i, hi⟩ := (mem_cellPoints_M (a := basePlanes (j + 1) Bool) _ _ _).1 q'.2
    refine Eq.trans ?_ (cellPoints_label _ _ q' hi).symm
    rw [endColours, if_neg fun h' ↦ ht (hmid h')]
    exact (hsg _).symm

/-- **The outer configurations at an aligned turn are the grid in two colours.** -/
theorem halvesToGrid_gridMember (ha : IsAligned (signedTurnsVal a (ExtSimplex.vertex 0)).1)
    (hsgn : sgn = (signedTurnsVal a (ExtSimplex.vertex 0)).2)
    (hr : signOf sgn * axisStart (signedTurnsVal a (ExtSimplex.vertex 0)).1 = signOf r) :
    halvesToGrid hR r ≫ gridMember r hR (endColours sgn) (basePlanes (j + 1) Bool) =
      halvesToOuter (j + 1) ≫ insertAt _ a ≫ outerConfigurations (j + 1) := by
  refine diagram_hom_ext fun K L z ↦ ?_
  obtain ⟨⟨g⟩, hg⟩ := z
  let b := (signedTurns (j + 1)).map (SimplexCategory.const L.unop ⦋0⦌ 0).op a
  let w : (Δ[1] : SSet.{0}).obj L :=
    (Δ[1] : SSet.{0}).map (SimplexCategory.const L.unop ⦋0⦌ 0).op
      (SSet.stdSimplex.obj₀Equiv.symm 0)
  change ((gridPoints r hR (endColours sgn) (basePlanes (j + 1) Bool) (g ≫ longToGrid hR)
        L.unop.len).reindex fun i : Fin (j + 1 + 0) ↦
          ((g ≫ longToGrid hR) i.castSucc).toOrderHom,
      (standardIntervals _ _).reindex ((g ≫ longToGrid hR) (Fin.last (j + 1))).toOrderHom) =
    outerValue g w b
  have hI : ∀ i : Fin (j + 1 + 0), (gridBox R L.unop.len i).reindex
      ((g ≫ longToGrid hR) i.castSucc).toOrderHom =
        (standardIntervals 1 L.unop.len).reindex (spaceSelect g i) :=
    gridBox_longToGrid hR g _
  have hb : firstSign (ContinuousMap.snd.comp (signedTurnsVal b)) = signOf sgn :=
    (congrArg (fun v ↦ signOf (signedTurnsVal a v).2) (Subsingleton.elim _ _)).trans
      (congrArg signOf hsgn.symm)
  have hτ : ∀ s : ExtSimplex L.unop.len,
      edgeTime L.unop (SSet.stdSimplex.objEquiv w) s.1 = 0 := fun s ↦ by
    have e : SSet.stdSimplex.objEquiv w = SimplexCategory.const L.unop ⦋1⦌ 0 :=
      SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun _ ↦ rfl))
    rw [e, edgeTime_const]
    simp
  refine Prod.ext ?_ ?_
  rotate_left
  · refine IntSimplex.ext (funext fun x ↦ funext fun s ↦ ?_)
      (funext fun x ↦ funext fun s ↦ ?_) <;>
      simp only [IntSimplex.reindex, standardIntervals, val_longToGrid_last] <;>
      rfl
  have key := fun x ↦ mem_outerPoints_iff hR g a ha hr hg hb hτ (x := x)
  refine LabelledSimplex.ext_label (PBordSimplex.ext (funext fun i ↦ ?_) (Set.ext fun x ↦ ?_))
    fun q hq hq' ↦ ?_
  · exact (hI i).trans (congrArg (IntSimplex.reindex (spaceSelect g i))
      (congrFun (outerPoints_I _ _ _ _) i).symm)
  · change (x ∈ (gridPoints r hR _ _ _ _).M ∧ x.2 ∈ boxFamily fun i : Fin (j + 1 + 0) ↦
      (gridBox R L.unop.len i).reindex _) ↔ (x ∈ (outerPoints _ _ _ _).M ∧ _)
    rw [mem_gridPoints_M]
    simp only [hI, outerPoints_I]
    exact and_congr_left fun hx ↦ key x hx
  · obtain ⟨e, he, hx⟩ := (mem_gridPoints_M r hR _ _ _ _).1 hq.1
    refine (gridPoints_label r hR _ _ _ he ⟨q, hq.1⟩ hx).trans ?_
    have hbox : (fun i ↦ q.1 (Sum.inr i), q.2) ∈ boxFamily (fun i : Fin (j + 1 + 0) ↦
        (standardIntervals 1 L.unop.len).reindex (spaceSelect g i)) :=
      (congrArg (fun J ↦ ((fun i ↦ q.1 (Sum.inr i)), q.2) ∈ boxFamily J)
        (funext hI)).mp hq.2
    rcases hg with ⟨i, hi⟩ | h
    · -- no point lies in a box missing an end of the space
      exfalso
      refine one_le_abs_of_mem_box g hi (hbox i).1 (hbox i).2 ?_
      exact (congrArg (fun y : ℝ ↦ |y|) (congrFun hx i)).trans_lt
        (abs_gridCurve_lt _ _ _ _)
    have hside : gridSide r e (timeSelect g 0) := by
      have := he 0
      rwa [val_longToGrid_last] at this
    suffices h' : ∀ σ, σ = outerPoints (turnDirections ((forgetSign 0 (j + 1)).app L b))
        (timeSelect g 0) (ContinuousMap.snd.comp (signedTurnsVal b))
        (SSet.stdSimplex.objEquiv w) →
        ∀ q' : points σ.M, q'.1 = q → endColours sgn e = σ.label q' from h' _ rfl ⟨q, hq'.1⟩ rfl
    intro σ hσ q' hq''
    refine endColours_eq_label g a ha hsgn hr hside hσ q' ?_
    rw [hq'']
    exact hx

end TangleGeneral.DimensionOne
