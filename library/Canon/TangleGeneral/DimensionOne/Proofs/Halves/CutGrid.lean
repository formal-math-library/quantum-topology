import Canon.TangleGeneral.DimensionOne.Proofs.Halves.CutRows

/-!
# The two cut rows of a zigzag in two colours

At an aligned turn the three ends of a zigzag lie on the axis: one below the middle time, three at
it and one above it.  Cut the axis on either side of the middle end, as the two rows are cut.  The
selections on which no end changes within its box move in configurations with intervals of time:
each end is kept when all the selected times are on its side.

## Main definitions

* `TangleGeneral.DimensionOne.gridPart R r`: the selections on which no end changes.
* `TangleGeneral.DimensionOne.gridMember r hR col a`: their configurations with intervals of time.

## Main results

* `TangleGeneral.DimensionOne.mem_gridPoints_M`, `gridPoints_label`: their points and colours.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherBord HigherTangle
open InfinityCat TangleGeneral.DimensionZero
open TangleGeneral.Labels (LabelledSimplex)
open Canon (mapSpace)

attribute [local instance] RealGrassmannian.topology

noncomputable section

namespace TangleGeneral.DimensionOne

variable {j : ℕ} {R : Fin (j + 1 + (0 + 1)) → SimplexCategory}

/-- The lengths of the cell of two cut rows. -/
abbrev IsGridIndex (R : Fin (j + 1 + (0 + 1)) → SimplexCategory) : Prop :=
  ∀ i : Fin (j + 1 + (0 + 1)),
    (R i).len = if (i : ℕ) < j then 1 else if (i : ℕ) = j then 3 else 2

/-- The index of one of the four cuts. -/
def clampFour {n : ℕ} (x : Fin (n + 1)) : Fin 4 :=
  ⟨min x 3, by omega⟩

/-- The lower ends of the cuts. -/
def gridLeft : Fin 4 → ℝ :=
  ![-3, -1 / 4, 1 / 8, 1]

/-- The upper ends of the cuts. -/
def gridRight : Fin 4 → ℝ :=
  ![-1, -1 / 8, 1 / 4, 3]

/-- The cuts are in order. -/
theorem gridCuts_spec :
    (∀ x, gridLeft x < gridRight x) ∧ Monotone gridLeft ∧ Monotone gridRight := by
  refine ⟨fun x ↦ ?_, Fin.monotone_iff_le_succ.2 fun x ↦ ?_,
    Fin.monotone_iff_le_succ.2 fun x ↦ ?_⟩ <;>
    fin_cases x <;> simp [gridLeft, gridRight] <;> norm_num

/-- The intervals of the axis. -/
def gridIntervals (n l : ℕ) : IntSimplex n l where
  a x _ := gridLeft (clampFour x)
  b x _ := gridRight (clampFour x)
  smooth_a _ := ExtSimplex.isSmooth_const _
  smooth_b _ := ExtSimplex.isSmooth_const _
  lt _ _ := gridCuts_spec.1 _
  a_mono _ _ h _ := gridCuts_spec.2.1 (min_le_min_right 3 (Fin.le_def.1 h))
  b_mono _ _ h _ := gridCuts_spec.2.2 (min_le_min_right 3 (Fin.le_def.1 h))

/-- The intervals of the directions of the space. -/
def gridBox (R : Fin (j + 1 + (0 + 1)) → SimplexCategory) (l : ℕ) (i : Fin (j + 1 + 0)) :
    IntSimplex (R i.castSucc).len l :=
  if i = cutAxis j then gridIntervals _ _ else standardIntervals _ _

/-- The place of an end on the axis. -/
def gridPlace (e : Fin 3) : ℝ :=
  ((e : ℕ) - 1) / 2

/-- An end at its place. -/
def gridCurve (l : ℕ) (e : Fin 3) : ExtCurve (j + 1 + 0) l where
  toFun _ i := if i = cutAxis j then gridPlace e else 0
  smooth := ExtSimplex.isSmooth_const _

/-- The times at which an end is present: the first below the middle time and the last above it,
in the other order for `r = false`. -/
def gridSide (r : Bool) (e : Fin 3) (t : ℕ) : Prop :=
  ![t ≤ 1, t = 1, 1 ≤ t] (bif r then e else e.rev)

/-- The gap of an end. -/
def gridGap (hR : IsGridIndex R) (e : Fin 3) :
    DeltaN.Cell fun i : Fin (j + 1 + 0) ↦ R i.castSucc := fun i ↦
  ⟨if i = cutAxis j then (e : ℕ) else 0, by
    rw [hR]
    have := e.isLt
    have hi : i = cutAxis j ↔ (i : ℕ) = j := Fin.ext_iff
    have := i.isLt
    simp only [Fin.val_castSucc, hi]
    split_ifs <;> omega⟩

/-- Ends at different places are different. -/
theorem gridCurve_injective {l : ℕ} {e e' : Fin 3} {s : ExtSimplex l}
    (h : (gridCurve (j := j) l e).toFun s = (gridCurve l e').toFun s) : e = e' := by
  have h' := congrFun h (cutAxis j)
  simp only [gridCurve, if_true] at h'
  fin_cases e <;> fin_cases e' <;> first | rfl | (norm_num [gridPlace] at h')

variable {K K' : Fin (j + 1 + (0 + 1)) → SimplexCategory}

/-- An end lies in the box of a selection. -/
def InBox (g : K ⟶ R) (e : Fin 3) : Prop :=
  ((gridCurve 0 e).toFun (ExtSimplex.vertex 0), ExtSimplex.vertex 0) ∈
    boxFamily fun i : Fin (j + 1 + 0) ↦
      (gridBox R 0 i).reindex (g i.castSucc).toOrderHom

/-- An end is present at every selected time. -/
def GridKeep (r : Bool) (g : K ⟶ R) (e : Fin 3) : Prop :=
  ∀ x, gridSide r e ((g (Fin.last (j + 1))).toOrderHom x)

/-- Selections keep the box within. -/
theorem InBox.of_comp {g : K ⟶ R} (h : K' ⟶ K) {e : Fin 3} (he : InBox (h ≫ g) e) :
    InBox g e := fun i ↦
  ⟨((gridBox R 0 i).a_mono _ _ ((g i.castSucc).toOrderHom.monotone (Fin.zero_le _)) _).trans_lt
      (he i).1,
    (he i).2.trans_le
      ((gridBox R 0 i).b_mono _ _ ((g i.castSucc).toOrderHom.monotone (Fin.le_last _)) _)⟩

variable (r : Bool) (R) in
/-- **The selections on which no end changes within its box.** -/
def gridPart : Local.Sub (mapSpace.corep (op R)) :=
  Local.Sub.ofMem
    (fun {_ _} f ↦ ∀ e, InBox f.unop e →
      GridKeep r f.unop e ∨ ∀ x, ¬ gridSide r e ((f.unop (Fin.last (j + 1))).toOrderHom x))
    (fun _ _ h ↦ h)
    fun a _ f h e he ↦ (h e (he.of_comp a.unop)).imp (fun h x ↦ h _) fun h x ↦ h _

variable (r : Bool) {P : Type} [TopologicalSpace P] (hR : IsGridIndex R) (col : Fin 3 → P)

open Classical in
/-- The ends present, with their colours. -/
def gridColoured (g : K ⟶ R) (l : ℕ) :
    ColouredSpread P (fun i : Fin (j + 1 + 0) ↦ R i.castSucc) l where
  points := (Finset.univ.filter fun e ↦ GridKeep r g e).image fun e ↦
    (ContinuousMap.const _ (col e), gridCurve l e, gridGap hR e)
  eq_of_toFun_eq x hx y hy s h := by
    obtain ⟨e, -, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨e', -, rfl⟩ := Finset.mem_image.1 hy
    rw [gridCurve_injective h]
  lt_of_cell_lt x hx y hy i h s := by
    obtain ⟨e, -, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨e', -, rfl⟩ := Finset.mem_image.1 hy
    simp only [gridGap, Fin.lt_def] at h
    by_cases hi : i = cutAxis j
    · simp only [hi, if_true] at h
      simp only [gridCurve, hi, if_true, gridPlace]
      gcongr
    · simp only [if_neg hi, lt_self_iff_false] at h

/-- Its points. -/
theorem mem_gridColoured {g : K ⟶ R} {l : ℕ}
    {x : C(ExtSimplex l, P) × (ExtCurve (j + 1 + 0) l × DeltaN.Cell fun i : Fin (j + 1 + 0) ↦
      R i.castSucc)} :
    x ∈ (gridColoured r hR col g l).points ↔
      ∃ e, GridKeep r g e ∧ (ContinuousMap.const _ (col e), gridCurve l e, gridGap hR e) = x := by
  classical
  simp [gridColoured]

/-- The cuts fit the ends. -/
theorem fits_gridColoured (g : K ⟶ R) (l : ℕ) :
    (gridColoured r hR col g l).uncolour.Fits (gridBox R l) := by
  intro p hp i s
  obtain ⟨u, hu⟩ := ColouredSpread.mem_uncolour.1 hp
  obtain ⟨e, -, he⟩ := (mem_gridColoured r hR col).1 hu
  obtain ⟨-, rfl⟩ := Prod.ext_iff.1 he
  by_cases h : i = cutAxis j
  · subst h
    simp only [gridBox, gridIntervals, gridCurve, if_true, clampFour, gridGap, Fin.val_castSucc,
      Fin.val_succ]
    fin_cases e <;> constructor <;> norm_num [gridLeft, gridRight, gridPlace]
  · simp only [gridBox, gridCurve, standardIntervals, Fin.val_castSucc, Fin.val_succ, gridGap, h,
      if_false]
    norm_num

variable (a : C(P, RealGrassmannian (0 + (j + 1))
  (EuclideanSpace ℝ (Fin 0 ⊕ Fin ((j + 1) + 0)))))

/-- The configuration of the ends present, on the whole grid. -/
def gridPoints (g : K ⟶ R) (l : ℕ) :
    LabelledSimplex a (fun i : Fin (j + 1 + 0) ↦ (R i.castSucc).len) l :=
  ofColouredSpread a (K := fun i : Fin (j + 1 + 0) ↦ R i.castSucc) (gridBox R l)
    (gridColoured r hR col g l) (fits_gridColoured r hR col g l)

/-- Its points are the ends present. -/
theorem mem_gridPoints_M (g : K ⟶ R) {l : ℕ} (x : Total 0 (j + 1 + 0) l) :
    x ∈ (gridPoints r hR col a g l).M ↔
      ∃ e, GridKeep r g e ∧ x.2.1 = (gridCurve l e).toFun x.2.2 := by
  classical
  change (∃ q ∈ ((gridColoured r hR col g l).uncolour.points.image Prod.fst),
    x.2.1 = q.toFun x.2.2) ↔ _
  simp only [Finset.mem_image, ColouredSpread.mem_uncolour, mem_gridColoured]
  constructor
  · rintro ⟨_, ⟨p, ⟨u, e, he, e'⟩, rfl⟩, hx⟩
    exact ⟨e, he, by rw [hx, ← congrArg (fun y ↦ y.2.1) e']⟩
  · rintro ⟨e, he, hx⟩
    exact ⟨_, ⟨_, ⟨_, e, he, rfl⟩, rfl⟩, hx⟩

/-- Their labels are the colours. -/
theorem gridPoints_label (g : K ⟶ R) {l : ℕ} {e : Fin 3} (he : GridKeep r g e)
    (q : Labels.points (gridPoints r hR col a g l).M)
    (hq : (fun i ↦ q.1.1 (Sum.inr i)) = (gridCurve l e).toFun q.1.2) :
    (gridPoints r hR col a g l).label q = col e :=
  curveColour_eq _ _ _ ((mem_gridColoured r hR col).2 ⟨e, he, rfl⟩) q hq

/-- A point in the box of a selection is an end in its box. -/
theorem inBox_of_mem {g : K ⟶ R} {l : ℕ} {e : Fin 3} {x : Total 0 (j + 1 + 0) l}
    (hx : x.2.1 = (gridCurve l e).toFun x.2.2)
    (h : x.2 ∈ boxFamily fun i : Fin (j + 1 + 0) ↦
      (gridBox R l i).reindex (g i.castSucc).toOrderHom) : InBox g e := by
  intro i
  obtain ⟨h₁, h₂⟩ := h i
  rw [hx] at h₁ h₂
  by_cases hi : i = cutAxis j <;>
    simp only [gridBox, gridCurve, IntSimplex.reindex, gridIntervals, standardIntervals, hi,
      if_true, if_false] at h₁ h₂ ⊢ <;>
    exact ⟨h₁, h₂⟩

/-- **The selections on which no end changes, in configurations with intervals of time.** -/
def gridMember : (gridPart R r).toDiagram ⟶ timedLabelled (k := j + 1) (n := 0) a where
  app K :=
    { app := fun L ↦ TypeCat.ofHom fun z ↦
        (((gridPoints r hR col a z.1.unop L.unop.len).reindex
            fun i : Fin (j + 1 + 0) ↦ (z.1.unop i.castSucc).toOrderHom :
          LabelledSimplex a (fun i : Fin (j + 1 + 0) ↦ (K.unop i.castSucc).len) L.unop.len),
          (standardIntervals (R (Fin.last (j + 1))).len L.unop.len).reindex
            (z.1.unop (Fin.last (j + 1))).toOrderHom)
      naturality := fun L L' θ ↦ by
        ext z : 3
        refine Prod.ext ?_ rfl
        refine Eq.trans ?_ (LabelledSimplex.spatial_reindex θ.unop.toOrderHom _ _).symm
        refine congrArg (LabelledSimplex.reindex _) ?_
        refine LabelledSimplex.ext_label (PBordSimplex.ext (funext fun i ↦ ?_)
          (Set.ext fun x ↦ ?_)) fun q hq hq' ↦ ?_
        · change gridBox R _ i = (gridBox R _ i).spatial _
          by_cases hi : i = cutAxis j <;> simp only [gridBox, hi, if_true, if_false] <;> rfl
        · refine (mem_gridPoints_M r hR col a _ x).trans ?_
          exact (mem_gridPoints_M r hR col a _ (x.1, x.2.1, ExtSimplex.map _ x.2.2)).symm
        · obtain ⟨e, he, hx⟩ := (mem_gridPoints_M r hR col a _ _).1 hq
          exact (gridPoints_label r hR col a _ he ⟨q, hq⟩ hx).trans
            (gridPoints_label r hR col a _ he ⟨(q.1, ExtSimplex.map _ q.2), hq'⟩ hx).symm }
  naturality K K' b := by
    ext L z : 4
    refine Prod.ext ?_ rfl
    let g : K.unop ⟶ R := z.1.unop
    let g' : K'.unop ⟶ R := b.unop ≫ g
    change (gridPoints r hR col a g' L.unop.len).reindex
          (fun i : Fin (j + 1 + 0) ↦ (g' i.castSucc).toOrderHom) =
        ((gridPoints r hR col a g L.unop.len).reindex
          (fun i : Fin (j + 1 + 0) ↦ (g i.castSucc).toOrderHom)).reindex
          (fun i : Fin (j + 1 + 0) ↦ (b.unop i.castSucc).toOrderHom)
    refine Eq.trans ?_ (LabelledSimplex.reindex_comp (fun i : Fin (j + 1 + 0) ↦
      (g i.castSucc).toOrderHom) _ _).symm
    have hkeep : ∀ e, InBox g' e → (GridKeep r g' e ↔ GridKeep r g e) := fun e he ↦
      ⟨fun h ↦ (z.2 e (he.of_comp b.unop)).resolve_right fun h' ↦ h' _ (h 0), fun h x ↦ h _⟩
    refine LabelledSimplex.ext_label (PBordSimplex.ext rfl (Set.ext fun x ↦ ?_))
      fun q hq hq' ↦ ?_
    · refine and_congr_left fun hbox ↦ ?_
      rw [mem_gridPoints_M, mem_gridPoints_M]
      exact exists_congr fun e ↦ and_congr_left fun hx ↦ hkeep e (inBox_of_mem hx hbox)
    · obtain ⟨e, he, hx⟩ := (mem_gridPoints_M r hR col a _ _).1 hq.1
      obtain ⟨e', he', hx'⟩ := (mem_gridPoints_M r hR col a _ _).1 hq'.1
      obtain rfl := gridCurve_injective (hx.symm.trans hx')
      exact (gridPoints_label r hR col a _ he ⟨q, hq.1⟩ hx).trans
        (gridPoints_label r hR col a _ he' ⟨q, hq'.1⟩ hx).symm

end TangleGeneral.DimensionOne
