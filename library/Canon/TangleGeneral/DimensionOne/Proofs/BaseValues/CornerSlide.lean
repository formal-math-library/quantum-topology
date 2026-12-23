import Canon.TangleGeneral.DimensionOne.Proofs.BaseValues.AlignedBoundary
import Canon.TangleGeneral.DimensionOne.Proofs.Halves.CutGrid

/-!
# The two ends at the corner sliding from the aligned row to the grid

At the corner of old data the aligned row has its middle cut at the origin and its ends on either
side.  Along an edge the end on the side of the extremum stays and the other one slides to the
origin, as the two ends of the moving extremum do, while the cuts move to those of the grid.  So
the switched row moves in configurations on the faces of the corner, from the aligned row.

## Main definitions

* `TangleGeneral.DimensionOne.switchFamily z`: a switched simplex of configurations.
* `TangleGeneral.DimensionOne.cornerSlide r s`: the sliding row, for the chirality `r`.

## Main results

* `TangleGeneral.DimensionOne.insertAt_switchFamily`: its members.
* `TangleGeneral.DimensionOne.cornerSlide_zero`: **the slide starts at the aligned row.**
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherBord HigherTangle
open InfinityCat TangleGeneral.DimensionZero
open CobordismLow (Local.pairIndex)
open TangleGeneral.Generation (edgeTime edgeTime_comp edgeTime_const contDiff_edgeTime)
open TangleGeneral.Labels (LabelledSimplex)
open TangleGeneral.Values (planeIndex)
open Canon (mapSpace)

attribute [local instance] RealGrassmannian.topology

noncomputable section

namespace TangleGeneral.DimensionOne

/-! ### Switched families -/

section Family

variable {k : ℕ} {P : Type} [TopologicalSpace P]
  {a : C(P, RealGrassmannian (0 + k) (EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + 0))))}
  {R : Fin (k + (0 + 1)) → SimplexCategory} {J J' : (Fin (k + (0 + 1)) → SimplexCategory)ᵒᵖ}
  {l : ℕ} (z : ((timedLabelled a).obj (op R)) _⦋l⦌)

/-- The simplex on the switched faces. -/
def onFamily : (switchPart R).toDiagram ⋙ tensorRight Δ[l] ⟶ timedLabelled a :=
  Functor.whiskerRight (switchPart R).ι (tensorRight Δ[l]) ≫ elementMap z

/-- Its value is the selection of the face of the simplex. -/
theorem onFamily_apply {M : SimplexCategoryᵒᵖ}
    (f : (((switchPart R).toDiagram ⋙ tensorRight Δ[l]).obj J).obj M) :
    ((onFamily z).app J).app M f = ((timedLabelled a).map f.1.1).app M
      (((timedLabelled a).obj (op R)).map (SSet.stdSimplex.objEquiv f.2).op z) :=
  rfl

/-- The empty simplex with its intervals on the switched faces. -/
def offFamily : (switchPart R).toDiagram ⋙ tensorRight Δ[l] ⟶ timedLabelled a :=
  (onFamily z ≫ timedIntervals) ≫ timedEmpty a

open scoped Classical in
/-- The value of the switched simplex. -/
def switchFamilyAt {M : SimplexCategoryᵒᵖ}
    (f : (((switchPart R).toDiagram ⋙ tensorRight Δ[l]).obj J).obj M) :
    ((timedLabelled a).obj J).obj M :=
  if IsOn f.1.1 then ((onFamily z).app J).app M f else ((offFamily z).app J).app M f

/-- At the second index of time it is the simplex. -/
theorem switchFamilyAt_of_isOn {M : SimplexCategoryᵒᵖ}
    (f : (((switchPart R).toDiagram ⋙ tensorRight Δ[l]).obj J).obj M) (h : IsOn f.1.1) :
    switchFamilyAt z f = ((onFamily z).app J).app M f :=
  if_pos h

/-- Elsewhere it is empty. -/
theorem switchFamilyAt_of_empty {M : SimplexCategoryᵒᵖ}
    (f : (((switchPart R).toDiagram ⋙ tensorRight Δ[l]).obj J).obj M)
    (h : IsOff f.1.1 ∨ IsSpaceConstant f.1.1) :
    switchFamilyAt z f = ((offFamily z).app J).app M f := by
  by_cases hf : IsOn f.1.1
  · rcases h with h | ⟨i, hi⟩
    · exact absurd (hf 0) (h 0)
    · rw [switchFamilyAt_of_isOn z f hf]
      exact (timedEmpty_timedIntervals _ (reindex_M_eq_empty _ _ i hi)).symm
  · exact if_neg hf

/-- The switched simplex is natural in the simplices. -/
theorem switchFamilyAt_map {M M' : SimplexCategoryᵒᵖ} (g : M ⟶ M')
    (f : (((switchPart R).toDiagram ⋙ tensorRight Δ[l]).obj J).obj M) :
    switchFamilyAt z ((((switchPart R).toDiagram ⋙ tensorRight Δ[l]).obj J).map g f) =
      ((timedLabelled a).obj J).map g (switchFamilyAt z f) := by
  have key : ∀ m : (switchPart R).toDiagram ⋙ tensorRight Δ[l] ⟶ timedLabelled a,
      (m.app J).app M' ((((switchPart R).toDiagram ⋙ tensorRight Δ[l]).obj J).map g f) =
        ((timedLabelled a).obj J).map g ((m.app J).app M f) := fun m ↦
    NatTrans.naturality_apply (m.app J) g f
  rcases f.1.2 with h | h
  · rw [switchFamilyAt_of_isOn z f h]
    exact (switchFamilyAt_of_isOn z
      ((((switchPart R).toDiagram ⋙ tensorRight Δ[l]).obj J).map g f) h).trans
      (key (onFamily z))
  · rw [switchFamilyAt_of_empty z f h]
    exact (switchFamilyAt_of_empty z
      ((((switchPart R).toDiagram ⋙ tensorRight Δ[l]).obj J).map g f) h).trans
      (key (offFamily z))

/-- The switched simplex is natural in the faces. -/
theorem switchFamilyAt_face {M : SimplexCategoryᵒᵖ} (g : J ⟶ J')
    (f : (((switchPart R).toDiagram ⋙ tensorRight Δ[l]).obj J).obj M) :
    switchFamilyAt z ((((switchPart R).toDiagram ⋙ tensorRight Δ[l]).map g).app M f) =
      ((timedLabelled a).map g).app M (switchFamilyAt z f) := by
  have key : ∀ m : (switchPart R).toDiagram ⋙ tensorRight Δ[l] ⟶ timedLabelled a,
      (m.app J').app M ((((switchPart R).toDiagram ⋙ tensorRight Δ[l]).map g).app M f) =
        ((timedLabelled a).map g).app M ((m.app J).app M f) := fun m ↦ by
    rw [← NatTrans.comp_app_apply, m.naturality g, NatTrans.comp_app_apply]
  rcases f.1.2 with h | h
  · rw [switchFamilyAt_of_isOn z f h]
    exact (switchFamilyAt_of_isOn z _ (h.comp g)).trans (key (onFamily z))
  · rw [switchFamilyAt_of_empty z f h]
    exact (switchFamilyAt_of_empty z _ (h.imp (·.comp g) (·.comp g))).trans (key (offFamily z))

/-- **The switched simplex, as a family.** -/
def switchFamily : (switchPart R).toDiagram ⋙ tensorRight Δ[l] ⟶ timedLabelled a where
  app _ :=
    { app := fun _ ↦ TypeCat.ofHom fun f ↦ switchFamilyAt z f
      naturality := fun _ _ g ↦ ConcreteCategory.hom_ext _ _ fun f ↦ switchFamilyAt_map z g f }
  naturality _ _ g := SSet.hom_ext fun _ ↦ ConcreteCategory.hom_ext _ _ fun f ↦
    switchFamilyAt_face z g f

/-- **Its members are the switched members of the simplex.** -/
theorem insertAt_switchFamily (v : Fin (l + 1)) :
    Local.insertAt _ (SSet.stdSimplex.obj₀Equiv.symm v) ≫ switchFamily z =
      switchMap (((timedLabelled a).obj (op R)).map
        (SimplexCategory.const ⦋0⦌ ⦋l⦌ v).op z) := by
  refine diagram_hom_ext fun J M f ↦ ?_
  have key : ((Local.insertAt _ (SSet.stdSimplex.obj₀Equiv.symm v) ≫ onFamily z).app J).app M f =
      ((onMap (((timedLabelled a).obj (op R)).map
        (SimplexCategory.const ⦋0⦌ ⦋l⦌ v).op z)).app J).app M f := by
    rw [onMap, onFamily, ← Category.assoc, Local.whiskerRight_insertAt, Category.assoc,
      insertAt_elementMap]
  change switchFamilyAt z _ = switchAt _ f
  rcases f.2 with h | h
  · rw [switchAt_of_isOn _ f h, switchFamilyAt_of_isOn z _ h]
    exact key
  · rw [switchAt_of_empty _ f h, switchFamilyAt_of_empty z _ h]
    exact congrArg (fun t ↦ ((timedEmpty a).app J).app M ((timedIntervals.app J).app M t)) key

end Family

/-! ### The sliding row -/

variable {j : ℕ}

/-- The index of one of the three cuts of the row on the pair index. -/
def cornerCut {n : ℕ} (x : Fin (n + 1)) : Fin 3 :=
  ⟨min ((x : ℕ) - 1) 2, by omega⟩

/-- The lower ends of the moving cuts. -/
def cornerLeft (r : Bool) (τ : ℝ) : Fin 3 → ℝ :=
  if r then ![-3 + 11 / 4 * τ, -1 / 4 + 3 / 8 * τ, 1] else ![-3, -1 / 4, 1 - 7 / 8 * τ]

/-- The upper ends. -/
def cornerRight (r : Bool) (τ : ℝ) : Fin 3 → ℝ :=
  if r then ![-1 + 7 / 8 * τ, 1 / 4, 3] else ![-1, 1 / 4 - 3 / 8 * τ, 3 - 11 / 4 * τ]

/-- The place of the upper end, for `e = true`, and of the lower one: the end on the side `r`
stays and the other one moves to the origin. -/
def cornerPlace (r : Bool) (τ : ℝ) (e : Bool) : ℝ :=
  signOf e * ((1 - if r == e then 0 else τ) / 2)

/-- The cuts are nonempty and in order. -/
theorem cornerCuts_spec (r : Bool) {τ : ℝ} (h₁ : τ ≤ 1) :
    (∀ x, cornerLeft r τ x < cornerRight r τ x) ∧ Monotone (cornerLeft r τ) ∧
      Monotone (cornerRight r τ) := by
  refine ⟨fun x ↦ ?_, Fin.monotone_iff_le_succ.2 fun x ↦ ?_,
    Fin.monotone_iff_le_succ.2 fun x ↦ ?_⟩ <;>
    fin_cases x <;> cases r <;> simp [cornerLeft, cornerRight] <;> linarith

variable (r : Bool) {L : SimplexCategory} (φ : L ⟶ ⦋1⦌)

/-- The moving intervals of the axis. -/
def cornerIntervals (n : ℕ) : IntSimplex n L.len where
  a x s := cornerLeft r (edgeTime L φ s.1) (cornerCut x)
  b x s := cornerRight r (edgeTime L φ s.1) (cornerCut x)
  smooth_a x := isSmooth_comp_edgeTime φ (f := fun τ ↦ cornerLeft r τ (cornerCut x)) (by
    generalize cornerCut x = y
    fin_cases y <;> cases r <;> simp [cornerLeft] <;> fun_prop)
  smooth_b x := isSmooth_comp_edgeTime φ (f := fun τ ↦ cornerRight r τ (cornerCut x)) (by
    generalize cornerCut x = y
    fin_cases y <;> cases r <;> simp [cornerRight] <;> fun_prop)
  lt _ s := (cornerCuts_spec r (edgeTime_mem φ s.1).2).1 _
  a_mono _ _ h s := (cornerCuts_spec r (edgeTime_mem φ s.1).2).2.1
    (min_le_min_right 2 (Nat.sub_le_sub_right (Fin.le_def.1 h) 1))
  b_mono _ _ h s := (cornerCuts_spec r (edgeTime_mem φ s.1).2).2.2
    (min_le_min_right 2 (Nat.sub_le_sub_right (Fin.le_def.1 h) 1))

/-- The intervals of the directions of the space. -/
def cornerBox (R : Fin (j + 1 + (0 + 1)) → SimplexCategory) (i : Fin (j + 1 + 0)) :
    IntSimplex (R i.castSucc).len L.len :=
  if i = cutAxis j then cornerIntervals r φ _ else standardIntervals _ _

/-- A sliding end. -/
def cornerCurve (e : Bool) : ExtCurve (j + 1 + 0) L.len where
  toFun s i := if i = cutAxis j then cornerPlace r (edgeTime L φ s.1) e else 0
  smooth := by
    refine ⟨fun σ i ↦ if i = cutAxis j then cornerPlace r (edgeTime L φ σ) e else 0,
      contDiff_pi.2 fun i ↦ ?_, fun _ ↦ rfl⟩
    have := contDiff_edgeTime L φ
    split_ifs
    · cases e <;> cases r <;> simp [cornerPlace] <;> fun_prop
    · exact contDiff_const

variable {R : Fin (j + 1 + (0 + 1)) → SimplexCategory} (hR : IsGridIndex R)

/-- The gap of an end. -/
def cornerGap (e : Bool) : DeltaN.Cell fun i : Fin (j + 1 + 0) ↦ R i.castSucc := fun i ↦
  ⟨if i = cutAxis j then if e then 2 else 1 else 0, by
    rw [hR]
    have hi : i = cutAxis j ↔ (i : ℕ) = j := Fin.ext_iff
    have := i.isLt
    simp only [Fin.val_castSucc, hi]
    cases e <;> simp only [Bool.false_eq_true, if_false, if_true] <;> split_ifs <;> omega⟩

/-- The two ends are never one. -/
theorem cornerCurve_injective {e e' : Bool} {s : ExtSimplex L.len}
    (h : (cornerCurve (j := j) r φ e).toFun s = (cornerCurve r φ e').toFun s) : e = e' := by
  have h' := congrFun h (cutAxis j)
  simp only [cornerCurve, if_true] at h'
  obtain ⟨h₀, h₁⟩ := edgeTime_mem φ s.1
  cases e <;> cases e' <;> first | rfl | (cases r <;> simp [cornerPlace, signOf] at h' <;> linarith)

variable (s : Bool)

open Classical in
/-- The sliding ends, the end on the side `s` in its colour. -/
def cornerColoured : ColouredSpread Bool (fun i : Fin (j + 1 + 0) ↦ R i.castSucc) L.len where
  points := Finset.univ.image fun e ↦
    (ContinuousMap.const _ (e == s), cornerCurve r φ e, cornerGap hR e)
  eq_of_toFun_eq x hx y hy t h := by
    obtain ⟨e, -, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨e', -, rfl⟩ := Finset.mem_image.1 hy
    rw [cornerCurve_injective r φ h]
  lt_of_cell_lt x hx y hy i h t := by
    obtain ⟨e, -, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨e', -, rfl⟩ := Finset.mem_image.1 hy
    simp only [cornerGap, Fin.lt_def] at h
    by_cases hi : i = cutAxis j
    · simp only [hi, if_true] at h
      obtain ⟨h₀, h₁⟩ := edgeTime_mem φ t.1
      simp only [cornerCurve, hi, if_true]
      cases e <;> cases e' <;> first | (simp at h; done) |
        (cases r <;> simp [cornerPlace, signOf] <;> linarith)
    · simp only [if_neg hi, lt_self_iff_false] at h

/-- The members of the configuration. -/
theorem mem_cornerColoured {x : C(ExtSimplex L.len, Bool) ×
      (ExtCurve (j + 1 + 0) L.len × DeltaN.Cell fun i : Fin (j + 1 + 0) ↦ R i.castSucc)} :
    x ∈ (cornerColoured r φ hR s).points ↔
      ∃ e, (ContinuousMap.const _ (e == s), cornerCurve r φ e, cornerGap hR e) = x := by
  classical
  simp only [cornerColoured, Finset.mem_image, Finset.mem_univ, true_and]

/-- The cuts fit the ends. -/
theorem fits_cornerColoured :
    (cornerColoured r φ hR s).uncolour.Fits (cornerBox r φ R) := by
  intro p hp i t
  obtain ⟨u, hu⟩ := ColouredSpread.mem_uncolour.1 hp
  obtain ⟨e, he⟩ := (mem_cornerColoured r φ hR s).1 hu
  obtain ⟨-, rfl⟩ := Prod.ext_iff.1 he
  obtain ⟨h₀, h₁⟩ := edgeTime_mem φ t.1
  by_cases h : i = cutAxis j
  · subst h
    simp only [cornerBox, cornerIntervals, cornerCurve, if_true, cornerCut, cornerGap,
      Fin.val_castSucc, Fin.val_succ]
    cases r <;> cases e <;>
      simp [cornerPlace, cornerLeft, cornerRight, signOf] <;> constructor <;> linarith
  · simp only [cornerBox, cornerCurve, standardIntervals, Fin.val_castSucc, Fin.val_succ,
      cornerGap, h, if_false]
    norm_num

/-- The sliding configuration. -/
def cornerPoints :
    LabelledSimplex (basePlanes (j + 1) Bool) (fun i : Fin (j + 1 + 0) ↦ (R i.castSucc).len)
      L.len :=
  ofColouredSpread _ (K := fun i : Fin (j + 1 + 0) ↦ R i.castSucc) (cornerBox r φ R)
    (cornerColoured r φ hR s) (fits_cornerColoured r φ hR s)

/-- Its points are the sliding ends. -/
theorem mem_cornerPoints_M (x : Total 0 (j + 1 + 0) L.len) :
    x ∈ (cornerPoints r φ hR s).M ↔ ∃ e, x.2.1 = (cornerCurve r φ e).toFun x.2.2 := by
  classical
  change (∃ q ∈ ((cornerColoured r φ hR s).uncolour.points.image Prod.fst),
    x.2.1 = q.toFun x.2.2) ↔ _
  simp only [Finset.mem_image, ColouredSpread.mem_uncolour, mem_cornerColoured]
  constructor
  · rintro ⟨_, ⟨p, ⟨u, e, he⟩, rfl⟩, hx⟩
    exact ⟨e, by rw [hx, ← congrArg (fun y ↦ y.2.1) he]⟩
  · rintro ⟨e, hx⟩
    exact ⟨_, ⟨_, ⟨_, e, rfl⟩, rfl⟩, hx⟩

/-- Their labels are the colours. -/
theorem cornerPoints_label {e : Bool}
    (q : Labels.points (cornerPoints r φ hR s).M)
    (hq : (fun i ↦ q.1.1 (Sum.inr i)) = (cornerCurve r φ e).toFun q.1.2) :
    (cornerPoints r φ hR s).label q = (e == s) :=
  curveColour_eq _ _ _ ((mem_cornerColoured r φ hR s).2 ⟨e, rfl⟩) q hq

variable {L' : SimplexCategory} (θ : L' ⟶ L)

/-- The slide commutes with maps of simplices. -/
theorem cornerPoints_spatial :
    (cornerPoints r φ hR s).spatial θ.toOrderHom = cornerPoints r (θ ≫ φ) hR s := by
  have hc : ∀ e t, (cornerCurve (j := j) r φ e).toFun (ExtSimplex.map θ.toOrderHom t) =
      (cornerCurve r (θ ≫ φ) e).toFun t := fun e t ↦ funext fun i ↦
    congrArg (fun τ ↦ if i = cutAxis j then cornerPlace r τ e else 0) (edgeTime_comp θ φ t).symm
  refine LabelledSimplex.ext_label (PBordSimplex.ext (funext fun i ↦ ?_)
    (Set.ext fun x ↦ ?_)) fun q hq hq' ↦ ?_
  · change (cornerBox r φ R i).spatial _ = cornerBox r (θ ≫ φ) R i
    by_cases h : i = cutAxis j
    · simp only [cornerBox, if_pos h]
      exact IntSimplex.ext
        (funext fun x ↦ funext fun t ↦
          congrArg (fun τ ↦ cornerLeft r τ (cornerCut x)) (edgeTime_comp θ φ t).symm)
        (funext fun x ↦ funext fun t ↦
          congrArg (fun τ ↦ cornerRight r τ (cornerCut x)) (edgeTime_comp θ φ t).symm)
    · simp only [cornerBox, if_neg h]
      rfl
  · refine (mem_cornerPoints_M r φ hR s (x.1, x.2.1, ExtSimplex.map _ x.2.2)).trans ?_
    rw [mem_cornerPoints_M]
    exact exists_congr fun e ↦ Iff.of_eq (congrArg (_ = ·) (hc e x.2.2))
  · obtain ⟨e, he⟩ := (mem_cornerPoints_M r (θ ≫ φ) hR s _).1 hq'
    exact (cornerPoints_label r φ hR s ⟨(q.1, ExtSimplex.map _ q.2), hq⟩
      (he.trans (hc e q.2).symm)).trans
      (cornerPoints_label r (θ ≫ φ) hR s ⟨q, hq'⟩ he).symm

/-- **The sliding row.** -/
def cornerSlide : ((timedLabelled (basePlanes (j + 1) Bool)).obj (op R)) _⦋1⦌ :=
  (cornerPoints r (𝟙 (⦋1⦌ : SimplexCategory)) hR s,
    standardIntervals (R (Fin.last (j + 1))).len 1)

/-- The value of the sliding row at a simplex of the edge. -/
theorem map_cornerSlide {M : SimplexCategoryᵒᵖ} (θ : M.unop ⟶ ⦋1⦌) :
    ((timedLabelled (basePlanes (j + 1) Bool)).obj (op R)).map θ.op (cornerSlide r hR s) =
      (cornerPoints r θ hR s, standardIntervals (R (Fin.last (j + 1))).len M.unop.len) :=
  Prod.ext ((cornerPoints_spatial r (𝟙 _) hR s θ).trans (by rw [Category.comp_id])) rfl

/-- The pair index over the cube has the lengths of the grid. -/
theorem isGridIndex_planeIndex :
    IsGridIndex (j := j) ((planeIndex j).obj Local.pairIndex) :=
  fun i ↦ Values.len_planeIndex j Local.pairIndex i

/-- **The slide starts at the aligned row.** -/
theorem cornerSlide_zero :
    (((timedLabelled (basePlanes (j + 1) Bool)).obj (op ((planeIndex j).obj Local.pairIndex))).map
        (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op (cornerSlide r isGridIndex_planeIndex s)).1 =
      (pairRow j s).1 := by
  rw [map_cornerSlide]
  have hdeg : ∀ (i : Fin (j + 1 + 0)) (x),
      ((rowDegen j i.castSucc).toOrderHom x : ℕ) =
        if (i : ℕ) = j then (x : ℕ) - 1 else if (i : ℕ) < j then (x : ℕ) else 0 := fun i x ↦ rfl
  have hI : ∀ i : Fin (j + 1 + 0),
      cornerBox r (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) ((planeIndex j).obj Local.pairIndex) i =
        (splitIntervals (alignedRowIndex j i.castSucc).len 0).reindex
          (rowDegen j i.castSucc).toOrderHom := fun i ↦ by
    have hi := i.isLt
    have hr := len_alignedRowIndex j i.castSucc
    rw [Fin.val_castSucc] at hr
    refine IntSimplex.ext (funext fun x ↦ funext fun t ↦ ?_) (funext fun x ↦ funext fun t ↦ ?_)
    all_goals
      have hx : (x : ℕ) ≤ if (i : ℕ) = j then 3 else 1 := by
        have h₁ := isGridIndex_planeIndex (j := j) i.castSucc
        rw [Fin.val_castSucc] at h₁
        have := x.isLt
        split_ifs at h₁ ⊢ <;> omega
      simp only [IntSimplex.reindex, splitIntervals, hdeg, hr]
      by_cases h : i = cutAxis j
      · subst h
        simp only [cornerBox, if_true, cornerIntervals, edgeTime_const, cornerLeft, cornerRight,
          cornerCut, cutAxis, Fin.val_last, lt_self_iff_false, if_false] at hx ⊢
        rcases (show (x : ℕ) = 0 ∨ (x : ℕ) = 1 ∨ (x : ℕ) = 2 ∨ (x : ℕ) = 3 by omega) with
          hn | hn | hn | hn <;> cases r <;> simp [hn]
      · have h' : (i : ℕ) ≠ j := fun e ↦ h (Fin.ext e)
        have h'' : (i : ℕ) < j := by omega
        simp only [cornerBox, if_neg h, if_neg h', if_pos h'', standardIntervals] at hx ⊢
        generalize (x : ℕ) = n at hx ⊢
        interval_cases n <;> norm_num
  have hend : ∀ b, ((alignedDirections j s : Directions (j + 1) 0).endCurve b).toFun =
      (cornerCurve (j := j) r (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) (b == s)).toFun := fun b ↦ by
    funext t i
    have h : i = cutAxis j ↔ (i : ℕ) = j := Fin.ext_iff
    simp only [Directions.endCurve, alignedDirections, cornerCurve, edgeTime_const, cornerPlace,
      Pi.smul_apply, smul_eq_mul, h]
    by_cases hij : (i : ℕ) = j <;> cases b <;> cases s <;> cases r <;>
      simp [hij, signOf]
  refine LabelledSimplex.ext_label (PBordSimplex.ext (funext hI) (Set.ext fun x ↦ ?_))
    fun q hq hq' ↦ ?_
  · refine (mem_cornerPoints_M r _ isGridIndex_planeIndex s x).trans ⟨fun ⟨e, he⟩ ↦ ?_, ?_⟩
    · have he' : x.2.1 = ((alignedDirections j s : Directions (j + 1) 0).endCurve
          (e == s)).toFun x.2.2 := by
        rw [hend]
        refine he.trans ?_
        cases e <;> cases s <;> rfl
      refine ⟨⟨_, Directions.mem_ends.2 ⟨_, rfl⟩, he'⟩, ?_⟩
      change x.2 ∈ boxFamily fun i : Fin (j + 1 + 0) ↦
        (splitIntervals (alignedRowIndex j i.castSucc).len 0).reindex
          (rowDegen j i.castSucc).toOrderHom
      rw [← funext hI]
      exact (cornerPoints r _ isGridIndex_planeIndex s).subset_box x
        ((mem_cornerPoints_M r _ isGridIndex_planeIndex s x).2 ⟨e, he⟩)
    · rintro ⟨⟨_, hp, hx⟩, -⟩
      obtain ⟨b, rfl⟩ := Directions.mem_ends.1 hp
      exact ⟨b == s, hx.trans (congrFun (hend b) _)⟩
  · obtain ⟨⟨_, hp, hx⟩, -⟩ := hq'
    obtain ⟨b, rfl⟩ := Directions.mem_ends.1 hp
    refine (cornerPoints_label r _ isGridIndex_planeIndex s ⟨q, hq⟩
      (hx.trans (congrFun (hend b) _))).trans ?_
    refine Eq.trans ?_ (endBool_eq (alignedDirections j s : Directions (j + 1) 0)
      ⟨q, ⟨_, Directions.mem_ends.2 ⟨b, rfl⟩, hx⟩⟩ hx).symm
    cases b <;> cases s <;> rfl

end TangleGeneral.DimensionOne
