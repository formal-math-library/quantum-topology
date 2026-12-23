import Canon.TangleGeneral.DimensionOne.Proofs.Halves.CutGrid
import Canon.TangleGeneral.DimensionOne.Proofs.Halves.CutRowValues
import Canon.TangleGeneral.DimensionOne.Proofs.Halves.FaceEnds
import Canon.TangleGeneral.DimensionOne.Proofs.Halves.GridOuter

/-!
# The static rows of the grid are the ends of the moving rows

A row of the grid at an aligned turn with a sign has one strand and one extremum, whose two ends
are the other two ends of the grid: the outer one in the colour of the sign, the middle one in the
other colour.  So where no end changes within its box, the grid of a row is what the moving row at
the end of the edge leaves in two colours.  The rows are the lower one, for `b = true`, and the
upper one, of either chirality `r`; the extremum is then on the side `r == b` of the cut.

## Main definitions

* `TangleGeneral.DimensionOne.RowSelection r b v`: a map selects a row of the grid.

## Main results

* `TangleGeneral.DimensionOne.gridMember_eq_faceEnds`: the value at one simplex.
* `TangleGeneral.DimensionOne.comp_gridMember_eq_faceEnds`: the same for diagrams.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherBord HigherTangle
open TangleGeneral.DimensionZero
open TangleGeneral.Generation (edgeTime edgeTime_const IsAligned axisStart forgetSign)
open TangleGeneral.Labels (LabelledSimplex points)
open TangleGeneral.Local (Diagram insertAt)
open HigherCat (representable)
open Canon (mapSpace)

noncomputable section

namespace TangleGeneral.DimensionOne

variable {j : ℕ} {R : Fin (j + 1 + (0 + 1)) → SimplexCategory}

/-- A map of the cell of a row selects the row `b` of the grid of chirality `r`: the cuts on
either side of the gap of its extremum, its two times and all of the other directions. -/
structure RowSelection (r b : Bool) (v : cutCell j ⟶ R) : Prop where
  /-- The cuts of the axis. -/
  axis : ∀ x, ((v (cutAxis j).castSucc).toOrderHom x : ℕ) =
    (if r == b then ![0, 1, 3] else ![0, 2, 3] : Fin 3 → ℕ) (clampThree x)
  /-- The other directions of the space. -/
  space : ∀ i, i ≠ cutAxis j → ∀ x, ((v i.castSucc).toOrderHom x : ℕ) = x
  /-- The times. -/
  time : ∀ x, ((v (Fin.last (j + 1))).toOrderHom x : ℕ) = x + if b then 0 else 1

/-- The end of the grid which the side `c` of a point of a row leaves. -/
def rowEnd (r b sgn e c : Bool) : Fin 3 :=
  if e then if c == (b == sgn) then if r == b then 2 else 0 else 1 else if r == b then 0 else 2

/-- Its colour among those of the grid. -/
theorem rowEnd_colour (r b sgn e c : Bool) :
    endColours sgn (rowEnd r b sgn e c) =
      endsColour (if e then .inr b else .inl sgn) c := by
  cases r <;> cases b <;> cases sgn <;> cases e <;> cases c <;> rfl

/-- The times of an end of an extremum are those on its side, and a strand is always present. -/
theorem gridSide_rowEnd (r b sgn e c : Bool) (x : ℕ) (hx : x ≤ 1) :
    gridSide r (rowEnd r b sgn e c) (x + if b then 0 else 1) ↔
      (e = false ∨ x = if b then 1 else 0) := by
  interval_cases x <;> cases r <;> cases b <;> cases sgn <;> cases e <;> cases c <;>
    simp [gridSide, rowEnd]

/-- The place of an end. -/
theorem rowEnd_place (r b sgn e c : Bool) :
    gridPlace (rowEnd r b sgn e c) = cutPlace (r == b) 1 e +
      endFactor (if e then .inr b else .inl sgn) c * cutRadius 1 e *
        (signOf r * signOf sgn) := by
  cases r <;> cases b <;> cases sgn <;> cases e <;> cases c <;>
    norm_num [gridPlace, rowEnd, cutPlace, cutRadius, endFactor, signOf]

/-- No cut of a row separates an end from its point. -/
theorem cuts_rowEnd (r b sgn e c : Bool) (x : Fin 3) :
    (cutLeft (r == b) 1 x < gridPlace (rowEnd r b sgn e c) →
        cutLeft (r == b) 1 x < cutPlace (r == b) 1 e) ∧
      (gridPlace (rowEnd r b sgn e c) < cutRight (r == b) 1 x →
        cutPlace (r == b) 1 e < cutRight (r == b) 1 x) := by
  fin_cases x <;> cases r <;> cases b <;> cases sgn <;> cases e <;> cases c <;>
    norm_num [gridPlace, rowEnd, cutPlace, cutLeft, cutRight, signOf]

/-- Every end of the grid is that of a side of a point, the present one for a strand. -/
theorem exists_rowEnd (r b sgn : Bool) (n : Fin 3) :
    ∃ e c, rowEnd r b sgn e c = n ∧ (e = false → c = true) := by
  revert r b sgn n
  decide

/-- The end of the edge, at a simplex. -/
abbrev endOfEdge (L : SimplexCategory) : L ⟶ ⦋1⦌ :=
  SimplexCategory.const L ⦋1⦌ 1

section Value

variable {K : Fin (j + 1 + 1) → SimplexCategory} {L : SimplexCategory} {r b : Bool}
  {v : cutCell j ⟶ R} (hv : RowSelection r b v) (g : K ⟶ cutCell j)

/-- The time along the edge at its end. -/
theorem edgeTime_end (s : ExtSimplex L.len) : edgeTime L (endOfEdge L) s.1 = 1 := by
  simp [edgeTime_const]

include hv in
/-- The intervals of a row of the grid are those of the moving row at its end. -/
theorem gridBox_rowSelection (i : Fin (j + 1 + 0)) :
    (gridBox R L.len i).reindex ((g ≫ v) i.castSucc).toOrderHom =
      (cutBox (r == b) (endOfEdge L) i).reindex (g i.castSucc).toOrderHom := by
  have e : ∀ x, (((g ≫ v) i.castSucc).toOrderHom x : ℕ) =
      ((v i.castSucc).toOrderHom ((g i.castSucc).toOrderHom x) : ℕ) := fun _ ↦ rfl
  by_cases h : i = cutAxis j
  · subst h
    have hcl : ∀ y : Fin (((cutShape j) (cutAxis j)).len + 1),
        clampFour ((v (cutAxis j).castSucc).toOrderHom y) =
          (if r == b then ![0, 1, 3] else ![0, 2, 3] : Fin 3 → Fin 4) (clampThree y) := by
      intro y
      refine Fin.ext ?_
      simp only [clampFour, hv.axis y]
      generalize clampThree y = z
      cases r <;> cases b <;> fin_cases z <;> rfl
    refine IntSimplex.ext (funext fun x ↦ funext fun s ↦ ?_) (funext fun x ↦ funext fun s ↦ ?_) <;>
    · simp only [IntSimplex.reindex, gridBox, cutBox, if_true, gridIntervals, cutIntervals,
        edgeTime_end]
      refine (congrArg _ (hcl ((g (cutAxis j).castSucc).toOrderHom x))).trans ?_
      generalize clampThree ((g (cutAxis j).castSucc).toOrderHom x) = z
      cases r <;> cases b <;> fin_cases z <;>
        norm_num [gridLeft, gridRight, cutLeft, cutRight] <;> rfl
  · simp only [gridBox, cutBox, if_neg h]
    refine IntSimplex.ext (funext fun x ↦ funext fun s ↦ ?_) (funext fun x ↦ funext fun s ↦ ?_)
    · exact congrArg (fun n : ℕ ↦ 4 * (n : ℝ) - 3) ((e x).trans (hv.space i h _))
    · exact congrArg (fun n : ℕ ↦ 4 * (n : ℝ) - 1) ((e x).trans (hv.space i h _))

variable {sgn : Bool} (hR : IsGridIndex R)
  (hm : HasMargins (K := fun i ↦ K i.castSucc) (cutSelected (r == b) (endOfEdge L) b sgn g).I
    (toColouredSpread (cutSelected (r == b) (endOfEdge L) b sgn g)))
  (u : Directions (j + 1) L.len) (hu : ∀ s, ∑ i, u.curve.toFun s i ^ 2 = 1)
  (hdir : ∀ s i, u.curve.toFun s i = if i = cutAxis j then signOf r * signOf sgn else 0)

/-- A point of a selected row is one of the two moving points, with its colour and radius. -/
theorem exists_cutCurve (p : HalfPoint (cutSelected (r == b) (endOfEdge L) b sgn g))
    (s : ExtSimplex L.len) :
    ∃ e, p.1.toFun s = (cutCurve (r == b) (endOfEdge L) e).toFun s ∧
      pointColour p = (if e then .inr b else .inl sgn) ∧
      pointRadius hm p s.1 = cutRadius 1 e := by
  obtain ⟨⟨e, he⟩, -⟩ :=
    (mem_cutSelected_M (r == b) b sgn (endOfEdge L) g _).1 (mem_sections.1 p.2 s)
  have hl := cutSelected_label (r == b) b sgn (endOfEdge L) g
    ⟨curvePoint p.1 s, mem_sections.1 p.2 s⟩ (e := e) he
  refine ⟨e, he, ?_, ?_⟩
  · rw [← fst_sectionColour p s]
    exact congrArg Prod.fst hl
  · rw [pointRadius_apply]
    exact (congrArg Prod.snd hl).trans (congrArg (fun τ ↦ cutRadius τ e) (edgeTime_end s))

include hdir in
/-- The ends of a point of a row are ends of the grid. -/
theorem endPoint_eq_gridCurve {p : HalfPoint (cutSelected (r == b) (endOfEdge L) b sgn g)}
    {e : Bool}
    {s : ExtSimplex L.len} (he : p.1.toFun s = (cutCurve (r == b) (endOfEdge L) e).toFun s)
    (hc : pointColour p = (if e then .inr b else .inl sgn))
    (hr : pointRadius hm p s.1 = cutRadius 1 e) (c : Bool) :
    (endPoint hm u (p, c)).toFun s = (gridCurve L.len (rowEnd r b sgn e c)).toFun s := by
  funext i
  change p.1.toFun s i + endFactor (pointColour p) c * pointRadius hm p s.1 * u.curve.toFun s i =
    if i = cutAxis j then gridPlace (rowEnd r b sgn e c) else 0
  rw [he, hc, hr, hdir]
  simp only [cutCurve, edgeTime_end]
  by_cases h : i = cutAxis j
  · simp only [if_pos h]
    exact (rowEnd_place r b sgn e c).symm
  · simp [if_neg h]

include hv in
/-- An end in the box is present exactly when it is kept. -/
theorem endKeep_iff_gridKeep
    (hg : ∀ n, InBox (g ≫ v) n → GridKeep r (g ≫ v) n ∨
      ∀ x, ¬ gridSide r n (((g ≫ v) (Fin.last (j + 1))).toOrderHom x))
    {e c : Bool} (hin : InBox (g ≫ v) (rowEnd r b sgn e c)) (hec : e = false → c = true) :
    EndKeep (cutTime g) (if e then .inr b else .inl sgn) c ↔
      GridKeep r (g ≫ v) (rowEnd r b sgn e c) := by
  have hside : ∀ x, gridSide r (rowEnd r b sgn e c)
      (((g ≫ v) (Fin.last (j + 1))).toOrderHom x) ↔
      (e = false ∨ ((cutTime g).toOrderHom x : ℕ) = if b then 1 else 0) := fun x ↦ by
    have hle : ((g (Fin.last (j + 1))).toOrderHom x : ℕ) ≤ 1 :=
      Nat.lt_succ_iff.1 (((cutTime g).toOrderHom x).isLt)
    refine Iff.trans (Iff.of_eq (congrArg (gridSide r _) (hv.time _))) ?_
    exact gridSide_rowEnd r b sgn e c _ hle
  cases e with
  | false =>
    exact iff_of_true (hec rfl) fun x ↦ (hside x).2 (Or.inl rfl)
  | true =>
    have hend : EndKeep (cutTime g) (.inr b) c ↔
        gridSide r (rowEnd r b sgn true c) (((g ≫ v) (Fin.last (j + 1))).toOrderHom
          (bif b then Fin.last _ else 0)) := by
      rw [hside]
      cases b <;>
        simp only [EndKeep, Sum.elim_inr, cond_false, cond_true, reduceCtorEq, false_or] <;>
        exact Fin.ext_iff
    refine hend.trans ⟨fun h ↦ ((hg _ hin).resolve_right fun h' ↦ h' _ h), fun h ↦ h _⟩

include hv hdir in
/-- **The grid of a row is what the moving row leaves.** -/
theorem gridPoints_eq_endsConfiguration
    (hg : ∀ n, InBox (g ≫ v) n → GridKeep r (g ≫ v) n ∨
      ∀ x, ¬ gridSide r n (((g ≫ v) (Fin.last (j + 1))).toOrderHom x)) :
    ((gridPoints r hR (endColours sgn) (basePlanes (j + 1) Bool) (g ≫ v) L.len).reindex
        fun i : Fin (j + 1 + 0) ↦ ((g ≫ v) i.castSucc).toOrderHom) =
      endsConfiguration hm u hu (cutTime g) := by
  have hI : ((gridPoints r hR (endColours sgn) (basePlanes (j + 1) Bool) (g ≫ v) L.len).reindex
      fun i : Fin (j + 1 + 0) ↦ ((g ≫ v) i.castSucc).toOrderHom).I =
      (endsConfiguration hm u hu (cutTime g)).I :=
    funext fun i ↦ gridBox_rowSelection hv g i
  have hbox : ∀ (n : Fin 3) (x : Total 0 (j + 1 + 0) L.len),
      x.2.1 = (gridCurve L.len n).toFun x.2.2 →
      x.2 ∈ boxFamily (fun i : Fin (j + 1 + 0) ↦
        (cutBox (r == b) (endOfEdge L) i).reindex (g i.castSucc).toOrderHom) → InBox (g ≫ v) n :=
    fun n x hx hb ↦ inBox_of_mem hx (by
      rw [funext (gridBox_rowSelection hv g)]
      exact hb)
  have hkeep : ∀ (p : HalfPoint (cutSelected (r == b) (endOfEdge L) b sgn g)) (c : Bool)
      (x : Total 0 (j + 1 + 0) L.len), EndKeep (cutTime g) (pointColour p) c →
      x.2.1 = (endPoint hm u (p, c)).toFun x.2.2 →
      x ∈ (endsConfiguration hm u hu (cutTime g)).M ∧ ∃ e,
        pointColour p = (if e then .inr b else .inl sgn) ∧
        GridKeep r (g ≫ v) (rowEnd r b sgn e c) ∧
        x.2.1 = (gridCurve L.len (rowEnd r b sgn e c)).toFun x.2.2 := by
    intro p c x hk hx
    have hM := (mem_endsConfiguration_M hm u hu (cutTime g) x).2 ⟨(p, c), hk, hx⟩
    obtain ⟨e, he, hc, hr⟩ := exists_cutCurve g hm p x.2.2
    have hx' := hx.trans (endPoint_eq_gridCurve g hm u hdir he hc hr c)
    rw [hc] at hk
    refine ⟨hM, e, hc, (endKeep_iff_gridKeep hv g hg (hbox _ x hx'
      ((endsConfiguration hm u hu (cutTime g)).subset_box x hM)) fun he' ↦ ?_).1 hk, hx'⟩
    subst he'
    exact hk
  refine LabelledSimplex.ext_label (PBordSimplex.ext hI (Set.ext fun x ↦ ?_)) fun q hq hq' ↦ ?_
  · constructor
    · rintro ⟨hx, hb⟩
      obtain ⟨n, hn, hx⟩ := (mem_gridPoints_M r hR _ _ _ x).1 hx
      obtain ⟨e, c, rfl, hec⟩ := exists_rowEnd r b sgn n
      replace hb : x.2 ∈ boxFamily fun i : Fin (j + 1 + 0) ↦
          (cutBox (r == b) (endOfEdge L) i).reindex (g i.castSucc).toOrderHom := by
        rw [← funext (gridBox_rowSelection hv g)]
        exact hb
      have hp : ∀ s : ExtSimplex L.len,
          ((fun i ↦ x.1 i), (cutCurve (r == b) (endOfEdge L) e).toFun s, s) ∈
          (cutSelected (r == b) (endOfEdge L) b sgn g).M := fun s ↦ by
        refine (mem_cutSelected_M _ b sgn _ g _).2 ⟨⟨e, rfl⟩, fun i ↦ ?_⟩
        obtain ⟨h₁, h₂⟩ := hb i
        rw [hx] at h₁ h₂
        by_cases h : i = cutAxis j
        · subst h
          simp only [IntSimplex.reindex, cutBox, if_true, cutIntervals, edgeTime_end, gridCurve,
            cutCurve] at h₁ h₂ ⊢
          exact ⟨(cuts_rowEnd r b sgn e c _).1 h₁, (cuts_rowEnd r b sgn e c _).2 h₂⟩
        · simp only [IntSimplex.reindex, cutBox, if_neg h, gridCurve, cutCurve,
            standardIntervals] at h₁ h₂ ⊢
          exact ⟨h₁, h₂⟩
      let p : HalfPoint (cutSelected (r == b) (endOfEdge L) b sgn g) :=
        ⟨cutCurve (r == b) (endOfEdge L) e, mem_sections.2 fun s ↦ by
          have h := hp s
          rwa [show (fun i ↦ x.1 i) = 0 from Subsingleton.elim _ _] at h⟩
      obtain ⟨e', he', hc, hr⟩ := exists_cutCurve g hm p x.2.2
      obtain rfl := cutCurve_injective (r == b) (endOfEdge L) he'
      refine (mem_endsConfiguration_M hm u hu (cutTime g) x).2 ⟨(p, c), ?_,
        hx.trans (endPoint_eq_gridCurve g hm u hdir he' hc hr c).symm⟩
      change EndKeep (cutTime g) (pointColour p) c
      rw [hc]
      exact (endKeep_iff_gridKeep hv g hg (hbox _ x hx hb) hec).2 hn
    · intro hx
      obtain ⟨⟨p, c⟩, hk, e⟩ := (mem_endsConfiguration_M hm u hu (cutTime g) x).1 hx
      obtain ⟨hM, e', -, hn, hx'⟩ := hkeep p c x hk e
      refine ⟨(mem_gridPoints_M r hR _ _ _ x).2 ⟨_, hn, hx'⟩, ?_⟩
      exact (Iff.of_eq (congrArg (fun I ↦ x.2 ∈ boxFamily I) hI)).2
        ((endsConfiguration hm u hu (cutTime g)).subset_box x hM)
  · obtain ⟨⟨p, c⟩, hk, e⟩ := (mem_endsConfiguration_M hm u hu (cutTime g) _).1 hq'
    obtain ⟨-, e', hc, hn, hx⟩ := hkeep p c _ hk e
    refine (gridPoints_label r hR _ _ _ hn ⟨q, hq.1⟩ hx).trans ?_
    refine Eq.trans ?_ (endsConfiguration_label hm u hu (cutTime g) hk ⟨q, hq'⟩ e).symm
    rw [hc]
    exact rowEnd_colour r b sgn e' c

/-- The selected times of a row, moved by its shift, are those of the grid. -/
theorem standardIntervals_rowSelection (hv : RowSelection r b v) :
    (standardIntervals (R (Fin.last (j + 1))).len L.len).reindex
        ((g ≫ v) (Fin.last (j + 1))).toOrderHom =
      shiftedInterval (cutTime g) (SimplexCategory.const L ⦋1⦌ (if b then 0 else 1)) := by
  have key : ∀ (c : ℝ) (x) (s : ExtSimplex L.len),
      4 * ((((g ≫ v) (Fin.last (j + 1))).toOrderHom x : ℕ) : ℝ) - c =
        4 * ((((cutTime g).toOrderHom x : Fin 2) : ℕ) : ℝ) - c +
          4 * edgeTime L (SimplexCategory.const L ⦋1⦌ (if b then 0 else 1)) s.1 := fun c x s ↦ by
    rw [show (((g ≫ v) (Fin.last (j + 1))).toOrderHom x : ℕ) =
      ((cutTime g).toOrderHom x : ℕ) + if b then 0 else 1 from hv.time _, edgeTime_const]
    cases b
    · simp
      ring
    · simp
  exact IntSimplex.ext (funext fun x ↦ funext fun s ↦ key 3 x s)
    (funext fun x ↦ funext fun s ↦ key 1 x s)

end Value

variable {K : (Fin (j + 1 + (0 + 1)) → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ} {r b : Bool}
  (hR : IsGridIndex R) {sgn : Bool}

/-- **A static row of the grid is the faces of the moving row in two colours** at an aligned turn
with the sign. -/
theorem gridMember_eq_faceEnds {v : cutCell j ⟶ R} (hv : RowSelection r b v)
    (a : (signedTurns (j + 1)) _⦋0⦌)
    (ha : IsAligned (Generation.signedTurnsVal a (ExtSimplex.vertex 0)).1)
    (hr : signOf sgn * axisStart (Generation.signedTurnsVal a (ExtSimplex.vertex 0)).1 = signOf r)
    (g : ((representable.{0} (cutCell j)).obj K).obj L)
    (z : ((gridPart (j := j) R r).toDiagram.obj K).obj L)
    (hz : z.1.unop = g.down ≫ v)
    (w : (((halfFaces (j + 1)).toDiagram ⋙ tensorRight (Δ[1] : SSet.{0})).obj K).obj L)
    (hw : (w.1.1, w.2) = ((insertAt _ (SSet.stdSimplex.obj₀Equiv.symm 1) ≫
      cutMotion j (r == b) b sgn).app K).app L g) :
    ((gridMember (R := R) r hR (endColours sgn) (basePlanes (j + 1) Bool)).app K).app L z =
      ((faceEnds (j + 1)).app K).app L
        (w, (signedTurns (j + 1)).map (SimplexCategory.const L.unop ⦋0⦌ 0).op a) := by
  obtain ⟨f, hfmem⟩ := z
  obtain rfl : f = Quiver.Hom.op (g.down ≫ v) := Quiver.Hom.unop_inj hz
  obtain ⟨⟨⟨⟨σ, hm⟩, ψ⟩, hwmem⟩, s⟩ := w
  obtain ⟨hw₁, hs⟩ := Prod.ext_iff.1 hw
  obtain ⟨hσ, hψ⟩ := Prod.ext_iff.1 hw₁
  replace hσ : σ = cutSelected (r == b) (SimplexCategory.const L.unop ⦋1⦌ 1) b sgn g.down :=
    (congrArg Subtype.val hσ).trans (insertAt_cutMotion_app (r == b) b sgn 1 g)
  subst hσ
  obtain rfl : ψ = ULift.up (cutTime g.down) := hψ
  have hφ : SSet.stdSimplex.objEquiv s =
      SimplexCategory.const L.unop ⦋1⦌ (if b then 0 else 1) := by
    refine (congrArg SSet.stdSimplex.objEquiv hs).trans ?_
    cases b
    · exact objEquiv_const L 1
    · exact objEquiv_const L 0
  refine Prod.ext ?_ ?_
  · change (gridPoints r hR _ _ (g.down ≫ v) _).reindex _ = endsConfiguration _ _ _ (cutTime g.down)
    refine gridPoints_eq_endsConfiguration hv g.down hR hm _ _ (fun t i ↦ ?_) ?_
    · have ht : ∀ t, (Generation.signedTurnsVal ((signedTurns (j + 1)).map
          (SimplexCategory.const L.unop ⦋0⦌ 0).op a) t) =
          Generation.signedTurnsVal a (ExtSimplex.vertex 0) := fun t ↦
        congrArg (Generation.signedTurnsVal a) (Subsingleton.elim _ _)
      change Generation.startVector (Generation.signedTurnsVal ((signedTurns (j + 1)).map
        (SimplexCategory.const L.unop ⦋0⦌ 0).op a) t).1 (Sum.inr i.castSucc) = _
      rw [ht]
      split_ifs with h
      · subst h
        change axisStart _ = _
        rw [← hr, mul_comm (signOf sgn), mul_assoc, signOf_mul_self, mul_one]
      · exact ha.2 i h
    · exact fun n hn ↦ hfmem n hn
  · change (standardIntervals _ _).reindex ((g.down ≫ v) (Fin.last (j + 1))).toOrderHom =
      shiftedInterval (cutTime g.down) (SSet.stdSimplex.objEquiv s)
    rw [hφ]
    exact standardIntervals_rowSelection g.down hv

/-- **The same for a diagram in the row**, at the end of the edge. -/
theorem comp_gridMember_eq_faceEnds {v : cutCell j ⟶ R} (hv : RowSelection r b v)
    (a : (signedTurns (j + 1)) _⦋0⦌)
    (ha : IsAligned (Generation.signedTurnsVal a (ExtSimplex.vertex 0)).1)
    (hr : signOf sgn * axisStart (Generation.signedTurnsVal a (ExtSimplex.vertex 0)).1 = signOf r)
    {F : Diagram (j + 1 + (0 + 1))} (f : F ⟶ representable.{0} (cutCell j))
    (p : F ⟶ (gridPart (j := j) R r).toDiagram)
    (hp : ∀ {K : (Fin (j + 1 + (0 + 1)) → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ}
      (x : (F.obj K).obj L), ((p.app K).app L x).1.unop = ((f.app K).app L x).down ≫ v)
    (q : F ⟶ (halfFaces (j + 1)).toDiagram ⋙ tensorRight (Δ[1] : SSet.{0}))
    (hq : q ≫ Functor.whiskerRight (halfFaces (j + 1)).ι (tensorRight (Δ[1] : SSet.{0})) =
      f ≫ insertAt _ (SSet.stdSimplex.obj₀Equiv.symm 1) ≫ cutMotion j (r == b) b sgn) :
    p ≫ gridMember (R := R) r hR (endColours sgn) (basePlanes (j + 1) Bool) =
      q ≫ insertAt _ a ≫ faceEnds (j + 1) := by
  refine diagram_hom_ext fun K L x ↦ ?_
  exact gridMember_eq_faceEnds hR hv a ha hr ((f.app K).app L x) _ (hp x) _
    (ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app hq K) L) x)

end TangleGeneral.DimensionOne
