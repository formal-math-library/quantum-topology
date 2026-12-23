import Canon.TangleGeneral.DimensionOne.Proofs.BaseValues.AlignedOld
import Canon.TangleGeneral.DimensionOne.Proofs.BaseValues.AlignedSquare
import Canon.TangleGeneral.DimensionOne.Proofs.BaseValues.CornerSlide
import Canon.TangleGeneral.DimensionOne.Proofs.Halves.LowerRowEnds

/-!
# The sliding row against the moving extremum and against the grid

On the boundary of the box of the extremum the sliding row is what the moving extremum leaves, and
at the end of the edge it is the grid on the faces of the corner, in the old data for `r = true`
and in the mirrored ones for `r = false`, when the sign of the strand is `r == s`.

## Main results

* `TangleGeneral.DimensionOne.faceEnds_eq_cornerSlide`: **the moving extremum.**
* `TangleGeneral.DimensionOne.gridMember_eq_cornerSlide`: **the grid at the end.**
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherBord HigherTangle
open TangleGeneral.DimensionZero
open CobordismLow (Local.pairIndex)
open CobordismGeneral.Generation (cubePairIndex)
open TangleGeneral.Generation (edgeTime edgeTime_const IsAligned axisStart)
open TangleGeneral.Labels (LabelledSimplex points)
open TangleGeneral.Local (insertAt)
open TangleGeneral.Values (planeIndex)
open HigherCat (representable)
open Canon (mapSpace)

noncomputable section

namespace TangleGeneral.DimensionOne

variable {j : ℕ} {R : Fin (j + 1 + (0 + 1)) → SimplexCategory}
  {K : (Fin (j + 1 + (0 + 1)) → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ}

section Switch

variable (r : Bool) (hR : IsGridIndex R) (s : Bool)
  (f : (((switchPart (k := j + 1) R).toDiagram ⋙ tensorRight Δ[1]).obj K).obj L)
  (σ : ((timedLabelled (basePlanes (j + 1) Bool)).obj K).obj L)

/-- The sliding row on a face. -/
theorem onFamily_cornerSlide :
    ((onFamily (cornerSlide r hR s)).app K).app L f =
      ((cornerPoints r (SSet.stdSimplex.objEquiv f.2) hR s).reindex
          (fun i : Fin (j + 1 + 0) ↦ (f.1.1.unop i.castSucc).toOrderHom),
        (standardIntervals (R (Fin.last (j + 1))).len L.unop.len).reindex
          (f.1.1.unop (Fin.last (j + 1))).toOrderHom) := by
  rw [onFamily_apply, map_cornerSlide]
  rfl

/-- A configuration with the intervals of the switched sliding row is that row, if it has its
points where it is on and none elsewhere. -/
theorem eq_switchFamilyAt_cornerSlide
    (hI : ∀ i, σ.1.I i = (cornerBox r (SSet.stdSimplex.objEquiv f.2) R i).reindex
      (f.1.1.unop i.castSucc).toOrderHom)
    (hT : σ.2 = (standardIntervals (R (Fin.last (j + 1))).len L.unop.len).reindex
      (f.1.1.unop (Fin.last (j + 1))).toOrderHom)
    (hon : IsOn f.1.1 → σ.1 = (cornerPoints r (SSet.stdSimplex.objEquiv f.2) hR s).reindex
      (fun i : Fin (j + 1 + 0) ↦ (f.1.1.unop i.castSucc).toOrderHom))
    (hoff : IsOff f.1.1 ∨ IsSpaceConstant f.1.1 → σ.1.M = ∅) :
    σ = switchFamilyAt (cornerSlide r hR s) f := by
  rcases f.1.2 with h | h
  · rw [switchFamilyAt_of_isOn _ f h, onFamily_cornerSlide]
    exact Prod.ext (hon h) hT
  · rw [switchFamilyAt_of_empty _ f h]
    refine (timedEmpty_timedIntervals σ (hoff h)).symm.trans
      (congrArg (((timedEmpty _).app K).app L) ?_)
    change timedFamily σ.1.I σ.2 =
      (timedIntervals.app K).app L (((onFamily (cornerSlide r hR s)).app K).app L f)
    rw [onFamily_cornerSlide, hT, funext hI]
    rfl

end Switch

/-! ### The moving extremum -/

/-- On the box the strand is outside. -/
theorem halfPoint_cutBox_eq_true {K : Fin (j + 1 + 1) → SimplexCategory} {L : SimplexCategory}
    (d sgn : Bool) (φ : L ⟶ ⦋1⦌) (g : K ⟶ HigherCat.cellIndex (j + 1 + 1) (j + 1 + 1))
    {e : Bool} {x : Total 0 (j + 1 + 0) L.len} (he : x.2.1 = (cutCurve d φ e).toFun x.2.2)
    (h : x ∈ (cutSelected d φ true sgn (g ≫ cutBoxSelection j d)).M) : e = true := by
  obtain ⟨-, hb⟩ := (mem_cutSelected_M d true sgn φ _ x).1 h
  obtain ⟨h₁, h₂⟩ := hb (cutAxis j)
  rw [he] at h₁ h₂
  obtain ⟨τ₀, τ₁⟩ := edgeTime_mem φ x.2.2.1
  have hv : ∀ y, (((g ≫ cutBoxSelection j d) (cutAxis j).castSucc).toOrderHom y : ℕ) =
      ((g (cutAxis j).castSucc).toOrderHom y : ℕ) + if d = true then 1 else 0 := fun y ↦ by
    change _ + (if (cutAxis j).castSucc = (cutAxis j).castSucc ∧ d = true then 1 else 0) = _
    simp only [true_and]
  have hc : ∀ y, ((g (cutAxis j).castSucc).toOrderHom y : ℕ) ≤ 1 := fun y ↦
    Nat.lt_succ_iff.1 (((g (cutAxis j).castSucc).toOrderHom y).isLt.trans_le
      (by simp [HigherCat.cellIndex]))
  simp only [IntSimplex.reindex, cutBox, if_true, cutIntervals, clampThree, hv, cutCurve] at h₁ h₂
  cases e
  · exfalso
    cases d
    · rcases Nat.le_one_iff_eq_zero_or_eq_one.1 (hc (Fin.last _)) with h | h <;>
        simp [h, cutRight, cutPlace, signOf] at h₂ <;> linarith
    · rcases Nat.le_one_iff_eq_zero_or_eq_one.1 (hc 0) with h | h <;>
        simp [h, cutLeft, cutPlace, signOf] at h₁ <;> linarith
  · rfl

/-- The place of an end of the extremum is that of a sliding end. -/
theorem place_cornerSlide (r s : Bool) (τ : ℝ) (c : Bool) :
    cutPlace r τ true + signOf c * cutRadius τ true * signOf s = cornerPlace r τ (c == s) := by
  cases r <;> cases s <;> cases c <;>
    simp [cutPlace, cutRadius, cornerPlace, signOf] <;> ring

/-- **The moving extremum leaves the sliding row** on the faces of its box. -/
theorem faceEnds_eq_cornerSlide (r s : Bool) (a : (signedTurns (j + 1)) _⦋0⦌)
    (ha : IsAligned (Generation.signedTurnsVal a (ExtSimplex.vertex 0)).1)
    (hs : axisStart (Generation.signedTurnsVal a (ExtSimplex.vertex 0)).1 = signOf s)
    (g : ((representable.{0} (HigherCat.cellIndex (j + 1 + 1) (j + 1 + 1))).obj K).obj L)
    (f : (((switchPart (k := j + 1) ((planeIndex j).obj Local.pairIndex)).toDiagram ⋙
      tensorRight Δ[1]).obj K).obj L)
    (hf : f.1.1 = squarePair j g.down)
    (w : (((halfFaces (j + 1)).toDiagram ⋙ tensorRight (Δ[1] : SSet.{0})).obj K).obj L)
    (hw : (w.1.1, w.2) = ((cutMotion j r true (r == s)).app K).app L
      (ULift.up (g.down ≫ cutBoxSelection j r), f.2)) :
    ((faceEnds (j + 1)).app K).app L
        (w, (signedTurns (j + 1)).map (SimplexCategory.const L.unop ⦋0⦌ 0).op a) =
      switchFamilyAt (cornerSlide r isGridIndex_planeIndex s) f := by
  set θ : L.unop ⟶ ⦋1⦌ := SSet.stdSimplex.objEquiv f.2 with hθ
  obtain ⟨⟨⟨⟨σ, hm⟩, ψ⟩, hwmem⟩, t⟩ := w
  obtain ⟨hw₁, ht⟩ := Prod.ext_iff.1 hw
  obtain ⟨hσ, hψ⟩ := Prod.ext_iff.1 hw₁
  replace hσ : σ = cutSelected r θ true (r == s) (g.down ≫ cutBoxSelection j r) :=
    congrArg Subtype.val hσ
  subst hσ
  obtain rfl : ψ = ULift.up (cutTime (g.down ≫ cutBoxSelection j r)) := hψ
  have hval : ∀ (i : Fin (j + 1 + (0 + 1))) q,
      (((g.down ≫ cutBoxSelection j r) i).toOrderHom q : ℕ) =
      (select g.down i q : ℕ) + if i = (cutAxis j).castSucc ∧ r = true then 1 else 0 :=
    fun i q ↦ rfl
  have hfv : ∀ (i : Fin (j + 1 + (0 + 1))) q, ((f.1.1.unop i).toOrderHom q : ℕ) =
      if (i : ℕ) = j then 2 * (select g.down i q : ℕ) + 1 else select g.down i q := fun i q ↦ by
    rw [hf]
    exact val_squarePair j g.down i q
  have hle : ∀ (i : Fin (j + 1 + (0 + 1))) q, (select g.down i q : ℕ) ≤ 1 := fun i q ↦
    Nat.lt_succ_iff.1 ((select g.down i q).isLt.trans_le (by simp))
  have htime : ∀ q, ((cutTime (g.down ≫ cutBoxSelection j r)).toOrderHom q : ℕ) =
      ((f.1.1.unop (Fin.last (j + 1))).toOrderHom q : ℕ) := fun q ↦ by
    rw [hfv, if_neg (by rw [Fin.val_last]; omega)]
    refine (hval _ q).trans ?_
    rw [if_neg fun h ↦ (Fin.castSucc_lt_last _).ne' h.1, add_zero]
  have hI : ∀ i : Fin (j + 1 + 0),
      (cutBox r θ i).reindex ((g.down ≫ cutBoxSelection j r) i.castSucc).toOrderHom =
        (cornerBox r θ ((planeIndex j).obj Local.pairIndex) i).reindex
          (f.1.1.unop i.castSucc).toOrderHom := fun i ↦ by
    refine IntSimplex.ext (funext fun x ↦ funext fun p ↦ ?_) (funext fun x ↦ funext fun p ↦ ?_)
    all_goals
      have h₁ := hle i.castSucc x
      by_cases h : i = cutAxis j
      · subst h
        simp only [IntSimplex.reindex, cutBox, cornerBox, if_true, cutIntervals, cornerIntervals,
          clampThree, cornerCut, hval, hfv, Fin.val_castSucc, Fin.val_last, true_and]
        rcases Nat.le_one_iff_eq_zero_or_eq_one.1 h₁ with h | h <;> cases r <;>
          simp [h, cutLeft, cutRight, cornerLeft, cornerRight]
      · have hne : (i : ℕ) ≠ j := fun e ↦ h (Fin.ext e)
        simp only [IntSimplex.reindex, cutBox, cornerBox, standardIntervals, hval, hfv,
          Fin.val_castSucc, if_neg hne, Fin.castSucc_inj, h, false_and, if_false, add_zero]
  let b := (signedTurns (j + 1)).map (SimplexCategory.const L.unop ⦋0⦌ 0).op a
  have hu : ∀ p i, Generation.startVector (Generation.signedTurnsVal b p).1 (Sum.inr i.castSucc) =
      if i = cutAxis j then signOf s else 0 := fun p i ↦ by
    have hb : Generation.signedTurnsVal b p =
        Generation.signedTurnsVal a (ExtSimplex.vertex 0) :=
      congrArg (Generation.signedTurnsVal a) (Subsingleton.elim _ _)
    rw [hb]
    split_ifs with h
    · subst h
      exact hs
    · exact ha.2 i h
  have hcol : ∀ (p : HalfPoint (cutSelected r θ true (r == s) (g.down ≫ cutBoxSelection j r)))
      (q : ExtSimplex L.unop.len), p.1.toFun q = (cutCurve r θ true).toFun q ∧
        pointColour p = .inr true ∧ pointRadius hm p q.1 = cutRadius (edgeTime L.unop θ q.1) true :=
    fun p q ↦ by
      have hM := mem_sections.1 p.2 q
      obtain ⟨⟨e, he⟩, -⟩ := (mem_cutSelected_M r true (r == s) θ _ _).1 hM
      obtain rfl := halfPoint_cutBox_eq_true r (r == s) θ g.down he hM
      have hl := cutSelected_label r true (r == s) θ (g.down ≫ cutBoxSelection j r)
        ⟨curvePoint p.1 q, hM⟩ (e := true) he
      refine ⟨he, ?_, ?_⟩
      · rw [← fst_sectionColour p q]
        exact congrArg Prod.fst hl
      · exact (pointRadius_apply hm p q).trans (congrArg Prod.snd hl)
  refine eq_switchFamilyAt_cornerSlide r isGridIndex_planeIndex s f _ hI ?_ ?_ ?_
  · change shiftedInterval (cutTime (g.down ≫ cutBoxSelection j r)) (SSet.stdSimplex.objEquiv t) =
      _
    have ht' : SSet.stdSimplex.objEquiv t = SimplexCategory.const L.unop ⦋1⦌ 0 :=
      (congrArg SSet.stdSimplex.objEquiv ht).trans (objEquiv_const L 0)
    rw [ht']
    refine IntSimplex.ext (funext fun x ↦ funext fun p ↦ ?_) (funext fun x ↦ funext fun p ↦ ?_)
    · change 4 * ((((cutTime (g.down ≫ cutBoxSelection j r)).toOrderHom x : Fin 2) : ℕ) : ℝ) - 3 +
          4 * edgeTime L.unop (SimplexCategory.const L.unop ⦋1⦌ 0) p.1 =
        4 * (((f.1.1.unop (Fin.last (j + 1))).toOrderHom x : ℕ) : ℝ) - 3
      rw [edgeTime_const, htime]
      simp
    · change 4 * ((((cutTime (g.down ≫ cutBoxSelection j r)).toOrderHom x : Fin 2) : ℕ) : ℝ) - 1 +
          4 * edgeTime L.unop (SimplexCategory.const L.unop ⦋1⦌ 0) p.1 =
        4 * (((f.1.1.unop (Fin.last (j + 1))).toOrderHom x : ℕ) : ℝ) - 1
      rw [edgeTime_const, htime]
      simp
  · intro hon
    have hkeep : ∀ c, EndKeep (cutTime (g.down ≫ cutBoxSelection j r)) (.inr true) c := fun c ↦
      Fin.ext ((htime _).trans (hon _))
    refine LabelledSimplex.ext_label (PBordSimplex.ext (funext hI) (Set.ext fun x ↦ ?_))
      fun q hq hq' ↦ ?_
    · constructor
      · intro hx
        obtain ⟨⟨p, c⟩, -, hx'⟩ := (mem_endsConfiguration_M hm _ _ _ x).1 hx
        refine ⟨(mem_cornerPoints_M r θ isGridIndex_planeIndex s x).2 ⟨c == s, ?_⟩,
          (Iff.of_eq (congrArg (fun I ↦ x.2 ∈ boxFamily I) (funext hI))).1
            ((endsConfiguration hm _ _ _).subset_box x hx)⟩
        obtain ⟨hp, hc, hr⟩ := hcol p x.2.2
        refine hx'.trans (funext fun i ↦ ?_)
        change p.1.toFun x.2.2 i + endFactor (pointColour p) c * pointRadius hm p x.2.2.1 *
          Generation.startVector (Generation.signedTurnsVal b x.2.2).1 (Sum.inr i.castSucc) = _
        rw [hp, hc, hr, hu]
        by_cases h : i = cutAxis j
        · simp only [cutCurve, cornerCurve, endFactor, Sum.elim_inr, if_pos h]
          exact place_cornerSlide r s _ c
        · simp [cutCurve, cornerCurve, if_neg h]
      · rintro ⟨hx, hb⟩
        obtain ⟨e, he⟩ := (mem_cornerPoints_M r θ isGridIndex_planeIndex s x).1 hx
        by_cases hsc : IsSpaceConstant f.1.1
        · obtain ⟨i, hi⟩ := hsc
          exact absurd (show x ∈ ((cornerPoints r θ isGridIndex_planeIndex s).reindex
              fun i : Fin (j + 1 + 0) ↦ (f.1.1.unop i.castSucc).toOrderHom).M from ⟨hx, hb⟩)
            ((reindex_M_eq_empty (cornerPoints r θ isGridIndex_planeIndex s)
              (fun i : Fin (j + 1 + 0) ↦ (f.1.1.unop i.castSucc).toOrderHom) i hi).symm ▸
                Set.notMem_empty x)
        have hspan : ∀ (i : Fin (j + 1 + 0)),
            (select g.down i.castSucc 0 : ℕ) = 0 ∧
              (select g.down i.castSucc (Fin.last _) : ℕ) = 1 := fun i ↦ by
          have h₀ := hle i.castSucc 0
          have h₁ := hle i.castSucc (Fin.last _)
          by_contra hn
          refine hsc ⟨i, fun y z ↦ Fin.ext ?_⟩
          rw [hfv, hfv]
          have hy₀ := Fin.le_def.1 ((select g.down i.castSucc).monotone (Fin.zero_le y))
          have hy₁ := Fin.le_def.1 ((select g.down i.castSucc).monotone (Fin.le_last y))
          have hz₀ := Fin.le_def.1 ((select g.down i.castSucc).monotone (Fin.zero_le z))
          have hz₁ := Fin.le_def.1 ((select g.down i.castSucc).monotone (Fin.le_last z))
          split_ifs <;> omega
        have hp : ∀ q : ExtSimplex L.unop.len, ((fun i ↦ x.1 i), (cutCurve r θ true).toFun q, q) ∈
            (cutSelected r θ true (r == s) (g.down ≫ cutBoxSelection j r)).M := fun q ↦ by
          refine (mem_cutSelected_M r true (r == s) θ _ _).2 ⟨⟨true, rfl⟩, fun i ↦ ?_⟩
          obtain ⟨e₀, e₁⟩ := hspan i
          obtain ⟨τ₀, τ₁⟩ := edgeTime_mem θ q.1
          by_cases h : i = cutAxis j
          · subst h
            simp only [IntSimplex.reindex, cutBox, if_true, cutIntervals, clampThree, hval, e₀, e₁,
              cutCurve, true_and]
            cases r <;> simp [cutLeft, cutRight, cutPlace, signOf] <;> constructor <;> linarith
          · simp only [IntSimplex.reindex, cutBox, standardIntervals, cutCurve, hval, e₀,
              e₁, Fin.castSucc_inj, h, false_and, if_false]
            norm_num
        let p : HalfPoint (cutSelected r θ true (r == s) (g.down ≫ cutBoxSelection j r)) :=
          ⟨cutCurve r θ true, mem_sections.2 fun q ↦ by
            have h := hp q
            rwa [show (fun i ↦ x.1 i) = 0 from Subsingleton.elim _ _] at h⟩
        obtain ⟨hp', hc, hr⟩ := hcol p x.2.2
        refine (mem_endsConfiguration_M hm _ _ _ x).2 ⟨(p, e == s), ?_,
          he.trans (funext fun i ↦ ?_)⟩
        · change EndKeep _ (pointColour p) _
          rw [hc]
          exact hkeep _
        · change _ = p.1.toFun x.2.2 i + endFactor (pointColour p) (e == s) *
            pointRadius hm p x.2.2.1 *
              Generation.startVector (Generation.signedTurnsVal b x.2.2).1 (Sum.inr i.castSucc)
          rw [hp', hc, hr, hu]
          by_cases h : i = cutAxis j
          · simp only [cutCurve, cornerCurve, endFactor, Sum.elim_inr, if_pos h]
            rw [place_cornerSlide]
            cases e <;> cases s <;> rfl
          · simp [cutCurve, cornerCurve, if_neg h]
    · obtain ⟨⟨p, c⟩, hk, hx⟩ := (mem_endsConfiguration_M hm _ _ _ _).1 hq
      obtain ⟨hp, hc, hr⟩ := hcol p q.2
      refine (endsConfiguration_label hm _ _ _ hk ⟨q, hq⟩ hx).trans ?_
      refine Eq.trans ?_ (cornerPoints_label r θ isGridIndex_planeIndex s ⟨q, hq'.1⟩ (e := c == s)
        (hx.trans (funext fun i ↦ ?_))).symm
      · rw [hc]
        cases c <;> cases s <;> rfl
      · change p.1.toFun q.2 i + endFactor (pointColour p) c * pointRadius hm p q.2.1 *
          Generation.startVector (Generation.signedTurnsVal b q.2).1 (Sum.inr i.castSucc) = _
        rw [hp, hc, hr, hu]
        by_cases h : i = cutAxis j
        · simp only [cutCurve, cornerCurve, endFactor, Sum.elim_inr, if_pos h]
          exact place_cornerSlide r s _ c
        · simp [cutCurve, cornerCurve, if_neg h]
  · intro hoff
    refine Set.eq_empty_iff_forall_notMem.2 fun x hx ↦ ?_
    obtain ⟨⟨p, c⟩, hk, -⟩ := (mem_endsConfiguration_M hm _ _ _ x).1 hx
    obtain ⟨hp, hc, -⟩ := hcol p x.2.2
    rcases hoff with hoff | ⟨i, hi⟩
    · change EndKeep _ (pointColour p) c at hk
      rw [hc] at hk
      exact hoff (Fin.last _) ((htime _).symm.trans (congrArg Fin.val hk))
    · have h := mem_sections.1 p.2 x.2.2
      have e := reindex_M_eq_empty (cutPair (j := j) r θ true (r == s))
        (fun i ↦ ((g.down ≫ cutBoxSelection j r) i.castSucc).toOrderHom) i fun y z ↦ Fin.ext ?_
      · exact (Set.ext_iff.1 e _).1 h
      · have hy := congrArg Fin.val (hi y z)
        rw [hfv, hfv] at hy
        rw [hval, hval]
        split_ifs at hy ⊢ <;> omega

/-! ### The grid at the end -/

/-- The end of the grid at an end of the slide. -/
def cornerEnd (r e : Bool) : Fin 3 :=
  if e then if r then 2 else 1 else if r then 1 else 0

/-- **The grid at the end of the edge is the sliding row**, on selections which keep away from the
cut on the other side and from the last time. -/
theorem gridMember_eq_cornerSlide (r s : Bool)
    (z : ((gridPart (j := j) (cubePairIndex j) r).toDiagram.obj K).obj L)
    (f : (((switchPart (k := j + 1) ((planeIndex j).obj Local.pairIndex)).toDiagram ⋙
      tensorRight Δ[1]).obj K).obj L)
    (hθ : SSet.stdSimplex.objEquiv f.2 = SimplexCategory.const L.unop ⦋1⦌ 1)
    (hother : ∀ i : Fin (j + 1 + (0 + 1)), (i : ℕ) ≠ j → ∀ x,
      ((z.1.unop i).toOrderHom x : ℕ) = (f.1.1.unop i).toOrderHom x)
    (haxis : ∀ x, ((z.1.unop (cutAxis j).castSucc).toOrderHom x : ℕ) + (if r then 0 else 1) =
      (f.1.1.unop (cutAxis j).castSucc).toOrderHom x)
    (hpos : ∀ x, 1 ≤ ((f.1.1.unop (cutAxis j).castSucc).toOrderHom x : ℕ))
    (htime : ∀ x, ((f.1.1.unop (Fin.last (j + 1))).toOrderHom x : ℕ) ≤ 1) :
    ((gridMember (R := cubePairIndex j) r (isGridIndex_cubePairIndex j) (endColours (r == s))
        (basePlanes (j + 1) Bool)).app K).app L z =
      switchFamilyAt (cornerSlide r isGridIndex_planeIndex s) f := by
  have hle : ∀ x, ((z.1.unop (cutAxis j).castSucc).toOrderHom x : ℕ) ≤ 3 := fun x ↦ by
    have h := isGridIndex_cubePairIndex j (cutAxis j).castSucc
    simp only [Fin.val_castSucc, Fin.val_last, lt_self_iff_false, if_false, if_true] at h
    have hx : ((z.1.unop (cutAxis j).castSucc).toOrderHom x : ℕ) <
        (cubePairIndex j (cutAxis j).castSucc).len + 1 :=
      ((z.1.unop (cutAxis j).castSucc).toOrderHom x).isLt
    omega
  have hI : ∀ i : Fin (j + 1 + 0),
      (gridBox (cubePairIndex j) L.unop.len i).reindex (z.1.unop i.castSucc).toOrderHom =
        (cornerBox r (SSet.stdSimplex.objEquiv f.2) ((planeIndex j).obj Local.pairIndex) i).reindex
          (f.1.1.unop i.castSucc).toOrderHom := fun i ↦ by
    refine IntSimplex.ext (funext fun x ↦ funext fun p ↦ ?_) (funext fun x ↦ funext fun p ↦ ?_)
    all_goals
      by_cases h : i = cutAxis j
      · subst h
        have h₁ := hle x
        have h₂ := haxis x
        have h₃ := hpos x
        have h₄ : ((f.1.1.unop (cutAxis j).castSucc).toOrderHom x : ℕ) <
            ((planeIndex j).obj Local.pairIndex (cutAxis j).castSucc).len + 1 :=
          ((f.1.1.unop (cutAxis j).castSucc).toOrderHom x).isLt
        have h₅ := isGridIndex_planeIndex (j := j) (cutAxis j).castSucc
        simp only [Fin.val_castSucc, Fin.val_last, lt_self_iff_false, if_false, if_true] at h₅
        simp only [IntSimplex.reindex, gridBox, cornerBox, if_true, gridIntervals,
          cornerIntervals, clampFour, cornerCut, hθ, edgeTime_const, ← h₂]
        rcases (show ((z.1.unop (cutAxis j).castSucc).toOrderHom x : ℕ) = 0 ∨
          ((z.1.unop (cutAxis j).castSucc).toOrderHom x : ℕ) = 1 ∨
          ((z.1.unop (cutAxis j).castSucc).toOrderHom x : ℕ) = 2 ∨
          ((z.1.unop (cutAxis j).castSucc).toOrderHom x : ℕ) = 3 by omega) with e | e | e | e <;>
          cases r <;>
          simp [e, gridLeft, gridRight, cornerLeft, cornerRight] at h₂ h₃ ⊢ <;>
          first | (exfalso; omega) | norm_num
      · have hne : (i.castSucc : ℕ) ≠ j := fun e ↦ h (Fin.ext e)
        simp only [IntSimplex.reindex, gridBox, cornerBox, if_neg h, standardIntervals,
          hother i.castSucc hne x]
  have hT : ∀ x, ((z.1.unop (Fin.last (j + 1))).toOrderHom x : ℕ) =
      (f.1.1.unop (Fin.last (j + 1))).toOrderHom x :=
    hother _ (by rw [Fin.val_last]; omega)
  have hin : ∀ n, InBox z.1.unop n → ∃ e, cornerEnd r e = n := fun n hn ↦ by
    obtain ⟨h₁, h₂⟩ := hn (cutAxis j)
    have a₀ := haxis 0
    have a₁ := haxis (Fin.last _)
    have p₀ := hpos 0
    have l₁ := hle (Fin.last _)
    have f₁ : ((f.1.1.unop (cutAxis j).castSucc).toOrderHom (Fin.last _) : ℕ) <
        ((planeIndex j).obj Local.pairIndex (cutAxis j).castSucc).len + 1 :=
      ((f.1.1.unop (cutAxis j).castSucc).toOrderHom (Fin.last _)).isLt
    have h₅ := isGridIndex_planeIndex (j := j) (cutAxis j).castSucc
    simp only [Fin.val_castSucc, Fin.val_last, lt_self_iff_false, if_false, if_true] at h₅
    simp only [IntSimplex.reindex, gridBox, if_true, gridIntervals, clampFour, gridCurve] at h₁ h₂
    cases r
    · fin_cases n
      · exact ⟨false, rfl⟩
      · exact ⟨true, rfl⟩
      · exfalso
        rcases (show ((z.1.unop (cutAxis j).castSucc).toOrderHom (Fin.last _) : ℕ) = 0 ∨
          ((z.1.unop (cutAxis j).castSucc).toOrderHom (Fin.last _) : ℕ) = 1 ∨
          ((z.1.unop (cutAxis j).castSucc).toOrderHom (Fin.last _) : ℕ) = 2 by
            simp at a₁; omega) with e | e | e <;>
          simp [e, gridRight, gridPlace] at h₂ <;> linarith
    · fin_cases n
      · exfalso
        rcases (show ((z.1.unop (cutAxis j).castSucc).toOrderHom 0 : ℕ) = 1 ∨
          ((z.1.unop (cutAxis j).castSucc).toOrderHom 0 : ℕ) = 2 ∨
          ((z.1.unop (cutAxis j).castSucc).toOrderHom 0 : ℕ) = 3 by
            have := hle 0; simp at a₀; omega) with e | e | e <;>
          simp [e, gridLeft, gridPlace] at h₁ <;> linarith
      · exact ⟨false, rfl⟩
      · exact ⟨true, rfl⟩
  have hcurve : ∀ (e : Bool) (p : ExtSimplex L.unop.len),
      (gridCurve (j := j) L.unop.len (cornerEnd r e)).toFun p =
        (cornerCurve r (SSet.stdSimplex.objEquiv f.2) e).toFun p := fun e p ↦ funext fun i ↦ by
    simp only [gridCurve, cornerCurve, hθ, edgeTime_const]
    split_ifs <;> cases r <;> cases e <;> simp [cornerEnd, gridPlace, cornerPlace, signOf] <;>
      norm_num
  have hcolour : ∀ e, endColours (r == s) (cornerEnd r e) = (e == s) := fun e ↦ by
    cases r <;> cases s <;> cases e <;> rfl
  refine eq_switchFamilyAt_cornerSlide r isGridIndex_planeIndex s f _ hI ?_ ?_ ?_
  · refine IntSimplex.ext (funext fun x ↦ funext fun p ↦ ?_) (funext fun x ↦ funext fun p ↦ ?_)
    · exact congrArg (fun n : ℕ ↦ 4 * (n : ℝ) - 3) (hT x)
    · exact congrArg (fun n : ℕ ↦ 4 * (n : ℝ) - 1) (hT x)
  · intro hon
    have hkeep : ∀ n, GridKeep r z.1.unop n := fun n x ↦ by
      rw [show ((z.1.unop (Fin.last (j + 1))).toOrderHom x : ℕ) = 1 from (hT x).trans (hon x)]
      fin_cases n <;> cases r <;> simp [gridSide]
    refine LabelledSimplex.ext_label (PBordSimplex.ext (funext hI) (Set.ext fun x ↦ ?_))
      fun q hq hq' ↦ ?_
    · constructor
      · rintro ⟨hx, hb⟩
        obtain ⟨n, -, hn⟩ := (mem_gridPoints_M r _ _ _ z.1.unop x).1 hx
        obtain ⟨e, rfl⟩ := hin n (inBox_of_mem hn hb)
        exact ⟨(mem_cornerPoints_M r _ _ s x).2 ⟨e, hn.trans (hcurve e _)⟩,
          (Iff.of_eq (congrArg (fun I ↦ x.2 ∈ boxFamily I) (funext hI))).1 hb⟩
      · rintro ⟨hx, hb⟩
        obtain ⟨e, he⟩ := (mem_cornerPoints_M r _ _ s x).1 hx
        exact ⟨(mem_gridPoints_M r _ _ _ z.1.unop x).2 ⟨_, hkeep _, he.trans (hcurve e _).symm⟩,
          (Iff.of_eq (congrArg (fun I ↦ x.2 ∈ boxFamily I) (funext hI))).2 hb⟩
    · obtain ⟨n, hn, hx⟩ := (mem_gridPoints_M r _ _ _ z.1.unop _).1 hq.1
      obtain ⟨e, rfl⟩ := hin n (inBox_of_mem hx hq.2)
      exact ((gridPoints_label r _ _ _ _ hn ⟨q, hq.1⟩ hx).trans (hcolour e)).trans
        (cornerPoints_label r _ _ s ⟨q, hq'.1⟩ (hx.trans (hcurve e _))).symm
  · intro hoff
    rcases hoff with hoff | ⟨i, hi⟩
    · have hoff' : ((f.1.1.unop (Fin.last (j + 1))).toOrderHom 0 : ℕ) ≠ 1 := hoff 0
      refine Set.eq_empty_iff_forall_notMem.2 fun x hx ↦ ?_
      obtain ⟨n, hn, hx'⟩ := (mem_gridPoints_M r _ _ _ z.1.unop x).1 hx.1
      obtain ⟨e, rfl⟩ := hin n (inBox_of_mem hx' hx.2)
      have h0 : ((z.1.unop (Fin.last (j + 1))).toOrderHom 0 : ℕ) = 0 := by
        have := hT 0
        have := htime 0
        omega
      have hn0 := hn 0
      rw [h0] at hn0
      cases r <;> cases e <;> simp [cornerEnd, gridSide] at hn0
    · refine reindex_M_eq_empty _ _ i fun y w ↦ Fin.ext ?_
      have hv := congrArg Fin.val (hi y w)
      by_cases h : i = cutAxis j
      · subst h
        have := haxis y
        have := haxis w
        omega
      · have hne : (i.castSucc : ℕ) ≠ j := fun e ↦ h (Fin.ext e)
        exact (hother i.castSucc hne y).trans (hv.trans (hother i.castSucc hne w).symm)

end TangleGeneral.DimensionOne
