import Canon.Other.Proofs.Lemmas.Skein.HeightExchange.VerticalPair
import Canon.Other.Proofs.Lemmas.Skein.MullerTrace.ShiftHomotopy

/-!
# The slid tangle at any heights of its ends

Reordering the heights of the ends at a marked point multiplies the class of the slid tangle in
the stated skein algebra by a power of `v²`: for each pair of ends out of positive order the
factor `v⁻²`.

## Main results

* `Canon.MarkedSurface.ShiftBoxes.mk_shiftTangle_eq_smul`
-/

noncomputable section

open Set
open scoped Manifold ContDiff

namespace Canon.MarkedSurface

open Skein Skein.Shift

variable {S : MarkedSurface}

namespace Link

open Classical in
/-- The pairs of ends at a common marked point, in positive order, the second of which is higher. -/
def inversions (L : Link S) (h : Fin L.numCurves → ℝ → ℝ) : Finset (L.ends × L.ends) :=
  Finset.univ.filter fun p => (L.endPoint p.1 = L.endPoint p.2 ∧
    IsPositiveFrame (L.endPoint p.1) (L.endVec p.1) (L.endVec p.2)) ∧
      h p.1.1.1 (endParam p.1.1.2) < h p.2.1.1 (endParam p.2.1.2)

lemma mem_inversions {L : Link S} {h : Fin L.numCurves → ℝ → ℝ} {a b : L.ends} :
    (a, b) ∈ L.inversions h ↔ (L.endPoint a = L.endPoint b ∧
      IsPositiveFrame (L.endPoint a) (L.endVec a) (L.endVec b)) ∧
        h a.1.1 (endParam a.1.2) < h b.1.1 (endParam b.1.2) := by
  classical
  simp [inversions]

end Link

namespace ShiftBoxes

variable (B : ShiftBoxes S) {L : Link S}

/-- The place of an end on the line of the edge. -/
def endAt (L : Link S) (a : L.ends) : ℝ :=
  B.endCoord ⟨_, L.endPoint_mem_marked a⟩ (L.endVec a)

/-- The pairs in positive order are those in the order of the places on the line of the edge. -/
lemma isPositiveFrame_end_iff {a b : L.ends} (h : L.endPoint a = L.endPoint b) :
    IsPositiveFrame (L.endPoint a) (L.endVec a) (L.endVec b) ↔ B.endAt L a < B.endAt L b := by
  set p : S.marked := ⟨_, L.endPoint_mem_marked a⟩
  have e : (⟨_, L.endPoint_mem_marked b⟩ : S.marked) = p := Subtype.ext h.symm
  rw [endAt, endAt, e]
  exact B.endCoord_lt_iff p
    (B.differential_endVelocity_pos (B.isArcFamily (CurveDiagram.isArc_of_mem_ends a)) 0 a.1.2 rfl)
    (B.differential_endVelocity_pos (B.isArcFamily (CurveDiagram.isArc_of_mem_ends b)) 0 b.1.2
      h.symm)

lemma endAt_ne {a b : L.ends} (h : L.endPoint a = L.endPoint b) (hne : a ≠ b) :
    B.endAt L a ≠ B.endAt L b :=
  B.endCoord_ne L.toCurveDiagram (CurveDiagram.isArc_of_mem_ends a)
    (CurveDiagram.isArc_of_mem_ends b) h fun e => hne (Subtype.ext (Prod.ext e.1 e.2))

/-- Heights in positive order have no inversions. -/
lemma inversions_eq_empty {h : Fin L.numCurves → ℝ → ℝ} (H : IsShiftHeight B L h) :
    L.inversions h = ∅ :=
  Finset.eq_empty_of_forall_notMem fun ⟨a, b⟩ hab => by
    obtain ⟨⟨hp, hf⟩, hlt⟩ := Link.mem_inversions.1 hab
    exact lt_asymm hlt (H.end_order _ (CurveDiagram.isArc_of_mem_ends a) _ _
      (CurveDiagram.isArc_of_mem_ends b) _ hp ((B.isPositiveFrame_end_iff hp).1 hf))

/-- Heights without inversions are in positive order. -/
lemma isShiftHeight_of_inversions_eq_empty {h : Fin L.numCurves → ℝ → ℝ} (H : IsLinkHeight L h)
    (h0 : L.inversions h = ∅) : IsShiftHeight B L h := by
  refine ⟨H, fun i hi a j hj b e hlt => ?_⟩
  have hne : ¬(i = j ∧ a = b) := by
    rintro ⟨rfl, rfl⟩
    exact lt_irrefl _ hlt
  refine lt_of_le_of_ne (not_lt.1 fun hh => ?_) (H.end_ne i hi a j hj b e hne).symm
  let x : L.ends := ⟨(i, a), Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩⟩
  let y : L.ends := ⟨(j, b), Finset.mem_filter.2 ⟨Finset.mem_univ _, hj⟩⟩
  have : (x, y) ∈ L.inversions h := Link.mem_inversions.2
    ⟨⟨e, (B.isPositiveFrame_end_iff (a := x) (b := y) e).2 hlt⟩, hh⟩
  simp [h0] at this

/-- The end of the slid tangle of an end of the link. -/
def tangleEnd (L : Link S) (a : L.ends) : Fin (Fintype.card (ArcIndex L)) × Bool :=
  (Fintype.equivFin (ArcIndex L) ⟨a.1.1, CurveDiagram.isArc_of_mem_ends a⟩, a.1.2)

lemma tangleEnd_surjective (z : Fin (Fintype.card (ArcIndex L)) × Bool) :
    ∃ a, tangleEnd L a = z :=
  ⟨⟨(arcOf L z.1, z.2), Finset.mem_filter.2 ⟨Finset.mem_univ _, arcOf_isArc L z.1⟩⟩, by
    simp [tangleEnd, arcOf]⟩

lemma endPoint_tangleEnd {h : Fin L.numCurves → ℝ → ℝ} (H : IsLinkHeight L h) (a : L.ends) :
    (B.shiftTangle L h H).endPoint (tangleEnd L a) =
      B.shiftBand L h a.1.1 (endParam a.1.2) := by
  show B.shiftBand L h (arcOf L (tangleEnd L a).1) (endTime a.1.2) = _
  rw [arcTime_eq]
  simp [tangleEnd, arcOf]

/-- The shadow of a slid end is the point of the edge chart at the slope of the end. -/
lemma slidePunctured_end (a : L.ends) :
    B.slidePunctured L.toCurveDiagram a.1.1 (endParam a.1.2) =
      B.edgeChart ⟨_, L.endPoint_mem_marked a⟩
        (planeCoords 0 (B.endSlope ⟨_, L.endPoint_mem_marked a⟩ (L.endVec a))) := by
  refine Subtype.ext ?_
  rw [B.edgeChart_endSlope]
  exact B.slideCurve_end L.toCurveDiagram (CurveDiagram.isArc_of_mem_ends a) a.1.2

/-- A parameter of the slid tangle over the shadow of an end is that end. -/
lemma eq_endParam_of_shadow {h : Fin L.numCurves → ℝ → ℝ} (H : IsLinkHeight L h) (a : L.ends)
    (x : (B.shiftTangle L h H).toTangle.Param)
    (hx : ((B.shiftTangle L h H).toTangle.pointAt x).proj.1 =
      ((B.shiftTangle L h H).endPoint (tangleEnd L a)).proj.1) :
    x = (B.shiftTangle L h H).toTangle.endParam (tangleEnd L a) := by
  rw [B.endPoint_tangleEnd H a] at hx
  have hi := CurveDiagram.isArc_of_mem_ends a
  have hb : endParam a.1.2 ∈ paramDomain (L.isArc a.1.1) := by
    rw [hi]
    exact endParam_mem_paramDomain _
  have hni : endParam a.1.2 ∉ innerDomain (L.isArc a.1.1) := by
    rw [hi]
    cases a.1.2 <;> simp [endParam, innerDomain]
  rcases x with ⟨k, t⟩ | ⟨k, t⟩
  · rcases B.slideCurve_meet L.toCurveDiagram (t := endParam a.1.2)
      (show t ∈ paramDomain (L.isArc (loopOf L k)) from
        (congrArg paramDomain (loopOf_isArc L k)).ge (mem_univ t)) hb
      (congrArg Subtype.val hx) with ⟨hk, -⟩ | ⟨-, h2, -⟩
    · exact absurd ((loopOf_isArc L k).symm.trans ((congrArg L.isArc hk).trans hi))
        Bool.false_ne_true
    · exact absurd h2 hni
  · rcases B.slideCurve_meet L.toCurveDiagram (t := endParam a.1.2)
      (show (t : ℝ) ∈ paramDomain (L.isArc (arcOf L k)) from
        (congrArg paramDomain (arcOf_isArc L k)).ge t.2) hb
      (congrArg Subtype.val hx) with ⟨hk, ht⟩ | ⟨-, h2, -⟩
    · have hk' : k = (tangleEnd L a).1 := (Fintype.equivFin _).symm.injective
        (Subtype.ext (hk.trans (by simp [tangleEnd])))
      exact congrArg Sum.inr (Prod.ext hk' (Subtype.ext (ht.symm.trans (arcTime_eq _).symm)))
    · exact absurd h2 hni

variable {R : Type*} [CommRing R]

/-- Exchange of two ends out of positive order, consecutive in height at their marked point. -/
lemma mk_shiftTangle_exchange (v : Rˣ) {h h' : Fin L.numCurves → ℝ → ℝ} (H : IsLinkHeight L h)
    (H' : IsLinkHeight L h') {a b : L.ends} (hab : (a, b) ∈ L.inversions h)
    (hgap : ∀ z : L.ends, L.endPoint z = L.endPoint a →
      ¬(h a.1.1 (endParam a.1.2) < h z.1.1 (endParam z.1.2) ∧
        h z.1.1 (endParam z.1.2) < h b.1.1 (endParam b.1.2)))
    (hswap : h' b.1.1 (endParam b.1.2) < h' a.1.1 (endParam a.1.2))
    (hord : ∀ x y : L.ends, L.endPoint x = L.endPoint y → x ≠ y →
      ¬((x = a ∧ y = b) ∨ (x = b ∧ y = a)) →
      0 < (h x.1.1 (endParam x.1.2) - h y.1.1 (endParam y.1.2)) *
        (h' x.1.1 (endParam x.1.2) - h' y.1.1 (endParam y.1.2))) :
    StatedSkeinAlgebra.mk S.puncturedOrientation v (B.shiftTangle L h H) =
      (↑(v ^ 2)⁻¹ : R) • StatedSkeinAlgebra.mk S.puncturedOrientation v
        (B.shiftTangle L h' H') := by
  obtain ⟨⟨hp, hf⟩, hlt⟩ := Link.mem_inversions.1 hab
  set p : S.marked := ⟨_, L.endPoint_mem_marked a⟩
  have hpb : (⟨_, L.endPoint_mem_marked b⟩ : S.marked) = p := Subtype.ext hp.symm
  have hcoord := (B.isPositiveFrame_end_iff hp).1 hf
  rw [endAt, endAt, hpb] at hcoord
  set α := B.shiftTangle L h H
  have hsh : ∀ x : α.toTangle.Param, ((B.shiftTangle L h' H').toTangle.pointAt x).proj.1 =
      (α.toTangle.pointAt x).proj.1 := fun x => by rcases x with x | x <;> rfl
  refine StatedSkeinAlgebra.mk_eq_smul_of_exchange (α := α) (B.isVertical_shiftTangle H)
    (hb := (B.shiftTangle L h' H').isTangleBand) (B.isVertical_shiftTangle H') hsh
    (B.isPositiveHalfPlaneChart_edgeChart p) (a := B.endSlope p (L.endVec a))
    (b := B.endSlope p (L.endVec b)) (shiftAngle_strictMono.lt_iff_lt.1 hcoord)
    (p := tangleEnd L a) (q := tangleEnd L b) ?_ ?_ ?_ ?_ (B.eq_endParam_of_shadow H a)
    (B.eq_endParam_of_shadow H b) ?_ ?_ rfl
  · rw [B.endPoint_tangleEnd H]
    exact B.slidePunctured_end a
  · rw [B.endPoint_tangleEnd H]
    refine (B.slidePunctured_end b).trans ?_
    rw [hpb]
  · rw [B.endPoint_tangleEnd H, B.endPoint_tangleEnd H]
    exact squash_strictMono hlt
  · rintro z ⟨he, hl⟩ ⟨-, hl'⟩
    obtain ⟨c, rfl⟩ := tangleEnd_surjective (L := L) z
    rw [B.endPoint_tangleEnd H] at he hl hl'
    rw [B.endPoint_tangleEnd H] at he hl
    rw [B.endPoint_tangleEnd H] at hl'
    refine hgap c (B.end_eq_of_sameBoundaryEdge L (CurveDiagram.isArc_of_mem_ends a)
      (CurveDiagram.isArc_of_mem_ends c) he).symm
      ⟨squash_strictMono.lt_iff_lt.1 hl, squash_strictMono.lt_iff_lt.1 hl'⟩
  · show ((B.shiftTangle L h' H').endPoint (tangleEnd L b)).height <
      ((B.shiftTangle L h' H').endPoint (tangleEnd L a)).height
    rw [B.endPoint_tangleEnd H', B.endPoint_tangleEnd H']
    exact squash_strictMono hswap
  · intro x y hne hor hnot
    let idx : α.toTangle.Param → Fin L.numCurves × ℝ :=
      Sum.elim (fun k => (loopOf L k.1, k.2)) fun k => (arcOf L k.1, (k.2 : ℝ))
    have hdom : ∀ x, (idx x).2 ∈ paramDomain (L.isArc (idx x).1) := fun x => by
      rcases x with k | k
      · show k.2 ∈ paramDomain (L.isArc (loopOf L k.1))
        exact (congrArg paramDomain (loopOf_isArc L k.1)).ge (mem_univ k.2)
      · show (k.2 : ℝ) ∈ paramDomain (L.isArc (arcOf L k.1))
        exact (congrArg paramDomain (arcOf_isArc L k.1)).ge k.2.2
    have hpt : ∀ {k : Fin L.numCurves → ℝ → ℝ} (K : IsLinkHeight L k) x,
        (B.shiftTangle L k K).toTangle.pointAt x = B.shiftBand L k (idx x).1 (idx x).2 :=
      fun K x => by rcases x with k | k <;> rfl
    have hpar : ∀ x (c : L.ends), (idx x).1 = c.1.1 → (idx x).2 = endParam c.1.2 →
        x = α.toTangle.endParam (tangleEnd L c) := fun x c h1 h2 =>
      B.eq_endParam_of_shadow H c x (by rw [hpt H x, h1, h2, B.endPoint_tangleEnd H])
    rw [hpt H, hpt H] at hne hor
    suffices key : 0 < (squash (h (idx x).1 (idx x).2) - squash (h (idx y).1 (idx y).2)) *
        (squash (h' (idx x).1 (idx x).2) - squash (h' (idx y).1 (idx y).2)) by
      rcases x with k | k <;> rcases y with l | l <;> exact key
    refine B.shiftBand_mul_pos H H' (hdom x) (hdom y) hne hor
      fun hi c hc hj d hd he hne' => ?_
    rw [hc, hd]
    let x' : L.ends := ⟨((idx x).1, c), Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩⟩
    let y' : L.ends := ⟨((idx y).1, d), Finset.mem_filter.2 ⟨Finset.mem_univ _, hj⟩⟩
    refine hord x' y' he
      (fun e => hne' ⟨congrArg (fun z : L.ends => z.1.1) e, congrArg (fun z : L.ends => z.1.2) e⟩)
      fun hh => hnot ?_
    rw [hpar x x' rfl hc, hpar y y' rfl hd]
    rcases hh with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rw [e1, e2] <;> simp

/-- The slid tangle at any heights is that in positive order times `v⁻²` for each inversion. -/
theorem mk_shiftTangle_eq_smul (v : Rˣ) {h h₀ : Fin L.numCurves → ℝ → ℝ} (H : IsLinkHeight L h)
    (H₀ : IsShiftHeight B L h₀) :
    StatedSkeinAlgebra.mk S.puncturedOrientation v (B.shiftTangle L h H) =
      (↑((v ^ 2)⁻¹ ^ (L.inversions h).card) : R) •
        StatedSkeinAlgebra.mk S.puncturedOrientation v
          (B.shiftTangle L h₀ H₀.toIsLinkHeight) := by
  classical
  induction hn : (L.inversions h).card generalizing h with
  | zero =>
    rw [pow_zero, Units.val_one, one_smul]
    exact StatedSkeinAlgebra.mk_congr (B.shiftTangle_isIsotopic
      (B.isShiftHeight_of_inversions_eq_empty H (Finset.card_eq_zero.1 hn)) H₀)
  | succ n ih =>
    obtain ⟨⟨a, b⟩, hab, hmin⟩ := Finset.exists_min_image (L.inversions h)
      (fun p => h p.2.1.1 (endParam p.2.1.2) - h p.1.1.1 (endParam p.1.1.2))
      (Finset.card_pos.1 (by omega))
    obtain ⟨⟨hp, hf⟩, hlt⟩ := Link.mem_inversions.1 hab
    have hne : a ≠ b := fun e => by simp [e] at hlt
    set g : L.ends → ℝ := fun z => h z.1.1 (endParam z.1.2)
    have hginj : ∀ x y : L.ends, L.endPoint x = L.endPoint y → x ≠ y → g x ≠ g y :=
      fun x y e hxy => H.end_ne _ (CurveDiagram.isArc_of_mem_ends x) _ _
        (CurveDiagram.isArc_of_mem_ends y) _ e fun e' => hxy (Subtype.ext (Prod.ext e'.1 e'.2))
    have hgap : ∀ z, L.endPoint z = L.endPoint a → ¬(g a < g z ∧ g z < g b) := by
      rintro z hz ⟨h1, h2⟩
      have hza : z ≠ a := fun e => by simp [e] at h1
      have hzb : z ≠ b := fun e => by simp [e] at h2
      rcases (B.endAt_ne hz.symm hza.symm).lt_or_gt with h3 | h3
      · have := hmin (a, z) (Link.mem_inversions.2
          ⟨⟨hz.symm, (B.isPositiveFrame_end_iff hz.symm).2 h3⟩, h1⟩)
        simp only at this
        linarith
      · have := hmin (z, b) (Link.mem_inversions.2 ⟨⟨hz.trans hp, (B.isPositiveFrame_end_iff
          (hz.trans hp)).2 (h3.trans ((B.isPositiveFrame_end_iff hp).1 hf))⟩, h2⟩)
        simp only at this
        linarith
    set σ := Equiv.swap a b
    let e : Fin L.numCurves → Bool → ℝ := fun i c =>
      if hi : L.isArc i = true then
        g (σ ⟨(i, c), Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩⟩) else 0
    obtain ⟨G, hG, hGe⟩ := exists_heightField (fun _ h => B.mem_boundary h) L e
    set h' := fieldHeight G L
    have hg' : ∀ z : L.ends, h' z.1.1 (endParam z.1.2) = g (σ z) := fun z => by
      rw [hGe _ (CurveDiagram.isArc_of_mem_ends z)]
      exact dif_pos (CurveDiagram.isArc_of_mem_ends z)
    have hpt : ∀ z, L.endPoint (σ z) = L.endPoint z := fun z => by
      rcases eq_or_ne z a with rfl | h1
      · simp [σ, hp]
      rcases eq_or_ne z b with rfl | h2
      · simp [σ, hp]
      · simp [σ, Equiv.swap_apply_of_ne_of_ne h1 h2]
    have H' : IsLinkHeight L h' := hG.isLinkHeight fun i hi x j hj y e' hne' => by
      let x' : L.ends := ⟨(i, x), Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩⟩
      let y' : L.ends := ⟨(j, y), Finset.mem_filter.2 ⟨Finset.mem_univ _, hj⟩⟩
      show h' x'.1.1 (endParam x'.1.2) ≠ h' y'.1.1 (endParam y'.1.2)
      rw [hg', hg']
      refine hginj _ _ (by rw [hpt, hpt]; exact e') fun e'' => hne' ?_
      exact ⟨congrArg (fun z : L.ends => z.1.1) (σ.injective e''),
        congrArg (fun z : L.ends => z.1.2) (σ.injective e'')⟩
    -- off the exchanged pair the order is kept
    have hkeep : ∀ x y : L.ends, L.endPoint x = L.endPoint y → x ≠ y →
        ¬((x = a ∧ y = b) ∨ (x = b ∧ y = a)) → (g x < g y ↔ g (σ x) < g (σ y)) := by
      intro x y e' hxy hnot
      have hout : ∀ z, z ≠ a → z ≠ b → L.endPoint z = L.endPoint a →
          (g z < g a ↔ g z < g b) ∧ (g a < g z ↔ g b < g z) := fun z h1 h2 hz =>
        ⟨⟨fun h => h.trans hlt, fun h => lt_of_le_of_ne (not_lt.1 fun h' => hgap z hz ⟨h', h⟩)
            (hginj z a hz h1)⟩,
          ⟨fun h => lt_of_le_of_ne (not_lt.1 fun h' => hgap z hz ⟨h, h'⟩)
            (hginj b z (hp.symm.trans hz.symm) h2.symm), fun h => hlt.trans h⟩⟩
      rcases eq_or_ne x a with rfl | hxa
      · have := hout y hxy.symm (fun e'' => hnot (.inl ⟨rfl, e''⟩)) e'.symm
        rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hxy.symm
          fun e'' => hnot (.inl ⟨rfl, e''⟩)]
        exact this.2
      rcases eq_or_ne x b with rfl | hxb
      · have := hout y (fun e'' => hnot (.inr ⟨rfl, e''⟩)) hxy.symm (e'.symm.trans hp.symm)
        rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne
          (fun e'' => hnot (.inr ⟨rfl, e''⟩)) hxy.symm]
        exact this.2.symm
      rw [show σ x = x from Equiv.swap_apply_of_ne_of_ne hxa hxb]
      rcases eq_or_ne y a with rfl | hya
      · rw [Equiv.swap_apply_left]
        exact (hout x hxa hxb e').1
      rcases eq_or_ne y b with rfl | hyb
      · rw [Equiv.swap_apply_right]
        exact (hout x hxa hxb (e'.trans hp.symm)).1.symm
      rw [show σ y = y from Equiv.swap_apply_of_ne_of_ne hya hyb]
    have hswap : h' b.1.1 (endParam b.1.2) < h' a.1.1 (endParam a.1.2) := by
      rw [hg', hg', Equiv.swap_apply_left, Equiv.swap_apply_right]
      exact hlt
    rw [B.mk_shiftTangle_exchange v H H' hab hgap hswap fun x y e' hxy hnot => ?_]
    · have hcard : (L.inversions h').card = n := by
        suffices L.inversions h' = (L.inversions h).erase (a, b) by
          rw [this, Finset.card_erase_of_mem hab, hn, Nat.add_sub_cancel]
        ext ⟨x, y⟩
        rw [Finset.mem_erase, Link.mem_inversions, Link.mem_inversions, hg', hg']
        constructor
        · rintro ⟨⟨e', hf'⟩, hl⟩
          have hxy : x ≠ y := fun e'' => by simp [e''] at hl
          have hnot : ¬((x = a ∧ y = b) ∨ (x = b ∧ y = a)) := by
            rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
            · rw [Equiv.swap_apply_left, Equiv.swap_apply_right] at hl
              exact lt_asymm hl hlt
            · exact lt_asymm ((B.isPositiveFrame_end_iff e').1 hf')
                ((B.isPositiveFrame_end_iff hp).1 hf)
          exact ⟨fun e'' => hnot (.inl (Prod.ext_iff.1 e'')), ⟨e', hf'⟩,
            (hkeep x y e' hxy hnot).2 hl⟩
        · rintro ⟨hne', ⟨e', hf'⟩, hl⟩
          have hxy : x ≠ y := fun e'' => by simp [e''] at hl
          refine ⟨⟨e', hf'⟩, (hkeep x y e' hxy ?_).1 hl⟩
          rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · exact hne' rfl
          · exact lt_asymm ((B.isPositiveFrame_end_iff e').1 hf')
              ((B.isPositiveFrame_end_iff hp).1 hf)
      rw [ih H' hcard, smul_smul, ← Units.val_mul, ← pow_succ']
    · have hiff := hkeep x y e' hxy hnot
      rw [hg', hg']
      rcases (hginj x y e' hxy).lt_or_gt with h1 | h1
      · exact mul_pos_of_neg_of_neg (sub_neg.2 h1) (sub_neg.2 (hiff.1 h1))
      · exact mul_pos (sub_pos.2 h1) (sub_pos.2 ((hkeep y x e'.symm hxy.symm fun hh =>
          hnot (hh.symm.imp (fun q => ⟨q.2, q.1⟩) fun q => ⟨q.2, q.1⟩)).1 h1))

end ShiftBoxes

end Canon.MarkedSurface
