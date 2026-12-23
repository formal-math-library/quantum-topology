import Canon.Other.Proofs.Lemmas.Skein.Bigon.SimpleArcs
import Canon.Other.Proofs.Lemmas.Skein.MarkedBasis.Pinning.EdgeChart
import Canon.Other.Proofs.Lemmas.Skein.StatedSmall.BigonNormalForm

/-!
# Diagrams of crossing arcs on the bigon

An embedded diagram on the bigon without loops, all of whose arcs lead from one edge to the other,
is determined up to isotopy by the number of its arcs, if it is in positive order and all its ends
have one sign.

## Main results

* `Canon.Skein.Bigon.isIsotopic_of_crossing`
-/

noncomputable section

open Set
open scoped Manifold ContDiff

namespace Canon.Skein

namespace Bigon

lemma strictMono_mul_stripScale : StrictMono fun y : ℝ => y * stripScale y := fun a b hab => by
  have hinv : ∀ y : ℝ, stripPos (y * stripScale y) = y := fun y => by
    rw [stripPos, show 1 - (y * stripScale y) ^ 2 = stripScale y ^ 2 by
      linear_combination (-1 : ℝ) * stripScale_sq y, Real.sqrt_sq (stripScale_pos y).le,
      mul_div_cancel_right₀ _ (stripScale_pos y).ne']
  refine lt_of_not_ge fun h => ?_
  rcases h.eq_or_lt with e | l
  · exact hab.ne' (mul_stripScale_injective e)
  · have := stripPos_lt (sq_mul_stripScale_lt b) (sq_mul_stripScale_lt a) l
    rw [hinv, hinv] at this
    exact lt_asymm hab this

variable {T : Tangle bigon.punctured}

/-- In positive order the higher of two ends on the left edge is the lower one along the strip,
and on the right edge the higher one is further along it. -/
lemma height_lt_of_isPositivelyOrdered (hT : T.IsPositivelyOrdered) {p q : T.End}
    (hx : (spotOf (T.endPoint p).proj).1 = (spotOf (T.endPoint q).proj).1)
    (hy : (spotOf (T.endPoint p).proj).2.1 < (spotOf (T.endPoint q).proj).2.1) :
    ((spotOf (T.endPoint p).proj).1 = 0 → (T.endPoint q).height < (T.endPoint p).height) ∧
      ((spotOf (T.endPoint p).proj).1 = 1 → (T.endPoint p).height < (T.endPoint q).height) := by
  have hb := isBoundaryPoint_iff.1 (T.isTangleBand.end_boundary p.1 p.2)
  have hne : (T.endPoint p).proj.1 ≠ (T.endPoint q).proj.1 := fun e => hy.ne (by
    simp only [spotOf, e])
  have hval : ∀ r : T.End, SmoothDisc.val (T.endPoint r).proj.1.1 =
      stripPlane (spotOf (T.endPoint r).proj).1 (spotOf (T.endPoint r).proj).2.1 := fun r => by
    conv_lhs => rw [← stripPoint_stripInv (T.endPoint r).proj.1]
    exact val_stripPoint (stripInv_mem _) _
  have hmono := strictMono_mul_stripScale hy
  have hs := stripScale_pos
  rcases boundaryPrecedes_or (sameBoundaryEdge_of_eq (q := (T.endPoint q).proj) hb hx) hne with
    hpq | hqp
  · have h := hT p q hpq
    have key := DiscTangle.precedes_sides (P := bigon.marked) DiscTangle.bigon_poles.1
      DiscTangle.bigon_poles.2 hpq
    refine ⟨fun h0 => absurd key ?_, fun _ => h⟩
    erw [hval p, hval q]
    rw [← hx, h0]
    rintro (⟨h1, -, -⟩ | ⟨-, -, h2⟩)
    · simp [stripPlane] at h1
      linarith [hs (spotOf (T.endPoint p).proj).2.1]
    · simp [stripPlane] at h2
      linarith
  · have h := hT q p hqp
    have key := DiscTangle.precedes_sides (P := bigon.marked) DiscTangle.bigon_poles.1
      DiscTangle.bigon_poles.2 hqp
    refine ⟨fun _ => h, fun h0 => absurd key ?_⟩
    erw [hval p, hval q]
    rw [← hx, h0]
    rintro (⟨-, -, h2⟩ | ⟨h1, -, -⟩)
    · simp [stripPlane] at h2
      linarith
    · simp [stripPlane] at h1
      linarith [hs (spotOf (T.endPoint q).proj).2.1]

open StripModel

/-- An embedded diagram of crossing arcs in positive order is given, with one sign on all ends, by
a crossing system of arcs with heights. -/
theorem exists_isCrossing {α : StatedTangle bigon.punctured} (hT : α.toTangle.IsEmbeddedDiagram)
    (h0 : α.numLoops = 0) (hord : α.toTangle.IsPositivelyOrdered)
    (hcross : ∀ i, ¬SameBoundaryEdge (α.endPoint (i, false)).proj.1
      (α.endPoint (i, true)).proj.1)
    {ε : ℤˣ} (hε : ∀ p, α.state p = ε) :
    ∃ (u : Fin α.numArcs → ℝ → ℂ) (h : Fin α.numArcs → ℝ → ℝ) (hd : IsHalfPlaneData u h)
      (hc : IsCrossing u h), α.IsIsotopic (hd.bigonTangle hc.isOuter ε) := by
  have : IsEmpty (Fin α.numLoops) := by rw [h0]; infer_instance
  set c := tangleCoord α.toTangle
  have hcb : IsCoordBand c := isCoordBand_tangleCoord _
  -- shift along the strip until the ends on the right edge lie at positive places
  set C : ℝ := 1 + ∑ p : α.End, |(spotOf (α.endPoint p).proj).2.1|
  have hC : ∀ p : α.End, 0 < (spotOf (α.endPoint p).proj).2.1 + C := fun p => by
    have := Finset.single_le_sum
      (f := fun q : α.End => |(spotOf (α.endPoint q).proj).2.1|) (fun q _ => abs_nonneg _)
      (Finset.mem_univ p)
    linarith [neg_abs_le (spotOf (α.endPoint p).proj).2.1]
  set d : ℝ → Fin α.numLoops ⊕ Fin α.numArcs → ℝ → Spot × Spot := fun s k t =>
    (((c k t).1.1, (c k t).1.2.1 + s * C, (c k t).1.2.2), (c k t).2)
  have hd' : ∀ (s : ℝ) k, ∀ t ∈ dom k, derivWithin (fun r => (d s k r).1) (dom k) t =
      derivWithin (fun r => (c k r).1) (dom k) t := fun s k t ht => by
    rw [show (fun r => (d s k r).1) = fun r => (c k r).1 + ((0, s * C, 0) : Spot) from
      funext fun r => Prod.ext (add_zero _).symm (Prod.ext rfl (add_zero _).symm)]
    exact derivWithin_add_const ..
  have hdb : ∀ s, IsCoordBand (d s) := fun s =>
    { smooth := fun k => ((hcb.smooth k).fst.fst.prodMk
        (((hcb.smooth k).fst.snd.fst.add contDiffOn_const).prodMk
          (hcb.smooth k).fst.snd.snd)).prodMk (hcb.smooth k).snd
      periodic := fun i t => by simp only [d, hcb.periodic i t]
      mem_slab := fun k t ht => hcb.mem_slab k t ht
      height := hcb.height
      loop_interior := hcb.loop_interior
      arc_interior := hcb.arc_interior
      ends := hcb.ends
      injective := fun k l a ha t ht e => hcb.injective k l a ha t ht (by
        simp only [d, Prod.mk.injEq, add_left_inj] at e
        exact Prod.ext e.1 (Prod.ext e.2.1 e.2.2))
      independent := fun k t ht => by
        rw [hd' s k t ht]
        exact hcb.independent k t ht
      transverse := fun i e => by
        have := hd' s (.inr i) (endTime e) (endTime_mem e)
        rw [show derivWithin (fun r => (d s (.inr i) r).1) (Icc 0 1) (endTime e) = _ from this]
        exact hcb.transverse i e
      vertical := hcb.vertical
      ends_ne := hcb.ends_ne }
  have hiso : α.IsIsotopic ((hdb 1).stated fun _ => ε) := by
    refine .trans _ (hcb.stated fun _ => ε) _ (isIsotopic_of_coord_eq ?_ ?_)
      (IsCoordBand.isIsotopic_of_family hcb (hdb 1) d (fun k => ?_) hdb
        (fun k t _ => by simp [d]) (fun k => eqOn_refl _ _) ε)
    · exact (coordSupport_eq _).trans hcb.coordSupport_tangle.symm
    · refine (coordEnds_eq _).trans (Eq.trans ?_ (hcb.coordEnds_stated _).symm)
      exact congrArg range (funext fun p => Prod.ext rfl (hε p))
    · have hc2 : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ => c k q.2) (univ ×ˢ dom k) :=
        (hcb.smooth k).comp contDiff_snd.contDiffOn fun q hq => hq.2
      exact (hc2.fst.fst.prodMk ((hc2.fst.snd.fst.add
        (contDiff_fst.mul contDiff_const).contDiffOn).prodMk hc2.fst.snd.snd)).prodMk hc2.snd
  -- the band is one of the triangle
  have hlev : ∀ k, ∀ t ∈ dom k, (c k t).1.1 = 1 →
      ∃ p : α.End, (c k t).1 = spotOf (α.endPoint p).proj := fun k t ht hx => by
    obtain ⟨i, e, hj⟩ := hcb.isEnd_of_mem (IsCoordBand.jetAt_mem c ht) (.inr hx)
    exact ⟨(i, e), congrArg (fun j => j.1) hj⟩
  have hmem : ∀ k, ∀ t ∈ dom k, (d 1 k t).1 ∈ stripSet false := fun k t ht =>
    ⟨hcb.mem_slab k t ht, fun hx => by
      obtain ⟨p, hp⟩ := hlev k t ht hx
      simp only [d, one_mul, hp]
      exact (hC p).ne', fun h => absurd h Bool.false_ne_true⟩
  have hB : IsBand false (d 1) :=
    { smooth := (hdb 1).smooth
      periodic := (hdb 1).periodic
      mem := hmem
      height := (hdb 1).height
      loop_interior := (hdb 1).loop_interior
      arc_interior := (hdb 1).arc_interior
      ends := (hdb 1).ends
      injective := (hdb 1).injective
      independent := (hdb 1).independent
      transverse := (hdb 1).transverse
      vertical := (hdb 1).vertical
      ends_ne := fun p q hpq e => (hdb 1).ends_ne p q hpq e.1 }
  -- it is an embedded diagram
  have hvert : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, ∃ a > (0 : ℝ), (c (.inr i) t).2 = (0, 0, a) :=
    fun i t ht => by
      obtain ⟨a, ha, e⟩ := hT.2.1 i t ht
      refine ⟨a, ha, pointDeriv_injective (spotOf_mem_slab (α.arc i t).proj) ?_⟩
      rw [pointDeriv_vertical (spotOf_mem_slab _)]
      exact (pointDeriv_spotDeriv _ _).trans e
  have hT' : hB.tangle.IsEmbeddedDiagram := by
    have : IsEmpty (Fin hB.tangle.numLoops) := ‹IsEmpty (Fin α.numLoops)›
    refine ⟨fun i => isEmptyElim i, fun i t ht => ?_, fun i => isEmptyElim i,
      fun i => isEmptyElim i, fun i j s hs t ht e => ?_⟩
    · obtain ⟨a, ha, e⟩ := hvert i t ht
      refine ⟨a, ha, ?_⟩
      show StripModel.pointDeriv false (d 1 (.inr i) t).1 (d 1 (.inr i) t).2 = _
      rw [show (d 1 (.inr i) t).2 = (c (.inr i) t).2 from rfl, e,
        StripModel.pointDeriv_vertical (hmem (.inr i) t ht)]
    · refine hT.2.2.2.2 i j s hs t ht ?_
      have e' := congrArg (fun z => coordAt false (z, (0 : ℝ))) e
      have hz : ∀ (k : Fin α.numArcs) r, r ∈ Icc (0 : ℝ) 1 →
          coordAt false ((hB.tangle.arc k r).proj.1, (0 : ℝ)) =
            ((d 1 (.inr k) r).1.1, (d 1 (.inr k) r).1.2.1, 0) := fun k r hr => by
        have := coordAt_pointAt (b := false) (hmem (.inr k) r hr)
        rw [Prod.ext_iff, Prod.ext_iff] at this
        exact Prod.ext this.1 (Prod.ext this.2.1 rfl)
      rw [hz i s hs, hz j t ht] at e'
      simp only [d, Prod.mk.injEq, and_true, add_left_inj] at e'
      rw [← stripPoint_stripInv (α.arc i s).proj.1, ← stripPoint_stripInv (α.arc j t).proj.1]
      exact congrArg₂ stripPoint e'.1 e'.2
  obtain ⟨u, h, hd, -, hu⟩ :=
    StripModel.exists_halfPlaneBand hT' (show hB.tangle.numLoops = 0 from h0)
  have hu' : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1,
      u i t = toHalfPlane (d 1 (.inr i) t).1 ∧ h i t = (c (.inr i) t).1.2.2 := fun i t ht => by
    obtain ⟨e1, e2⟩ := hu i t ht
    exact ⟨e1.trans (congrArg toHalfPlane (coordAt_pointAt (hmem (.inr i) t ht))), e2⟩
  -- places of the ends on the line
  set y : α.End → ℝ := fun p => (spotOf (α.endPoint p).proj).2.1 + C
  have hre : ∀ p : α.End,
      ((spotOf (α.endPoint p).proj).1 = 0 → (u p.1 (endTime p.2)).re = Real.exp (Real.pi * y p)) ∧
      ((spotOf (α.endPoint p).proj).1 = 1 → (u p.1 (endTime p.2)).re = -Real.exp (Real.pi * y p)) :=
    fun p => by
      rw [(hu' p.1 _ (endTime_mem p.2)).1, toHalfPlane_re]
      have hx : (d 1 (.inr p.1) (endTime p.2)).1.1 = (spotOf (α.endPoint p).proj).1 := rfl
      have hy : (d 1 (.inr p.1) (endTime p.2)).1.2.1 = y p := by
        simp only [d, one_mul]
        rfl
      rw [hx, hy]
      exact ⟨fun e => by simp [e], fun e => by simp [e]⟩
  have hends : ∀ p : α.End,
      (spotOf (α.endPoint p).proj).1 = 0 ∨ (spotOf (α.endPoint p).proj).1 = 1 :=
    fun p => hcb.ends p.1 p.2
  have hout : IsOuter u := fun i e => by
    rcases hends (i, e) with x | x
    · exact .inl (((hre (i, e)).1 x).trans_gt (Real.exp_pos _))
    · refine .inr (((hre (i, e)).2 x).trans_lt (neg_lt_neg ?_))
      exact Real.one_lt_exp_iff.2 (mul_pos Real.pi_pos (hC _))
  -- turn the arcs that start on the right edge
  classical
  set r : Fin α.numArcs → Bool := fun i => decide ((spotOf (α.endPoint (i, false)).proj).1 = 1)
  set u₁ : Fin α.numArcs → ℝ → ℂ := fun i t => u i (if r i then 1 - t else t)
  set h₁ : Fin α.numArcs → ℝ → ℝ := fun i t => h i (if r i then 1 - t else t)
  have hturn : ∀ i, (fun t : ℝ => if r i then 1 - t else t) '' Icc (0 : ℝ) 1 = Icc 0 1 := by
    intro i
    cases r i
    · simp
    · simp
  have hend : ∀ i (e : Bool), (if r i then 1 - endTime e else endTime e) = endTime (xor (r i) e) :=
    fun i e => by cases r i <;> cases e <;> simp [endTime]
  have hside : ∀ i (e : Bool),
      (spotOf (α.endPoint (i, xor (r i) e)).proj).1 = cond e 1 0 := fun i e => by
    have hne : (spotOf (α.endPoint (i, false)).proj).1 ≠ (spotOf (α.endPoint (i, true)).proj).1 :=
      fun he => hcross i (sameBoundaryEdge_of_eq (hends _) he)
    by_cases hr : (spotOf (α.endPoint (i, false)).proj).1 = 1
    · have h1 := (hends (i, true)).resolve_right fun h1 => hne (hr.trans h1.symm)
      cases e <;> simp [r, hr, h1]
    · have h0' := (hends (i, false)).resolve_right hr
      have h1 := (hends (i, true)).resolve_left fun h1 => hne (h0'.trans h1.symm)
      cases e <;> simp [r, h0', h1]
  have hmaps : ∀ i, MapsTo (fun t : ℝ => if r i then 1 - t else t) (Icc 0 1) (Icc 0 1) := fun i =>
    mapsTo_iff_image_subset.2 (hturn i).le
  have hd₁ : IsHalfPlaneData u₁ h₁ :=
    { system := ⟨fun i => by
          cases hr : r i
          · simpa [u₁, hr] using hd.system.arc i
          · simpa [u₁, hr] using (hd.system.arc i).reverse,
        fun i j hij => (hd.system.disjoint hij).mono
          (by rintro _ ⟨t, ht, rfl⟩; exact mem_image_of_mem _ (hmaps i ht))
          (by rintro _ ⟨t, ht, rfl⟩; exact mem_image_of_mem _ (hmaps j ht))⟩
      end_ne := fun i e => by simp only [u₁, hend]; exact hd.end_ne i _
      smooth := fun i => (hd.smooth i).comp
        (by cases r i <;> simp only [Bool.false_eq_true, if_false, if_true] <;> fun_prop) (hmaps i)
      mem := fun i => (hd.mem i).comp (hmaps i)
      height_ne := fun p q hpq e => by
        simp only [u₁, h₁, hend] at e ⊢
        refine hd.height_ne (p.1, xor (r p.1) p.2) (q.1, xor (r q.1) q.2) (fun he => hpq ?_) e
        obtain ⟨a, b⟩ := p
        obtain ⟨a', b'⟩ := q
        obtain ⟨rfl, he⟩ : a = a' ∧ _ := Prod.ext_iff.1 he
        change xor (r a) b = xor (r a) b' at he
        rw [Bool.xor_right_inj.1 he] }
  have hc₁ : IsCrossing u₁ h₁ :=
    { left := fun i => by
        have e : (if r i then 1 - (0 : ℝ) else 0) = endTime (xor (r i) false) := hend i false
        simp only [u₁]
        rw [e, (hre (i, _)).1 (hside i false)]
        exact Real.exp_pos _
      right := fun i => by
        have e : (if r i then 1 - (1 : ℝ) else 1) = endTime (xor (r i) true) := hend i true
        simp only [u₁]
        rw [e, (hre (i, _)).2 (hside i true)]
        exact neg_lt_neg (Real.one_lt_exp_iff.2 (mul_pos Real.pi_pos (hC _)))
      falls := fun i j e hlt => by
        set p : α.End := (i, xor (r i) e)
        set q : α.End := (j, xor (r j) e)
        simp only [u₁, h₁, hend] at hlt ⊢
        rw [(hu' i _ (endTime_mem _)).2, (hu' j _ (endTime_mem _)).2]
        show (α.endPoint q).height < (α.endPoint p).height
        have hx : (spotOf (α.endPoint p).proj).1 = (spotOf (α.endPoint q).proj).1 :=
          (hside i e).trans (hside j e).symm
        cases e
        · rw [(hre p).1 (hside i false), (hre q).1 (hside j false), Real.exp_lt_exp,
            mul_lt_mul_iff_of_pos_left Real.pi_pos] at hlt
          exact (height_lt_of_isPositivelyOrdered hord hx
            (lt_of_add_lt_add_right hlt)).1 (hside i false)
        · rw [(hre p).2 (hside i true), (hre q).2 (hside j true), neg_lt_neg_iff, Real.exp_lt_exp,
            mul_lt_mul_iff_of_pos_left Real.pi_pos] at hlt
          exact (height_lt_of_isPositivelyOrdered hord hx.symm
            (lt_of_add_lt_add_right hlt)).2 (hside j true) }
  refine ⟨u₁, h₁, hd₁, hc₁, ?_⟩
  -- the vertical vectors become one
  set k : Fin α.numArcs → ℝ → ℝ := fun i t => (c (.inr i) t).2.2.2
  have hks : ∀ i, ContDiffOn ℝ ∞ (k i) (Icc 0 1) := fun i => (hcb.smooth (.inr i)).snd.snd.snd
  have hk : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, 0 < k i t ∧
      d 1 (.inr i) t = (fromHalfPlane (u i t) (h i t), (0, 0, k i t)) := fun i t ht => by
    obtain ⟨a, ha, e⟩ := hvert i t ht
    refine ⟨by simp only [k, e]; exact ha, Prod.ext ?_ (by simp only [d, k, e])⟩
    rw [(hu' i t ht).1, (hu' i t ht).2]
    exact (fromHalfPlane_toHalfPlane (hmem (.inr i) t ht)).symm
  have hkb := hd.isCoordBand hout hks fun i t ht => (hk i t ht).1
  refine hiso.trans _ _ _ (.trans _ (hkb.stated fun _ => ε) _
    (IsCoordBand.isIsotopic_of_image_eq _ _ ε ?_) (.trans _ (hd.bigonTangle hout ε) _ ?_
      (IsCoordBand.isIsotopic_of_image_eq _ _ ε ?_)))
  · simp only [iUnion_sum, iUnion_of_empty, empty_union]
    exact iUnion_congr fun i => image_congr fun t ht => (hk i t ht).2
  · let β := Real.smoothTransition
    refine IsCoordBand.isIsotopic_of_family _ _
      (fun s => halfPlaneBand u h fun i t => (1 - β s) * k i t + β s) (fun l => ?_)
      (fun s => hd.isCoordBand hout (fun i => (contDiffOn_const.mul (hks i)).add contDiffOn_const)
        fun i t ht => ?_) (fun l => ?_) (fun l => ?_) ε
    · rcases l with i | i
      · exact i.elim0
      have h1 : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ => (β q.1 : ℝ)) (univ ×ˢ Icc 0 1) :=
        (Real.smoothTransition.contDiff.comp contDiff_fst).contDiffOn
      have hu2 : ContDiffOn ℝ ∞ (u i) (Icc 0 1) := fun t ht =>
        ((hd.system.arc i).contDiffAt ht).contDiffWithinAt
      exact ((contDiffOn_fromHalfPlane.comp (hu2.prodMk (hd.smooth i))
          fun t ht => ⟨hd.mem_halfPlaneSet i ht, mem_univ _⟩).comp contDiff_snd.contDiffOn
            fun q hq => hq.2).prodMk (contDiffOn_const.prodMk (contDiffOn_const.prodMk
          (((contDiffOn_const.sub h1).mul ((hks i).comp contDiff_snd.contDiffOn
            fun q hq => hq.2)).add h1)))
    · rcases (Real.smoothTransition.nonneg s).eq_or_lt with e | e
      · simp [β, ← e, (hk i t ht).1]
      · exact add_pos_of_nonneg_of_pos
          (mul_nonneg (sub_nonneg.2 (Real.smoothTransition.le_one s)) (hk i t ht).1.le) e
    all_goals
      rcases l with i | i
      · exact i.elim0
      exact fun t _ => by simp [halfPlaneBand, β]
  · simp only [iUnion_sum, iUnion_of_empty, empty_union]
    refine iUnion_congr fun i => ?_
    show _ '' Icc 0 1 = _ '' Icc 0 1
    conv_lhs => rw [← hturn i, image_image]
    rfl

/-- Embedded diagrams of equally many crossing arcs in positive order with one sign on all ends
are isotopic. -/
theorem isIsotopic_of_crossing {α β : StatedTangle bigon.punctured}
    (hα : α.toTangle.IsEmbeddedDiagram) (hβ : β.toTangle.IsEmbeddedDiagram)
    (hα0 : α.numLoops = 0) (hβ0 : β.numLoops = 0) (hn : α.numArcs = β.numArcs)
    (hαo : α.toTangle.IsPositivelyOrdered) (hβo : β.toTangle.IsPositivelyOrdered)
    (hαc : ∀ i, ¬SameBoundaryEdge (α.endPoint (i, false)).proj.1 (α.endPoint (i, true)).proj.1)
    (hβc : ∀ i, ¬SameBoundaryEdge (β.endPoint (i, false)).proj.1 (β.endPoint (i, true)).proj.1)
    {ε : ℤˣ} (hαε : ∀ p, α.state p = ε) (hβε : ∀ p, β.state p = ε) : α.IsIsotopic β := by
  obtain ⟨u, h, hd, hc, hi⟩ := exists_isCrossing hα hα0 hαo hαc hαε
  obtain ⟨u', h', hd', hc', hi'⟩ := exists_isCrossing hβ hβ0 hβo hβc hβε
  revert u h
  rw [hn]
  intro u h hd hc hi
  exact (hi.trans _ _ _ (hc.isIsotopic hd hc' hd' ε)).trans _ _ _ hi'.symm

end Bigon

end Canon.Skein

end
