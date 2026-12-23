import Canon.Other.Proofs.Lemmas.Skein.GFiniteness.StepStrand
import Canon.Other.Proofs.Lemmas.Skein.RibbonGraph.ArcsPicture

/-!
# Drawings by step strands

A picture of step strands and flat squares is a drawing of a sliced diagram of crossings and
coupons when in each slab between two levels the strands present fall into rows: those to the left
and to the right of two walls run through the slab in their order, and between the walls there is
one crossing or one square with the strands at its places.

## Main definitions

* `Canon.Skein.IsRow`: strands that run through a slab in a given order with given ends.

## Main statements

* `Canon.Skein.isSlice_crossing_stepPicture`, `Canon.Skein.isSlice_coupon_stepPicture`,
  `Canon.Skein.isWordPicture_nil_stepPicture`: the slabs of one crossing, one coupon and no event.
* `Canon.Skein.isDrawing_restrict`: drawings from pictures reaching out of the cube at its bottom
  and top.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon.Skein

open RibbonExamples (Space)

universe u v

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}

/-- The part of a picture in one region inside the part in another. -/
lemma RibbonPicture.restrict_restrict {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] (P : RibbonPicture κ Coupon I M) {U V : Set M} (h : V ⊆ U) :
    (P.restrict U).restrict V = P.restrict V := by
  refine Prod.ext ?_ ?_ <;> ext x <;> simp only [RibbonPicture.restrict, RibbonPicture.ribbons,
    RibbonPicture.coupons, mem_ofPred_eq]
  · exact ⟨fun hx => ⟨hx.1.1, hx.2⟩, fun hx => ⟨⟨hx.1, h hx.2⟩, hx.2⟩⟩
  · exact ⟨fun hx => ⟨hx.1.1, hx.2⟩,
      fun ⟨hx, p, hp⟩ => ⟨⟨hx, p, h hp⟩, p, hp⟩⟩

/-- The points of a part of a picture are points of the picture. -/
lemma RibbonPicture.points_restrict_subset {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] (P : RibbonPicture κ Coupon I M) (U : Set M) :
    (P.restrict U).points ⊆ P.points := by
  rintro z (⟨d, hd, rfl⟩ | hz)
  · exact .inl ⟨d, hd.1, rfl⟩
  · simp only [mem_iUnion] at hz
    obtain ⟨c, hc, hp⟩ := hz
    exact .inr (mem_iUnion₂.2 ⟨c, hc.1, hp⟩)

variable {ι ι' : Type*} (S : ι → StepStrand κ) (Q : ι' → FlatSquare κ Coupon)

/-- The strands `k` run from the height `a` to the height `b` in their order from left to right
and have the ends `e`. -/
def IsRow {n : ℕ} (e : Fin n → TangleEnd κ) (k : Fin n → ι) (a b : ℝ) : Prop :=
  (∀ i, (S (k i)).tip = e i ∧ (S (k i)).lo ≤ a ∧ b ≤ (S (k i)).hi) ∧
    ∀ i j, i < j → ∀ y ∈ Icc a b, (S (k i)).x y < (S (k j)).x y

variable {S Q}

/-- Two strands of a row that meet at a height are one. -/
lemma IsRow.eq_of_x_eq {n : ℕ} {e : Fin n → TangleEnd κ} {k : Fin n → ι} {a b : ℝ}
    (h : IsRow S e k a b) {i j : Fin n} {y : ℝ} (hy : y ∈ Icc a b)
    (he : (S (k i)).x y = (S (k j)).x y) : i = j :=
  (lt_trichotomy i j).elim (fun hl => absurd he (h.2 i j hl y hy).ne)
    fun h' => h'.elim id fun hl => absurd he.symm (h.2 j i hl y hy).ne

/-- The strands `k`, cut to their intervals, are the ribbons of the picture in a region that
contains just these parts. -/
theorem isStrands_stepPicture {n : ℕ} {e : Fin n → TangleEnd κ} {k : Fin n → ι} {a b : Fin n → ℝ}
    {U : Set Space}
    (hk : ∀ i, (S (k i)).tip = e i ∧ (S (k i)).lo ≤ a i ∧ b i ≤ (S (k i)).hi)
    (hin : ∀ i, ∀ y ∈ Icc (a i) (b i), (S (k i)).point y ∈ U)
    (hcover : ∀ s, ∀ y ∈ Icc (S s).lo (S s).hi, (S s).point y ∈ U →
      ∃ i, s = k i ∧ y ∈ Icc (a i) (b i))
    (hsep : ∀ i j, ∀ y ∈ Ioo (a i) (b i), y ∈ Icc (a j) (b j) →
      (S (k i)).point y = (S (k j)).point y → e i = e j) :
    IsStrands ((stepPicture S Q).restrict U) e a b fun i => (S (k i)).point := by
  refine ⟨fun i => (S (k i)).contDiff_point.continuous.continuousOn, fun i y _ => rfl, ?_, ?_⟩
  · refine Subset.antisymm ?_ (iUnion_subset fun i => ?_)
    · rintro _ ⟨d, ⟨hd, hdU⟩, rfl⟩
      obtain ⟨s, y, hy, hz⟩ := (mem_ribbonSet_stepPicture S Q).1 ⟨d, hd, rfl⟩
      change d.framed.proj = _ at hz
      change d.framed.proj ∈ U at hdU
      rw [hz] at hdU
      obtain ⟨i, rfl, hyi⟩ := hcover s y hy hdU
      exact mem_iUnion.2 ⟨i, y, hyi, hz.symm⟩
    · rintro _ ⟨y, hy, rfl⟩
      obtain ⟨d, hd, hde⟩ := (mem_ribbonSet_stepPicture S Q).2
        ⟨k i, y, ⟨(hk i).2.1.trans hy.1, hy.2.trans (hk i).2.2⟩, rfl⟩
      exact ⟨d, ⟨hd, by rw [show d.framed.proj = _ from hde]; exact hin i y hy⟩, hde⟩
  · rintro d ⟨hd, hdU⟩
    obtain ⟨s, t, ht, r, hr, rfl⟩ := (mem_ribbons_stepPicture S Q).1 hd
    refine ⟨⟨?_, ?_⟩, fun i y hy hz => ?_⟩
    · show ((S s).framing : Space) 2 = 0
      simp [StepStrand.framing]
    · show 0 <
        (r • (S s).rate • (S s).slope ((S s).height t) : Space) 0 * ((S s).framing : Space) 1 -
        (r • (S s).rate • (S s).slope ((S s).height t) : Space) 1 * ((S s).framing : Space) 0
      have hw := (S s).width_pos
      have hs := (S s).rate_pos
      cases h : (S s).up <;> simp [StepStrand.slope, StepStrand.framing, h] at hs ⊢ <;>
        nlinarith [mul_pos hr hw]
    · change (S s).point ((S s).height t) = (S (k i)).point y at hz
      have hy' : (S s).height t = y := by simpa using congrArg (fun p : Space => p 1) hz
      obtain ⟨j, rfl, hyj⟩ := hcover s _ ((S s).bijOn_height.mapsTo ht) hdU
      rw [hy'] at hyj hz
      have he := hsep i j y hy hyj hz.symm
      refine ⟨?_, ?_⟩
      · exact (congrArg Prod.fst (hk j).1).trans (congrArg Prod.fst he.symm)
      · have hs := (S (k j)).rate_pos
        rw [show (S (k j)).up = (e i).2 from
          (congrArg Prod.snd (hk j).1).trans (congrArg Prod.snd he.symm)] at hs
        show bif (e i).2 then 0 < (r • (S (k j)).rate • (S (k j)).slope _ : Space) 1 else
          (r • (S (k j)).rate • (S (k j)).slope _ : Space) 1 < 0
        cases h : (e i).2 <;> simp [StepStrand.slope, h] at hs ⊢ <;> nlinarith

/-- A row of strands with no square is a picture of vertical strands. -/
theorem isVertical_stepPicture {s : List (TangleEnd κ)} {k : Fin s.length → ι} {a b : ℝ}
    {U : Set Space} (hrow : IsRow S s.get k a b)
    (hin : ∀ i, ∀ y ∈ Icc a b, (S (k i)).point y ∈ U)
    (hcover : ∀ i, ∀ y ∈ Icc (S i).lo (S i).hi, (S i).point y ∈ U →
      i ∈ range k ∧ y ∈ Icc a b)
    (hQ : ∀ j, ∀ p : Icc (0 : ℝ × ℝ) 1, (Q j).map p ∉ U) :
    IsVertical ((stepPicture S Q).restrict U) s a b := by
  refine ⟨eq_empty_iff_forall_notMem.2 fun c => ?_, fun i => (S (k i)).point,
    isStrands_stepPicture hrow.1 hin (fun i y hy hU => ?_) (fun i j y hy _ he => ?_),
    fun i j hij y hy => hrow.2 i j hij y hy⟩
  · rintro ⟨⟨j, rfl⟩, p, hp⟩
    exact hQ j p hp
  · obtain ⟨⟨j, rfl⟩, hya⟩ := hcover i y hy hU
    exact ⟨j, rfl, hya⟩
  · rw [hrow.eq_of_x_eq (Ioo_subset_Icc_self hy) (congrArg (fun p : Space => p 0) he)]

/-- Above the last event a row of strands is a picture of no slices. -/
theorem isWordPicture_nil_stepPicture {s : List (TangleEnd κ)} {a b : ℝ} (k : Fin s.length → ι)
    (hrow : IsRow S s.get k a b)
    (hall : ∀ i, (S i).lo ≤ b → a ≤ (S i).hi → i ∈ range k)
    (hQ : ∀ j, (Q j).corner 1 + (Q j).height < a ∨ b < (Q j).corner 1) :
    IsWordPicture (stepPicture S Q) [] s a b :=
  isVertical_stepPicture hrow (fun _ _ hy => hy)
    (fun i y hy hU => ⟨hall i (hy.1.trans hU.2) (hU.1.trans hy.2), hU⟩) fun j p hp => by
    obtain ⟨h1, h2⟩ := ((Q j).map_mem p).2.1
    rcases hQ j with h | h <;> [linarith [hp.1]; linarith [hp.2]]

/-- A slab with rows to the left and right of two walls and an elementary tangle between them is
a picture of one slice. -/
theorem isSlice_stepPicture {x : SlicedTangle.Slice κ Coupon} {a b : ℝ} {p q : ℝ → ℝ}
    (hp : ContinuousOn p (Icc a b)) (hq : ContinuousOn q (Icc a b))
    (hpq : ∀ y ∈ Icc a b, p y < q y)
    (kl : Fin x.left.length → ι) (kr : Fin x.right.length → ι)
    (hl : IsRow S x.left.get kl a b) (hr : IsRow S x.right.get kr a b)
    (hlp : ∀ i, ∀ y ∈ Icc a b, (S (kl i)).x y < p y)
    (hrq : ∀ i, ∀ y ∈ Icc a b, q y < (S (kr i)).x y)
    (hmid : ∀ i, i ∉ range kl → i ∉ range kr → ∀ y ∈ Icc (S i).lo (S i).hi, y ∈ Icc a b →
      p y < (S i).x y ∧ (S i).x y < q y)
    (hQ : ∀ j, ∀ z : Icc (0 : ℝ × ℝ) 1, (Q j).map z 1 ∈ Icc a b →
      p ((Q j).map z 1) < (Q j).map z 0 ∧ (Q j).map z 0 < q ((Q j).map z 1))
    (hgen : IsElementary ((stepPicture S Q).restrict
      {z | z 1 ∈ Icc a b ∧ p (z 1) < z 0 ∧ z 0 < q (z 1)}) a b x.gen) :
    IsSlice (stepPicture S Q) x a b := by
  have hcase : ∀ i, ∀ y ∈ Icc (S i).lo (S i).hi, y ∈ Icc a b →
      (i ∈ range kl ∧ (S i).x y < p y) ∨ (i ∈ range kr ∧ q y < (S i).x y) ∨
        p y < (S i).x y ∧ (S i).x y < q y := fun i y hy hab => by
    by_cases h1 : i ∈ range kl
    · obtain ⟨j, rfl⟩ := h1
      exact .inl ⟨mem_range_self j, hlp j y hab⟩
    by_cases h2 : i ∈ range kr
    · obtain ⟨j, rfl⟩ := h2
      exact .inr (.inl ⟨mem_range_self j, hrq j y hab⟩)
    exact .inr (.inr (hmid i h1 h2 y hy hab))
  refine ⟨p, q, hp, hq, hpq, fun z hz hzy => ?_, ?_, hgen, ?_⟩
  · rcases (mem_points_stepPicture S Q).1 hz with ⟨i, y, hy, rfl⟩ | ⟨j, w, rfl⟩
    · simp only [StepStrand.point_apply_zero, StepStrand.point_apply_one] at hzy ⊢
      have := hpq y hzy
      rcases hcase i y hy hzy with ⟨-, h⟩ | ⟨-, h⟩ | ⟨h, h'⟩ <;> constructor <;> intro e <;>
        linarith
    · exact ⟨(hQ j w hzy).1.ne', (hQ j w hzy).2.ne⟩
  · refine isVertical_stepPicture hl (fun i y hy => ⟨hy, hlp i y hy⟩) (fun i y hy hU => ?_)
      fun j w hw => (hw.2.trans (hQ j w hw.1).1).false
    obtain ⟨hab, hU⟩ := hU
    simp only [StepStrand.point_apply_zero, StepStrand.point_apply_one] at hab hU
    have := hpq y hab
    rcases hcase i y hy hab with ⟨h, -⟩ | ⟨-, h⟩ | ⟨h, -⟩
    exacts [⟨h, hab⟩, by linarith, by linarith]
  · refine isVertical_stepPicture hr (fun i y hy => ⟨hy, hrq i y hy⟩) (fun i y hy hU => ?_)
      fun j w hw => (hw.2.trans (hQ j w hw.1).2).false
    obtain ⟨hab, hU⟩ := hU
    simp only [StepStrand.point_apply_zero, StepStrand.point_apply_one] at hab hU
    have := hpq y hab
    rcases hcase i y hy hab with ⟨-, h⟩ | ⟨h, -⟩ | ⟨-, h⟩
    exacts [by linarith, ⟨h, hab⟩, by linarith]

/-- A slab with one crossing between two walls. -/
theorem isSlice_crossing_stepPicture {l r : List (TangleEnd κ)} {x y : TangleEnd κ} {o : Bool}
    {a b m : ℝ} {p q : ℝ → ℝ} (hp : ContinuousOn p (Icc a b)) (hq : ContinuousOn q (Icc a b))
    (kl : Fin l.length → ι) (kr : Fin r.length → ι) (i₀ i₁ : ι)
    (hl : IsRow S l.get kl a b) (hr : IsRow S r.get kr a b)
    (h₀ : (S i₀).tip = x ∧ (S i₀).lo ≤ a ∧ b ≤ (S i₀).hi)
    (h₁ : (S i₁).tip = y ∧ (S i₁).lo ≤ a ∧ b ≤ (S i₁).hi)
    (hlp : ∀ i, ∀ t ∈ Icc a b, (S (kl i)).x t < p t)
    (hrq : ∀ i, ∀ t ∈ Icc a b, q t < (S (kr i)).x t)
    (hmid : ∀ t ∈ Icc a b, p t < (S i₀).x t ∧ (S i₀).x t < q t ∧
      p t < (S i₁).x t ∧ (S i₁).x t < q t)
    (hm : m ∈ Ioo a b) (hlt : ∀ t ∈ Ico a m, (S i₀).x t < (S i₁).x t)
    (hgt : ∀ t ∈ Ioc m b, (S i₁).x t < (S i₀).x t)
    (heq : (S i₀).x m = (S i₁).x m)
    (hdepth : bif o then (S i₁).w m < (S i₀).w m else (S i₀).w m < (S i₁).w m)
    (hall : ∀ i, (S i).lo ≤ b → a ≤ (S i).hi → i ∈ range kl ∨ i ∈ range kr ∨ i = i₀ ∨ i = i₁)
    (hQ : ∀ j, (Q j).corner 1 + (Q j).height < a ∨ b < (Q j).corner 1) :
    IsSlice (stepPicture S Q) ⟨l, .crossing x y o, r⟩ a b := by
  have hQ' : ∀ j, ∀ w : Icc (0 : ℝ × ℝ) 1, (Q j).map w 1 ∉ Icc a b := fun j w h => by
    obtain ⟨h1, h2⟩ := ((Q j).map_mem w).2.1
    rcases hQ j with h' | h' <;> [linarith [h.1]; linarith [h.2]]
  have hpq : ∀ t ∈ Icc a b, p t < q t := fun t ht => (hmid t ht).1.trans (hmid t ht).2.1
  refine isSlice_stepPicture hp hq hpq kl kr hl hr hlp hrq (fun i hil hir t hti hab => ?_)
    (fun j w hw => absurd hw (hQ' j w)) ?_
  · obtain ⟨h, h', h'', h'''⟩ := hmid t hab
    rcases hall i (hti.1.trans hab.2) (hab.1.trans hti.2) with e | e | rfl | rfl
    exacts [absurd e hil, absurd e hir, ⟨h, h'⟩, ⟨h'', h'''⟩]
  refine ⟨eq_empty_iff_forall_notMem.2 fun c => ?_, fun i => (S (![i₀, i₁] i)).point, m, hm,
    isStrands_stepPicture (Fin.forall_fin_two.2 ⟨h₀, h₁⟩)
      (Fin.forall_fin_two.2 ⟨fun t ht => ⟨ht, (hmid t ht).1, (hmid t ht).2.1⟩,
        fun t ht => ⟨ht, (hmid t ht).2.2⟩⟩) (fun i t ht hU => ?_) (fun i j t ht ht' he => ?_),
    fun t ht => hlt t ht, fun t ht => hgt t ht, ?_, hdepth⟩
  · rintro ⟨⟨j, rfl⟩, w, hw⟩
    exact hQ' j w hw.1
  · obtain ⟨hab, hp', hq'⟩ := hU
    simp only [StepStrand.point_apply_zero, StepStrand.point_apply_one] at hab hp' hq'
    rcases hall i (ht.1.trans hab.2) (hab.1.trans ht.2) with ⟨j, rfl⟩ | ⟨j, rfl⟩ | rfl | rfl
    · linarith [hlp j t hab]
    · linarith [hrq j t hab]
    · exact ⟨0, rfl, hab⟩
    · exact ⟨1, rfl, hab⟩
  · rcases eq_or_ne i j with rfl | hne
    · rfl
    exfalso
    have e0 := congrArg (fun z : Space => z 0) he
    have e2 := congrArg (fun z : Space => z 2) he
    fin_cases i <;> fin_cases j <;> simp at hne e0 e2 <;>
      rcases lt_trichotomy t m with hlt' | rfl | hgt' <;>
      first
        | linarith [hlt t ⟨ht.1.le, hlt'⟩]
        | linarith [hgt t ⟨hgt', ht.2.le⟩]
        | (cases o <;> simp at hdepth <;> linarith)
  · show (S i₀).point m 0 = (S i₁).point m 0
    exact heq

/-- A slab with one coupon between two walls. -/
theorem isSlice_coupon_stepPicture {l r s t : List (TangleEnd κ)} {box : Coupon s t} {a b : ℝ}
    {p q : ℝ → ℝ} (hp : ContinuousOn p (Icc a b)) (hq : ContinuousOn q (Icc a b)) (j₀ : ι')
    (kl : Fin l.length → ι) (kr : Fin r.length → ι) (ks : Fin s.length → ι)
    (kt : Fin t.length → ι)
    (hbox : (Q j₀).label = ⟨s, t, box⟩)
    (hab : a < (Q j₀).corner 1 ∧ (Q j₀).corner 1 + (Q j₀).height < b)
    (hl : IsRow S l.get kl a b) (hr : IsRow S r.get kr a b)
    (hs : IsRow S s.get ks a ((Q j₀).corner 1))
    (ht : IsRow S t.get kt ((Q j₀).corner 1 + (Q j₀).height) b)
    (hs' : ∀ i, (S (ks i)).hi = (Q j₀).corner 1 ∧ (S (ks i)).point ((Q j₀).corner 1) =
      (Q j₀).map (CouponLabel.portPoint (⟨s, t, box⟩ : CouponLabel κ Coupon) (.inl i)))
    (ht' : ∀ i, (S (kt i)).lo = (Q j₀).corner 1 + (Q j₀).height ∧
      (S (kt i)).point ((Q j₀).corner 1 + (Q j₀).height) =
        (Q j₀).map (CouponLabel.portPoint (⟨s, t, box⟩ : CouponLabel κ Coupon) (.inr i)))
    (hlp : ∀ i, ∀ y ∈ Icc a b, (S (kl i)).x y < p y)
    (hrq : ∀ i, ∀ y ∈ Icc a b, q y < (S (kr i)).x y)
    (hsm : ∀ i, ∀ y ∈ Icc a ((Q j₀).corner 1),
      p y < (S (ks i)).x y ∧ (S (ks i)).x y < q y)
    (htm : ∀ i, ∀ y ∈ Icc ((Q j₀).corner 1 + (Q j₀).height) b,
      p y < (S (kt i)).x y ∧ (S (kt i)).x y < q y)
    (hwall : ∀ y ∈ Icc ((Q j₀).corner 1) ((Q j₀).corner 1 + (Q j₀).height),
      p y < (Q j₀).corner 0 ∧ (Q j₀).corner 0 + (Q j₀).width < q y)
    (hpq : ∀ y ∈ Icc a b, p y < q y)
    (hall : ∀ i, (S i).lo ≤ b → a ≤ (S i).hi →
      i ∈ range kl ∨ i ∈ range kr ∨ i ∈ range ks ∨ i ∈ range kt)
    (hQ : ∀ j, j ≠ j₀ → (Q j).corner 1 + (Q j).height < a ∨ b < (Q j).corner 1) :
    IsSlice (stepPicture S Q) ⟨l, .coupon box, r⟩ a b := by
  have hh := (Q j₀).height_pos
  obtain ⟨hac, hcb⟩ := hab
  have hQ' : ∀ j, ∀ w : Icc (0 : ℝ × ℝ) 1, (Q j).map w 1 ∈ Icc a b → j = j₀ := fun j w h => by
    by_contra hne
    obtain ⟨h1, h2⟩ := ((Q j).map_mem w).2.1
    rcases hQ j hne with h' | h' <;> [linarith [h.1]; linarith [h.2]]
  have hsq : ∀ w : Icc (0 : ℝ × ℝ) 1, (Q j₀).map w 1 ∈ Icc a b ∧
      p ((Q j₀).map w 1) < (Q j₀).map w 0 ∧ (Q j₀).map w 0 < q ((Q j₀).map w 1) := fun w => by
    obtain ⟨⟨h1, h2⟩, h3, -⟩ := (Q j₀).map_mem w
    obtain ⟨h4, h5⟩ := hwall _ h3
    exact ⟨⟨by linarith [h3.1], by linarith [h3.2]⟩, by linarith, by linarith⟩
  have hpos : ∀ i, i ∉ range kl → i ∉ range kr → ∀ y ∈ Icc (S i).lo (S i).hi, y ∈ Icc a b →
      p y < (S i).x y ∧ (S i).x y < q y := fun i hil hir y hy hyab => by
    rcases hall i (hy.1.trans hyab.2) (hyab.1.trans hy.2) with e | e | ⟨j, rfl⟩ | ⟨j, rfl⟩
    · exact absurd e hil
    · exact absurd e hir
    · exact hsm j y ⟨hyab.1, hy.2.trans_eq (hs' j).1⟩
    · exact htm j y ⟨(ht' j).1 ▸ hy.1, hyab.2⟩
  refine isSlice_stepPicture hp hq hpq kl kr hl hr hlp hrq hpos
    (fun j w hw => (hQ' j w hw) ▸ (hsq _).2) ?_
  set ya : Fin (s.length + t.length) → ℝ :=
    Fin.append (fun _ => a) fun _ => (Q j₀).corner 1 + (Q j₀).height with hya
  set yb : Fin (s.length + t.length) → ℝ :=
    Fin.append (fun _ => (Q j₀).corner 1) fun _ => b with hyb
  have hk : ∀ i, (S (Fin.append ks kt i)).tip = Fin.append s.get t.get i ∧
      (S (Fin.append ks kt i)).lo ≤ ya i ∧ yb i ≤ (S (Fin.append ks kt i)).hi := by
    refine Fin.addCases (fun i => ?_) fun i => ?_
    · simpa [hya, hyb] using hs.1 i
    · simpa [hya, hyb] using ht.1 i
  have hin : ∀ i, ∀ y ∈ Icc (ya i) (yb i),
      y ∈ Icc a b ∧ p y < (S (Fin.append ks kt i)).x y ∧
        (S (Fin.append ks kt i)).x y < q y := by
    refine Fin.addCases (fun i y hy => ?_) fun i y hy => ?_ <;>
      simp only [hya, hyb, Fin.append_left, Fin.append_right] at hy ⊢
    · exact ⟨⟨hy.1, by linarith [hy.2]⟩, hsm i y hy⟩
    · exact ⟨⟨by linarith [hy.1], hy.2⟩, htm i y hy⟩
  have hsep : ∀ i j, ∀ y ∈ Ioo (ya i) (yb i), y ∈ Icc (ya j) (yb j) →
      (S (Fin.append ks kt i)).point y = (S (Fin.append ks kt j)).point y →
        Fin.append s.get t.get i = Fin.append s.get t.get j := by
    intro i j
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;>
      refine Fin.addCases (fun j => ?_) (fun j => ?_) j <;>
      intro y hy hy' he <;>
      simp only [hya, hyb, Fin.append_left, Fin.append_right] at hy hy' he ⊢
    · rw [hs.eq_of_x_eq (Ioo_subset_Icc_self hy) (congrArg (fun z : Space => z 0) he)]
    · linarith [hy.2, hy'.1]
    · linarith [hy.1, hy'.2]
    · rw [ht.eq_of_x_eq (Ioo_subset_Icc_self hy) (congrArg (fun z : Space => z 0) he)]
  refine ⟨(Q j₀).corner, (Q j₀).width, (Q j₀).height,
    fun i => (S (Fin.append ks kt i)).point, (Q j₀).width_pos, hh, hac, hcb, ?_,
    isStrands_stepPicture hk (fun i y hy => hin i y hy) (fun i y hy hU => ?_) hsep,
    fun i => ?_, fun i => ?_, fun i i' hii y hy => ?_, fun i i' hii y hy => ?_⟩
  · refine eq_singleton_iff_unique_mem.2
      ⟨⟨⟨j₀, Prod.ext rfl hbox⟩, ⟨0, by simp⟩, hsq _⟩, ?_⟩
    rintro _ ⟨⟨j, rfl⟩, w, hw⟩
    obtain rfl := hQ' j w hw.1
    exact Prod.ext rfl hbox
  · obtain ⟨hyab, hp', hq'⟩ := hU
    simp only [StepStrand.point_apply_zero, StepStrand.point_apply_one] at hyab hp' hq'
    rcases hall i (hy.1.trans hyab.2) (hyab.1.trans hy.2) with
      ⟨j, rfl⟩ | ⟨j, rfl⟩ | ⟨j, rfl⟩ | ⟨j, rfl⟩
    · linarith [hlp j y hyab]
    · linarith [hrq j y hyab]
    · exact ⟨Fin.castAdd _ j, by simp,
        by simpa [hya, hyb] using And.intro hyab.1 (hy.2.trans_eq (hs' j).1)⟩
    · exact ⟨Fin.natAdd _ j, by simp,
        by simpa [hya, hyb] using And.intro ((ht' j).1.ge.trans hy.1) hyab.2⟩
  · simp only [Fin.append_left]
    exact (hs' i).2
  · simp only [Fin.append_right]
    exact (ht' i).2
  · simpa using hs.2 i i' hii y hy
  · simpa using ht.2 i i' hii y hy

/-- The parameters of a strand over an interval of heights inside its own. -/
lemma StepStrand.exists_params (S : StepStrand κ) {a b : ℝ} (hab : a < b) (ha : S.lo ≤ a)
    (hb : b ≤ S.hi) : ∃ u v, u < v ∧ Icc u v ⊆ Icc 0 1 ∧
      ∀ t ∈ Icc (0 : ℝ) 1, S.height t ∈ Icc a b ↔ t ∈ Icc u v := by
  obtain ⟨ta, hta, rfl⟩ := S.bijOn_height.surjOn ⟨ha, hab.le.trans hb⟩
  obtain ⟨tb, htb, rfl⟩ := S.bijOn_height.surjOn ⟨ha.trans hab.le, hb⟩
  have hr := S.rate_pos
  simp only [S.height_eq, mem_Icc] at hab ⊢
  cases h : S.up <;> simp only [h, cond_true, cond_false] at hr hab ⊢
  · have hlt : tb < ta := by nlinarith
    refine ⟨tb, ta, hlt, Icc_subset_Icc htb.1 hta.2, fun t _ => ?_⟩
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> nlinarith
  · have hlt : ta < tb := by nlinarith
    refine ⟨ta, tb, hlt, Icc_subset_Icc hta.1 htb.2, fun t _ => ?_⟩
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> nlinarith

/-- A picture of finitely many step strands that are apart, cut by two levels none of which touches
a strand from outside, is a picture of arcs. -/
theorem isOfArcs_restrict_stepPicture [Finite ι] {a b : ℝ} (hab : a < b)
    (hcut : ∀ i, (S i).lo ≤ b → a ≤ (S i).hi → (S i).lo < b ∧ a < (S i).hi)
    (hne : ∀ i j, i ≠ j → ∀ y, y ∈ Icc (S i).lo (S i).hi → y ∈ Icc (S j).lo (S j).hi →
      (S i).point y ≠ (S j).point y) :
    ((stepPicture S Q).restrict {z | z 1 ∈ Icc a b}).IsOfArcs := by
  classical
  let ι₀ := {i : ι // (S i).lo < b ∧ a < (S i).hi}
  have hpar : ∀ i : ι₀, ∃ u v, u < v ∧ Icc u v ⊆ Icc 0 1 ∧ ∀ t ∈ Icc (0 : ℝ) 1,
      (S i.1).height t ∈ Icc (max a (S i.1).lo) (min b (S i.1).hi) ↔ t ∈ Icc u v := fun i =>
    (S i.1).exists_params
      (max_lt (lt_min hab i.2.2) (lt_min i.2.1 (S i.1).lo_lt_hi)) (le_max_right _ _)
      (min_le_right _ _)
  choose u v huv hsub hiff using hpar
  let h : ι₀ → ℝ → ℝ := fun i s => u i + s * (v i - u i)
  have hmem : ∀ i, ∀ s ∈ Icc (0 : ℝ) 1, h i s ∈ Icc (u i) (v i) := fun i s hs => by
    have := huv i
    constructor <;> nlinarith [hs.1, hs.2]
  have hvel : ∀ i, ∀ s ∈ Icc (0 : ℝ) 1,
      (mfderivWithin 𝓘(ℝ) (𝓡 3) (fun x => ((S i.1).band (h i x)).proj) (Icc 0 1) s (1 : ℝ) :
        Space) = (v i - u i) • (S i.1).rate • (S i.1).slope ((S i.1).height (h i s)) :=
    fun i s hs => RibbonExamples.velocityWithin_eq _
      (((S i.1).hasDerivAt_band (h i s)).scomp s
        ((((hasDerivAt_id' s).mul_const (v i - u i)).const_add (u i)).congr_deriv (one_mul _))) hs
  refine RibbonPicture.isOfArcs_of_finite (b := fun i => (S i.1).band ∘ h i)
    (x := fun i : ι₀ => (S i.1).colour)
    (fun i => ((S i.1).contMDiff_band.comp
      (contDiff_const.add (contDiff_id.mul contDiff_const)).contMDiff).contMDiffOn) ?_ ?_
  · intro i j s hs t ht e
    have e' : (S i.1).point ((S i.1).height (h i s)) = (S j.1).point ((S j.1).height (h j t)) := e
    have hy : (S i.1).height (h i s) = (S j.1).height (h j t) :=
      congrArg (fun p : Space => p 1) e'
    rw [← hy] at e'
    obtain rfl : i = j := by
      by_contra hij
      exact hne i.1 j.1 (fun hh => hij (Subtype.ext hh)) _
        ((S i.1).bijOn_height.mapsTo (hsub i (hmem i s hs)))
        (hy ▸ (S j.1).bijOn_height.mapsTo (hsub j (hmem j t ht))) e'
    exact congrArg (S i.1).band
      ((S i.1).bijOn_height.injOn (hsub i (hmem i s hs)) (hsub i (hmem i t ht)) hy)
  have key : ∀ i, ∀ s ∈ Icc (0 : ℝ) 1, ∀ r : ℝ,
      ((((S i.1).band ∘ h i) s, ⟨(((S i.1).band ∘ h i) s).proj,
          r • (mfderivWithin 𝓘(ℝ) (𝓡 3) (fun x => (((S i.1).band ∘ h i) x).proj) (Icc 0 1) s
            (1 : ℝ) : Space)⟩, (S i.1).colour) : RibbonPoint κ (𝓡 3) Space) =
        ((S i.1).band (h i s), RibbonExamples.framedPoint ((S i.1).point ((S i.1).height (h i s)))
          ((r * (v i - u i)) • (S i.1).rate • (S i.1).slope ((S i.1).height (h i s))),
          (S i.1).colour) := fun i s hs r => by
    refine Prod.ext rfl (Prod.ext (Bundle.TotalSpace.ext rfl (heq_of_eq ?_)) rfl)
    exact (congrArg (r • ·) (hvel i s hs)).trans (smul_smul r (v i - u i) _)
  ext d
  simp only [mem_iUnion]
  constructor
  · rintro ⟨hd, hz⟩
    obtain ⟨i, t, ht, r, hr, rfl⟩ := (mem_ribbons_stepPicture S Q).1 hd
    have hy : (S i).height t ∈ Icc a b := hz
    have hi := (S i).bijOn_height.mapsTo ht
    obtain ⟨h1, h2⟩ := hcut i (hi.1.trans hy.2) (hy.1.trans hi.2)
    have htuv := (hiff ⟨i, h1, h2⟩ t ht).1 ⟨max_le hy.1 hi.1, le_min hy.2 hi.2⟩
    have hpos : 0 < v ⟨i, h1, h2⟩ - u ⟨i, h1, h2⟩ := sub_pos.2 (huv _)
    have hs : (t - u ⟨i, h1, h2⟩) / (v ⟨i, h1, h2⟩ - u ⟨i, h1, h2⟩) ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (sub_nonneg.2 htuv.1) hpos.le, (div_le_one hpos).2 (by linarith [htuv.2])⟩
    refine ⟨⟨i, h1, h2⟩, _, hs, r / (v ⟨i, h1, h2⟩ - u ⟨i, h1, h2⟩), div_pos hr hpos, ?_⟩
    have ht' : h ⟨i, h1, h2⟩ ((t - u ⟨i, h1, h2⟩) / (v ⟨i, h1, h2⟩ - u ⟨i, h1, h2⟩)) = t := by
      simp only [h, div_mul_cancel₀ _ hpos.ne']
      ring
    refine Eq.trans ?_ (key _ _ hs _).symm
    rw [ht', div_mul_cancel₀ _ hpos.ne']
  · rintro ⟨i, s, hs, r, hr, rfl⟩
    erw [key i s hs r]
    have hm := (hiff i _ (hsub i (hmem i s hs))).2 (hmem i s hs)
    exact ⟨(mem_ribbons_stepPicture S Q).2 ⟨i.1, _, hsub i (hmem i s hs), r * (v i - u i),
      mul_pos hr (sub_pos.2 (huv i)), rfl⟩, (le_max_left _ _).trans hm.1,
      hm.2.trans (min_le_left _ _)⟩

variable (S Q)

/-- A picture that shows the slices between the heights `-1` and `1` gives a drawing, when its
points at these heights keep away from the four sides of the cube. -/
theorem isDrawing_restrict {s t : List (TangleEnd κ)} {d : SlicedTangle κ Coupon s t}
    {P : SpacePicture κ Coupon}
    (hbox : ∀ z ∈ (P.restrict {z | z 1 ∈ Icc (-1 : ℝ) 1}).points,
      |z 0| < 1 ∧ |z 1| ≤ 1 ∧ |z 2| < 1)
    (hword : IsWordPicture P d.slices s (-1) 1)
    (harcs : (P.restrict {z | z 1 ∈ Icc (-1 : ℝ) 1}).IsOfArcs) :
    IsDrawing (P.restrict {z | z 1 ∈ Icc (-1 : ℝ) 1}) d := by
  refine ⟨hbox, ?_, harcs⟩
  suffices key : ∀ (w : List (SlicedTangle.Slice κ Coupon)) (s' : List (TangleEnd κ)) (a b : ℝ),
      -1 ≤ a → b ≤ 1 → IsWordPicture P w s' a b →
        IsWordPicture (P.restrict {z | z 1 ∈ Icc (-1 : ℝ) 1}) w s' a b from
    key _ _ _ _ le_rfl le_rfl hword
  intro w
  induction w with
  | nil =>
    intro s' a b ha hb h
    show IsVertical _ _ _ _
    rw [RibbonPicture.restrict_restrict P (U := {z : Space | z 1 ∈ Icc (-1 : ℝ) 1})
      fun z hz => ⟨ha.trans hz.1, hz.2.trans hb⟩]
    exact h
  | cons x w ih =>
    rintro s' a b ha hb ⟨c, hc, hx, hw⟩
    refine ⟨c, hc, ?_, ih _ c b (ha.trans hc.1.le) hb hw⟩
    obtain ⟨p, q, hp, hq, hpq, hz, hl, hm, hr⟩ := hx
    have hsub : ∀ z : Space, z 1 ∈ Icc a c → z 1 ∈ Icc (-1 : ℝ) 1 := fun z hz =>
      ⟨ha.trans hz.1, hz.2.trans (hc.2.le.trans hb)⟩
    refine ⟨p, q, hp, hq, hpq,
      fun z hz' => hz z (RibbonPicture.points_restrict_subset P _ hz'), ?_, ?_, ?_⟩ <;>
      rw [RibbonPicture.restrict_restrict P (U := {z : Space | z 1 ∈ Icc (-1 : ℝ) 1})
        fun z hz => hsub z hz.1]
    exacts [hl, hm, hr]

end Canon.Skein

end
