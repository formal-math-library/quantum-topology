import Canon.Other.Proofs.Lemmas.Skein.RibbonLevel.DrawnFamily
import Canon.Other.Proofs.Lemmas.Skein.RibbonLevel.DrawnRuns

/-!
# The runs in a slab of strands

When a slab of heights holds strands of a family at a time, they are the runs of its curves that
reach into the slab, and no run turns at the levels of the slab. When slabs hold strands as a word
of slices demands, the cuts between runs are finitely many.

## Main definitions

* `Canon.Skein.RibbonLevel.Strands.Family.IsSlabLayer`: the strands in a slab of heights.

## Main statements

* `Canon.Skein.RibbonLevel.Strands.Family.IsDrawnWord.finite_isCut`
* `Canon.Skein.RibbonLevel.Strands.Family.IsSlabLayer.exists_strand`,
  `Canon.Skein.RibbonLevel.Strands.Family.IsSlabLayer.ne_boundary`
-/

noncomputable section

open Set Filter Topology Function

namespace Canon.Skein.RibbonLevel.Strands.Family

universe u v

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
  {K : Strands κ Coupon} (F : K.Family) (s : ℝ)

/-- The strands are the curves in the slab, apart but where two begin or end together or at a
coupon inside it, and the coupons there are at ends of strands or off them. -/
structure IsSlabLayer {ι : Type*} (a b : ℝ) (e : ι → TangleEnd κ) (lo hi : ι → ℝ)
    (γ : ι → ℝ → Point) : Prop extends F.IsLayer s {z | z 1 ∈ Icc a b} e lo hi γ where
  le_lo : ∀ i, a ≤ lo i
  lo_lt : ∀ i, lo i < hi i
  hi_le : ∀ i, hi i ≤ b
  apart : ∀ i j, ∀ y ∈ Icc (lo i) (hi i), y ∈ Icc (lo j) (hi j) → γ i y = γ j y → i = j ∨
    y ∈ Ioo a b ∧ (y = lo i ∧ y = lo j ∨ y = hi i ∧ y = hi j ∨ ∃ c, γ i y = F.coupon c s)
  coupon : ∀ c, F.coupon c s 1 ∈ Icc a b →
    F.coupon c s 1 ∈ Ioo a b ∧ ∀ i, ∀ y ∈ Ioo (lo i) (hi i), γ i y ≠ F.coupon c s

variable {F s}

/-- At an end of an arc the curve is at a coupon or at the bottom or the top. -/
theorem IsRibbon.endParam_cases (hR : F.IsRibbon s) (i : Fin K.numEdges) {t : ℝ}
    (ht : t = 0 ∨ t = 1) : (∃ c, (F.edge i (s, t)).1 = F.coupon c s) ∨
      (F.edge i (s, t)).1 1 = -1 ∨ (F.edge i (s, t)).1 1 = 1 := by
  have key : ∀ a, (∃ c, (F.stopData s a).1 = F.coupon c s) ∨ (F.stopData s a).1 1 = -1 ∨
      (F.stopData s a).1 1 = 1 := by
    rintro (p | j | j)
    exacts [.inl ⟨_, rfl⟩, .inr (.inl (by simp [stopData])), .inr (.inr (by simp [stopData]))]
  rcases ht with rfl | rfl
  · rw [hR.edge_zero]; exact key _
  · rw [hR.edge_one]; exact key _

/-- The heights of the curves are those of the slab from bottom to top. -/
theorem IsRibbon.height_mem (hR : F.IsRibbon s) (e : K.Curve) {t : ℝ}
    (ht : e.isRight → t ∈ Icc (0 : ℝ) 1) : (F.curve e s t).1 1 ∈ Icc (-1 : ℝ) 1 := by
  rcases e with i | i
  · exact Ioo_subset_Icc_self (hR.loop_mem i t)
  · by_cases h : t = 0 ∨ t = 1
    · rcases hR.endParam_cases i h with ⟨c, hc⟩ | hc | hc
      · exact (show (F.edge i (s, t)).1 1 ∈ Icc (-1 : ℝ) 1 from
          hc ▸ Ioo_subset_Icc_self (hR.coupon_mem c))
      all_goals exact (show (F.edge i (s, t)).1 1 ∈ Icc (-1 : ℝ) 1 by rw [hc]; norm_num)
    · simp only [not_or] at h
      exact Ioo_subset_Icc_self (hR.edge_mem i t ⟨(ht rfl).1.lt_of_ne (Ne.symm h.1),
        (ht rfl).2.lt_of_ne h.2⟩)

/-- A point of the curves away from their ends is one of a single parameter. -/
theorem IsRibbon.eq_of_curve_eq (hR : F.IsRibbon s) {e e' : K.Curve} {t t' : ℝ}
    (ht : e.isRight → t ∈ Ioo (0 : ℝ) 1) (ht' : e'.isRight → t' ∈ Icc (0 : ℝ) 1)
    (h : (F.curve e s t).1 = (F.curve e' s t').1) :
    e = e' ∧ ∃ m : ℤ, (e.isRight → m = 0) ∧ t' = t + m := by
  have rep : ∀ (e : K.Curve) (t : ℝ), (e.isRight → t ∈ Icc (0 : ℝ) 1) →
      ∃ m : ℤ, (e.isRight → m = 0) ∧ t + m ∈ paramSet e := fun e t ht => by
    rcases e with i | i
    · exact ⟨-⌊t⌋, by simp, by simpa [paramSet, ← sub_eq_add_neg] using Int.fract_lt_one t⟩
    · exact ⟨0, fun _ => rfl, by simpa [paramSet] using ht rfl⟩
  obtain ⟨m, hm, hmem⟩ := rep e t fun he => Ioo_subset_Icc_self (ht he)
  obtain ⟨m', hm', hmem'⟩ := rep e' t' ht'
  rw [← F.curve_add_intCast hm s t, ← F.curve_add_intCast hm' s t'] at h
  rcases hR.embedded e e' _ hmem _ hmem' h with ⟨rfl, he⟩ | ⟨h01, -, -, -, hr, -⟩
  · exact ⟨rfl, m - m', fun he' => by simp [hm he', hm' he'], by push_cast; linarith⟩
  · have := ht hr
    rw [hm hr, Int.cast_zero, add_zero] at h01
    rcases h01 with rfl | rfl <;> simp at this

/-- The colour and direction along an inner height of a strand at any parameter. -/
theorem IsLayer.along' {ι : Type*} {U : Set Point} {e : ι → TangleEnd κ} {lo hi : ι → ℝ}
    {γ : ι → ℝ → Point} (h : F.IsLayer s U e lo hi γ) (i : ι) {y : ℝ} (hy : y ∈ Ioo (lo i) (hi i))
    {q : K.Curve} {t : ℝ} (ht : q.isRight → t ∈ Icc (0 : ℝ) 1)
    (he : (F.curve q s t).1 = γ i y) :
    Sum.elim K.loopColour K.edgeColour q = (e i).1 ∧
      bif (e i).2 then 0 < F.velocity q s t 1 else F.velocity q s t 1 < 0 := by
  obtain ⟨m, hm, hI⟩ : ∃ m : ℤ, (q.isRight → m = 0) ∧ t + m ∈ Icc (0 : ℝ) 1 := by
    rcases q with j | j
    · exact ⟨-⌊t⌋, by simp, by simp [← sub_eq_add_neg, Int.self_sub_floor, Int.fract_nonneg,
        (Int.fract_lt_one t).le]⟩
    · exact ⟨0, fun _ => rfl, by simpa using ht rfl⟩
  rw [← F.curve_add_intCast hm] at he
  rw [← F.velocity_add_intCast hm]
  exact h.along i y hy q _ hI he

/-- The velocity along an inner height of a strand is not level. -/
theorem IsLayer.velocity_ne_zero {ι : Type*} {U : Set Point} {e : ι → TangleEnd κ}
    {lo hi : ι → ℝ} {γ : ι → ℝ → Point} (h : F.IsLayer s U e lo hi γ) {i : ι} {y : ℝ}
    (hy : y ∈ Ioo (lo i) (hi i)) {q : K.Curve} {t : ℝ} (ht : q.isRight → t ∈ Icc (0 : ℝ) 1)
    (he : (F.curve q s t).1 = γ i y) : F.velocity q s t 1 ≠ 0 := fun h0 => by
  have := (h.along' i hy ht he).2
  cases hb : (e i).2 <;> simp [hb, h0] at this

/-- The points in the region where the curves are level are finitely many. -/
theorem IsLayer.finite_flat {ι : Type*} [Finite ι] {U : Set Point} {e : ι → TangleEnd κ}
    {lo hi : ι → ℝ} {γ : ι → ℝ → Point} (h : F.IsLayer s U e lo hi γ) :
    {z ∈ U | ∃ q, ∃ t ∈ Icc (0 : ℝ) 1,
      (F.curve q s t).1 = z ∧ F.velocity q s t 1 = 0}.Finite := by
  refine ((finite_range fun i => γ i (lo i)).union (finite_range fun i => γ i (hi i))).subset ?_
  rintro _ ⟨hU, q, t, ht, rfl, h0⟩
  obtain ⟨i, y, hy, he⟩ := h.cover q t ht hU
  rcases hy.1.eq_or_lt with rfl | h₁
  · exact .inl ⟨i, he.symm⟩
  rcases hy.2.eq_or_lt with rfl | h₂
  · exact .inr ⟨i, he.symm⟩
  exact absurd h0 (h.velocity_ne_zero ⟨h₁, h₂⟩ (fun _ => ht) he)

/-- A slab of a slice holds finitely many level points. -/
theorem IsDrawnSlice.finite_flat {x : SlicedTangle.Slice κ Coupon} {a b : ℝ}
    (h : F.IsDrawnSlice s x a b) :
    {z : Point | z 1 ∈ Icc a b ∧ ∃ q, ∃ t ∈ Icc (0 : ℝ) 1,
      (F.curve q s t).1 = z ∧ F.velocity q s t 1 = 0}.Finite := by
  obtain ⟨p, q, -, -, hpq, hwall, -, -, ⟨γA, hA, -⟩, hM, ⟨γB, hB, -⟩⟩ := h
  have hmid : {z ∈ {z : Point | z 1 ∈ Icc a b ∧ p (z 1) < z 0 ∧ z 0 < q (z 1)} |
      ∃ q, ∃ t ∈ Icc (0 : ℝ) 1, (F.curve q s t).1 = z ∧ F.velocity q s t 1 = 0}.Finite := by
    obtain ⟨l, g, r⟩ := x
    cases g with
    | crossing u v o => obtain ⟨γ, m, -, hl, -⟩ := hM; exact hl.finite_flat
    | cup u => obtain ⟨γ, m, -, hl, -⟩ := hM; exact hl.finite_flat
    | cap u => obtain ⟨γ, m, -, hl, -⟩ := hM; exact hl.finite_flat
    | coupon box => obtain ⟨c, γ, -, -, -, hl, -⟩ := hM; exact hl.finite_flat
  refine ((hA.finite_flat.union hmid).union hB.finite_flat).subset ?_
  rintro _ ⟨hy, e, t, ht, rfl, h0⟩
  obtain ⟨h₁, h₂⟩ := hwall e t ht hy
  rcases h₁.lt_or_gt with h | h
  · exact .inl (.inl ⟨⟨hy, h⟩, e, t, ht, rfl, h0⟩)
  rcases h₂.lt_or_gt with h' | h'
  · exact .inl (.inr ⟨⟨hy, h, h'⟩, e, t, ht, rfl, h0⟩)
  · exact .inr ⟨⟨hy, h'⟩, e, t, ht, rfl, h0⟩

/-- A word holds finitely many level points. -/
theorem IsDrawnWord.finite_flat : ∀ {w : List (SlicedTangle.Slice κ Coupon)}
    {l : List (TangleEnd κ)} {a b : ℝ}, F.IsDrawnWord s w l a b →
    {z : Point | z 1 ∈ Icc a b ∧ ∃ q, ∃ t ∈ Icc (0 : ℝ) 1,
      (F.curve q s t).1 = z ∧ F.velocity q s t 1 = 0}.Finite
  | [], _, _, _, ⟨⟨γ, hγ, _⟩, _⟩ => hγ.finite_flat.subset fun z hz => ⟨hz.1, hz.2⟩
  | _ :: _, _, a, b, ⟨c, _, hx, hw⟩ =>
    (hx.finite_flat.union hw.finite_flat).subset fun z hz => by
      rcases le_total (z 1) c with h | h
      exacts [.inl ⟨⟨hz.1.1, h⟩, hz.2⟩, .inr ⟨⟨h, hz.1.2⟩, hz.2⟩]

/-- The cuts of a family that shows a word are finitely many. -/
theorem IsDrawnWord.finite_isCut (hR : F.IsRibbon s) {w : List (SlicedTangle.Slice κ Coupon)}
    {l : List (TangleEnd κ)} (h : F.IsDrawnWord s w l (-1) 1) :
    {z : K.Curve × ℝ | z.2 ∈ paramSet z.1 ∧ F.IsCut s z.1 z.2}.Finite := by
  have hsub : ∀ z : K.Curve × ℝ, z.2 ∈ paramSet z.1 → z.2 ∈ Icc (0 : ℝ) 1 := fun ⟨e, t⟩ ht => by
    rcases e with i | i
    exacts [Ico_subset_Icc_self ht, ht]
  refine ((h.finite_flat.biUnion (t := fun P =>
      {z : K.Curve × ℝ | z.2 ∈ paramSet z.1 ∧ (z.1.isRight → z.2 ∈ Ioo (0 : ℝ) 1) ∧
        (F.curve z.1 s z.2).1 = P}) fun P _ => Set.Subsingleton.finite ?_).union
    ((finite_univ (α := K.Curve)).prod (toFinite ({0, 1} : Set ℝ)))).subset ?_
  · rintro ⟨e, t⟩ ⟨hp, hi, rfl⟩ ⟨e', t'⟩ ⟨hp', hi', he⟩
    rcases hR.embedded e' e t' hp' t hp he with ⟨rfl, rfl⟩ | ⟨h01, -, -, -, hr, -⟩
    · rfl
    · have := hi' hr
      rcases h01 with h01 | h01 <;> simp [h01] at this
  rintro ⟨e, t⟩ ⟨hp, hc⟩
  by_cases hend : t = 0 ∨ t = 1
  · exact .inr ⟨trivial, hend⟩
  simp only [not_or] at hend
  have hI := hsub (e, t) hp
  have hi : e.isRight → t ∈ Ioo (0 : ℝ) 1 := fun _ =>
    ⟨hI.1.lt_of_ne (Ne.symm hend.1), hI.2.lt_of_ne hend.2⟩
  exact .inl (mem_iUnion₂.2 ⟨(F.curve e s t).1, ⟨hR.height_mem e fun _ => hI, e, t, hI, rfl,
    hc.velocity_eq_zero fun _ => hend⟩, hp, hi, rfl⟩)

section Layer

variable {ι : Type*} {a b : ℝ} {e : ι → TangleEnd κ} {lo hi : ι → ℝ} {γ : ι → ℝ → Point}
  (h : F.IsSlabLayer s a b e lo hi γ) (hR : F.IsRibbon s) (hab : a < b) (ha : -1 ≤ a) (hb : b ≤ 1)
include h hR ha hb

/-- No curve stops at an inner height of a strand. -/
theorem IsSlabLayer.not_endParam {i : ι} {y : ℝ} (hy : y ∈ Ioo (lo i) (hi i)) {k : Fin K.numEdges}
    {t : ℝ} (ht : t = 0 ∨ t = 1) : (F.edge k (s, t)).1 ≠ γ i y := fun he => by
  have hy1 := h.height i y (Ioo_subset_Icc_self hy)
  have h₁ := h.le_lo i
  have h₂ := h.hi_le i
  rcases hR.endParam_cases k ht with ⟨c, hc⟩ | hc | hc
  · rw [he] at hc
    exact (h.coupon c (by rw [← hc, hy1]; constructor <;> linarith [hy.1, hy.2])).2 i y hy hc
  all_goals
    rw [he, hy1] at hc
    linarith [hy.1, hy.2]

/-- A run through an inner height of a strand goes on there. -/
theorem IsSlabLayer.mem_Ioo_run (p : F.Run s) {i : ι} {y : ℝ} (hy : y ∈ Ioo (lo i) (hi i))
    (hp : y ∈ Icc p.lo p.hi) (he : p.place y = γ i y) : y ∈ Ioo p.lo p.hi := by
  obtain ⟨t, ht, hty, hpl⟩ := p.exists_param hp
  rw [hpl] at he
  rw [← hty, p.path_mem_Ioo ht]
  by_contra hend
  have hcut : F.IsCut s p.curve t := by
    rcases ht.1.eq_or_lt with e | h₁
    · exact e ▸ p.isCut_start
    rcases ht.2.eq_or_lt with e | h₂
    · exact e ▸ p.isCut_stop
    exact absurd ⟨h₁, h₂⟩ hend
  refine h.velocity_ne_zero hy hcut.mem_Icc he (hcut.velocity_eq_zero fun hr => ?_)
  obtain ⟨k, hk⟩ : ∃ k, p.curve = .inr k := by
    rcases hc : p.curve with k | k
    · simp [hc] at hr
    · exact ⟨k, rfl⟩
  rw [Run.path, hk] at he
  exact ⟨fun h0 => h.not_endParam hR ha hb hy (.inl h0) he,
    fun h1 => h.not_endParam hR ha hb hy (.inr h1) he⟩

variable [Finite ι]
include hab

/-- A run that reaches into the slab is one strand there. -/
theorem IsSlabLayer.exists_index (p : F.Run s) (hlo : p.lo < b) (hhi : a < p.hi) :
    ∃ i, max p.lo a = lo i ∧ min p.hi b = hi i ∧
      ∀ y ∈ Icc (lo i) (hi i), p.place y = γ i y := by
  set α := max p.lo a
  set β := min p.hi b
  have hαβ : α < β := max_lt (lt_min p.lo_lt_hi hlo) (lt_min hhi hab)
  have hIp : Icc α β ⊆ Icc p.lo p.hi := Icc_subset_Icc (le_max_left _ _) (min_le_left _ _)
  have hoff : ∀ y ∈ Ioo α β, ∀ c, p.place y ≠ F.coupon c s := fun y hy c hc => by
    obtain ⟨t, ht, hty, hpl⟩ := p.exists_param (hIp (Ioo_subset_Icc_self hy))
    have hI : t ∈ Ioo p.start p.stop := (p.path_mem_Ioo ht).1 (by
      rw [hty]; exact ⟨(le_max_left _ _).trans_lt hy.1, hy.2.trans_le (min_le_left _ _)⟩)
    rw [hpl, Run.path] at hc
    have hdom := @Run.subset_domain _ _ _ _ _ p
    rcases hk : p.curve with k | k <;> rw [hk] at hc hdom
    · exact hR.loop_ne_coupon k t c hc
    · exact hR.edge_ne_coupon k t ⟨(hdom rfl (left_mem_Icc.2 p.start_lt_stop.le)).1.trans_lt hI.1,
        hI.2.trans_le (hdom rfl (right_mem_Icc.2 p.start_lt_stop.le)).2⟩ c hc
  set S : ι → Set ℝ := fun i => {y ∈ Icc α β ∩ Icc (lo i) (hi i) | p.place y = γ i y}
  have hclosed : ∀ i, IsClosed (S i) := fun i => by
    have := ((p.continuousOn_place.mono (inter_subset_left.trans hIp)).prodMk
      ((h.continuousOn i).mono inter_subset_right)).preimage_isClosed_of_isClosed
        (t := {z : Point × Point | z.1 = z.2}) (isClosed_Icc.inter isClosed_Icc)
        (isClosed_eq continuous_fst continuous_snd)
    exact this
  have hcov : Icc α β ⊆ ⋃ i, S i := by
    rw [← closure_Ioo hαβ.ne]
    refine (isClosed_iUnion_of_finite hclosed).closure_subset_iff.2 fun y hy => ?_
    have hyp := hIp (Ioo_subset_Icc_self hy)
    obtain ⟨t, ht, hty, hpl⟩ := p.exists_param hyp
    obtain ⟨m, hm, hI⟩ : ∃ m : ℤ, (p.curve.isRight → m = 0) ∧ t + m ∈ Icc (0 : ℝ) 1 := by
      have hdom := @Run.subset_domain _ _ _ _ _ p
      rcases hk : p.curve with j | j <;> rw [hk] at hdom
      · exact ⟨-⌊t⌋, by simp, by simp [← sub_eq_add_neg, Int.self_sub_floor, Int.fract_nonneg,
          (Int.fract_lt_one t).le]⟩
      · exact ⟨0, fun _ => rfl, by simpa using hdom rfl ht⟩
    have hpt : (F.curve p.curve s (t + m)).1 = p.place y := by
      rw [hpl, F.curve_add_intCast hm]; rfl
    have hU : (F.curve p.curve s (t + m)).1 ∈ {z : Point | z 1 ∈ Icc a b} := by
      show (F.curve p.curve s (t + m)).1 1 ∈ Icc a b
      rw [hpt, p.place_one hyp]
      exact ⟨(le_max_right _ _).trans hy.1.le, hy.2.le.trans (min_le_right _ _)⟩
    obtain ⟨i, y', hy', he⟩ := h.cover _ _ hI hU
    rw [hpt] at he
    obtain rfl : y = y' := by rw [← p.place_one hyp, he, h.height i y' hy']
    exact mem_iUnion.2 ⟨i, ⟨Ioo_subset_Icc_self hy, hy'⟩, he⟩
  have hinner : ∀ i, ∀ y ∈ S i, y ∈ Ioo α β → y ∈ Ioo (lo i) (hi i) := by
    intro i y hy hyo
    have side : ∀ {T : Set ℝ}, y ∈ closure T → T ⊆ Ioo α β →
        ∃ k, y ∈ S k ∧ (S k ∩ T).Nonempty := fun {T} hT hsub => by
      have hT' : T ⊆ ⋃ k, S k ∩ T := fun z hz => by
        obtain ⟨k, hk⟩ := mem_iUnion.1 (hcov (Ioo_subset_Icc_self (hsub hz)))
        exact mem_iUnion.2 ⟨k, hk, hz⟩
      have := closure_mono hT' hT
      rw [closure_iUnion_of_finite] at this
      obtain ⟨k, hk⟩ := mem_iUnion.1 this
      exact ⟨k, (hclosed k).closure_subset_iff.2 inter_subset_left hk,
        closure_nonempty_iff.1 ⟨y, hk⟩⟩
    have meet : ∀ k, y ∈ S k → i = k ∨ y = lo i ∧ y = lo k ∨ y = hi i ∧ y = hi k := fun k hk => by
      refine (h.apart i k y hy.1.2 hk.1.2 (hy.2.symm.trans hk.2)).imp id fun e => ?_
      rcases e.2 with e | e | ⟨c, hc⟩
      exacts [.inl e, .inr e, absurd (hy.2.trans hc) (hoff y hyo c)]
    refine ⟨hy.1.2.1.lt_of_ne fun e => ?_, hy.1.2.2.lt_of_ne fun e => ?_⟩
    · obtain ⟨k, hk, z, hz, hzT⟩ := side (T := Ioo α y)
        (by rw [closure_Ioo hyo.1.ne]; exact right_mem_Icc.2 hyo.1.le)
        (Ioo_subset_Ioo_right hyo.2.le)
      rcases meet k hk with rfl | e' | e'
      · linarith [hz.1.2.1, hzT.2]
      · linarith [hz.1.2.1, hzT.2, e'.2]
      · linarith [h.lo_lt i, e'.1]
    · obtain ⟨k, hk, z, hz, hzT⟩ := side (T := Ioo y β)
        (by rw [closure_Ioo hyo.2.ne]; exact left_mem_Icc.2 hyo.2.le)
        (Ioo_subset_Ioo_left hyo.1.le)
      rcases meet k hk with rfl | e' | e'
      · linarith [hz.1.2.2, hzT.1]
      · linarith [h.lo_lt i, e'.1]
      · linarith [hz.1.2.2, hzT.1, e'.2]
  have hone : ∀ i j, ∀ y ∈ S i, y ∈ S j → y ∈ Ioo α β → i = j := fun i j y hy hj hyo => by
    refine (h.apart i j y hy.1.2 hj.1.2 (hy.2.symm.trans hj.2)).resolve_right fun e => ?_
    obtain ⟨h₁, h₂⟩ := hinner i y hy hyo
    rcases e.2 with e | e | ⟨c, hc⟩
    exacts [h₁.ne e.1.symm, h₂.ne e.1, hoff y hyo c (hy.2.trans hc)]
  obtain ⟨y₀, hy₀⟩ : ∃ y, y ∈ Ioo α β := nonempty_Ioo.2 hαβ
  obtain ⟨i, hi₀⟩ := mem_iUnion.1 (hcov (Ioo_subset_Icc_self hy₀))
  have hall : Ioo α β ⊆ S i := by
    by_contra hnot
    obtain ⟨y₁, hy₁, hni⟩ := not_subset.1 hnot
    obtain ⟨k, hk⟩ := mem_iUnion.1 (hcov (Ioo_subset_Icc_self hy₁))
    obtain ⟨z, hzo, hzi, hzk⟩ := isPreconnected_closed_iff.1 isPreconnected_Ioo (S i)
      (⋃ j ∈ ({i}ᶜ : Set ι), S j) (hclosed i)
      ((toFinite _).isClosed_biUnion fun j _ => hclosed j)
      (fun z hz => by
        obtain ⟨j, hj⟩ := mem_iUnion.1 (hcov (Ioo_subset_Icc_self hz))
        rcases eq_or_ne j i with rfl | hne
        exacts [.inl hj, .inr (mem_iUnion₂.2 ⟨j, hne, hj⟩)])
      ⟨y₀, hy₀, hi₀⟩ ⟨y₁, hy₁, mem_iUnion₂.2 ⟨k, fun e => hni (e ▸ hk), hk⟩⟩
    obtain ⟨j, hj, hzj⟩ := mem_iUnion₂.1 hzk
    exact hj (hone i j z hzi hzj hzo).symm
  have hI : Icc α β ⊆ S i := by
    rw [← closure_Ioo hαβ.ne]
    exact (hclosed i).closure_subset_iff.2 hall
  have hα := hI (left_mem_Icc.2 hαβ.le)
  have hβ := hI (right_mem_Icc.2 hαβ.le)
  have e₁ : α = lo i := by
    refine le_antisymm (le_of_not_gt fun hlt => ?_) hα.1.2.1
    have hap : p.lo = α := (max_eq_left (le_of_not_gt fun hp => (h.le_lo i).not_gt
      (by simpa [α, max_eq_right hp.le] using hlt))).symm
    have := h.mem_Ioo_run hR ha hb p (y := α) ⟨hlt, hαβ.trans_le hβ.1.2.2⟩
      (hIp (left_mem_Icc.2 hαβ.le)) hα.2
    exact this.1.ne hap
  have e₂ : β = hi i := by
    refine le_antisymm hβ.1.2.2 (le_of_not_gt fun hlt => ?_)
    have hbp : p.hi = β := (min_eq_left (le_of_not_gt fun hp => (h.hi_le i).not_gt
      (by simpa [β, min_eq_right hp.le] using hlt))).symm
    have := h.mem_Ioo_run hR ha hb p (y := β) ⟨hα.1.2.1.trans_lt hαβ, hlt⟩
      (hIp (right_mem_Icc.2 hαβ.le)) hβ.2
    exact this.2.ne' hbp
  exact ⟨i, e₁, e₂, fun y hy => (hI (show y ∈ Icc α β by rwa [e₁, e₂])).2⟩

variable (hfin : {z : K.Curve × ℝ | z.2 ∈ paramSet z.1 ∧ F.IsCut s z.1 z.2}.Finite)
include hfin

/-- The strands of a slab are the runs that reach into it. -/
theorem IsSlabLayer.exists_strand : ∃ r : ι → Fin (runChart hfin).size, Injective r ∧
    (∀ i, (runChart hfin).strandEnd (r i) = e i ∧ max ((runChart hfin).lo (r i)) a = lo i ∧
      min ((runChart hfin).hi (r i)) b = hi i ∧
      ∀ y ∈ Icc (lo i) (hi i), (runChart hfin).place (r i) y = γ i y) ∧
    ∀ k, (runChart hfin).lo k < b → a < (runChart hfin).hi k → ∃ i, r i = k := by
  have key : ∀ i, ∃ p : F.Run s, p.strandEnd = e i ∧ max p.lo a = lo i ∧ min p.hi b = hi i ∧
      ∀ y ∈ Icc (lo i) (hi i), p.place y = γ i y := by
    intro i
    obtain ⟨y, hy⟩ : ∃ y, y ∈ Ioo (lo i) (hi i) := nonempty_Ioo.2 (h.lo_lt i)
    obtain ⟨-, q, t, ht, he⟩ := h.mem i y (Ioo_subset_Icc_self hy)
    have hv := h.velocity_ne_zero hy (fun _ => ht) he
    have hnc : ¬F.IsCut s q t := fun hc => hv (hc.velocity_eq_zero fun hr => by
      rcases q with k | k
      · simp at hr
      · exact ⟨fun h0 => h.not_endParam hR ha hb hy (.inl h0) he,
          fun h1 => h.not_endParam hR ha hb hy (.inr h1) he⟩)
    obtain ⟨p, m, hm, rfl, hI⟩ := exists_run hfin (fun _ => ht) hnc
    have hpy : p.path (t + m) = γ i y := by rw [Run.path, F.curve_add_intCast hm]; exact he
    have hIo := (p.path_mem_Ioo (Ioo_subset_Icc_self hI)).2 hI
    rw [hpy, h.height i y (Ioo_subset_Icc_self hy)] at hIo
    obtain ⟨j, e₁, e₂, e₃⟩ := h.exists_index hR hab ha hb p
      (hIo.1.trans (hy.2.trans_le (h.hi_le i))) (((h.le_lo i).trans_lt hy.1).trans hIo.2)
    have hyj : y ∈ Icc (lo j) (hi j) := by
      rw [← e₁, ← e₂]
      exact ⟨max_le hIo.1.le ((h.le_lo i).trans hy.1.le),
        le_min hIo.2.le (hy.2.le.trans (h.hi_le i))⟩
    have hpl : p.place y = γ i y := by
      have := (p.place_path (Ioo_subset_Icc_self hI)).2
      rwa [hpy, h.height i y (Ioo_subset_Icc_self hy)] at this
    obtain rfl : i = j := by
      refine (h.apart i j y (Ioo_subset_Icc_self hy) hyj
        (hpl.symm.trans (e₃ y hyj))).resolve_right fun e => ?_
      rcases e.2 with e | e | ⟨c, hc⟩
      exacts [hy.1.ne e.1.symm, hy.2.ne e.1, (h.coupon c (by
        rw [← hc, h.height i y (Ioo_subset_Icc_self hy)]
        exact Ioo_subset_Icc_self e.1)).2 i y hy hc]
    refine ⟨p, ?_, e₁, e₂, e₃⟩
    obtain ⟨hcol, hdir⟩ := h.along i y hy _ t ht he
    refine Prod.ext hcol ?_
    have := p.velocity_sign hI (by rw [F.velocity_add_intCast hm]; exact hv)
    rw [F.velocity_add_intCast hm] at this
    revert this hdir
    cases p.strandEnd.2 <;> cases (e i).2 <;> simp <;> intros <;> linarith
  choose p hend hpl hph hpp using key
  refine ⟨fun i => runEquiv hfin (p i), fun i j hij => ?_, fun i => ?_, fun k hk₁ hk₂ => ?_⟩
  · have hij : p i = p j := (runEquiv hfin).injective hij
    have el : lo i = lo j := by rw [← hpl, ← hpl, hij]
    have eh : hi i = hi j := by rw [← hph, ← hph, hij]
    obtain ⟨y, hy⟩ : ∃ y, y ∈ Ioo (lo i) (hi i) := nonempty_Ioo.2 (h.lo_lt i)
    have hy' := Ioo_subset_Icc_self hy
    have hyj : y ∈ Icc (lo j) (hi j) := el ▸ eh ▸ hy'
    refine (h.apart i j y hy' hyj
      (by rw [← hpp i y hy', hij, hpp j y hyj])).resolve_right fun e => ?_
    rcases e.2 with e | e | ⟨c, hc⟩
    exacts [hy.1.ne e.1.symm, hy.2.ne e.1,
      (h.coupon c (by rw [← hc, h.height i y hy']; exact Ioo_subset_Icc_self e.1)).2 i y hy hc]
  · simp only [runChart, Equiv.symm_apply_apply]
    exact ⟨hend i, hpl i, hph i, hpp i⟩
  · set q := (runEquiv hfin).symm k
    obtain ⟨i, e₁, e₂, e₃⟩ := h.exists_index hR hab ha hb q hk₁ hk₂
    refine ⟨i, ((runEquiv hfin).eq_symm_apply.1 ?_)⟩
    obtain ⟨y, hy⟩ : ∃ y, y ∈ Ioo (lo i) (hi i) := nonempty_Ioo.2 (h.lo_lt i)
    have inner : ∀ r : F.Run s, max r.lo a = lo i → min r.hi b = hi i → r.place y = γ i y →
        ∃ t ∈ Ioo r.start r.stop, r.path t = γ i y := fun r a₁ a₂ a₃ => by
      have hl := hy.1
      have hh := hy.2
      rw [← a₁, max_lt_iff] at hl
      rw [← a₂, lt_min_iff] at hh
      obtain ⟨t, ht, hty, hpl'⟩ := r.exists_param ⟨hl.1.le, hh.1.le⟩
      exact ⟨t, (r.path_mem_Ioo ht).1 (by rw [hty]; exact ⟨hl.1, hh.1⟩), hpl'.symm.trans a₃⟩
    obtain ⟨t, ht, hte⟩ := inner (p i) (hpl i) (hph i) (hpp i y (Ioo_subset_Icc_self hy))
    obtain ⟨t', ht', hte'⟩ := inner q e₁ e₂ (e₃ y (Ioo_subset_Icc_self hy))
    obtain ⟨he, m, hm, rfl⟩ := hR.eq_of_curve_eq (e := (p i).curve) (e' := q.curve)
      (fun hr => ⟨((p i).subset_domain hr (left_mem_Icc.2 (p i).start_lt_stop.le)).1.trans_lt ht.1,
        ht.2.trans_le ((p i).subset_domain hr (right_mem_Icc.2 (p i).start_lt_stop.le)).2⟩)
      (fun hr => q.subset_domain hr (Ioo_subset_Icc_self ht')) (hte.trans hte'.symm)
    exact Run.eq_of_mem he hm ht ht'

/-- No run ends at the top of a slab or begins at its bottom, inside the cube. -/
theorem IsSlabLayer.ne_boundary (k : Fin (runChart hfin).size) :
    (b < 1 → (runChart hfin).hi k ≠ b) ∧ (-1 < a → (runChart hfin).lo k ≠ a) := by
  obtain ⟨r, hinj, hr, hrange⟩ := h.exists_strand hR hab ha hb hfin
  set p := (runEquiv hfin).symm k
  have hz : ∀ {z : ℝ}, z = a ∨ z = b → z ∈ Ioo (-1 : ℝ) 1 → ∀ t ∈ Icc p.start p.stop,
      p.path t 1 = z → p.curve.isRight → t ≠ 0 ∧ t ≠ 1 := by
    intro z hzab hzI t _ htz hrt
    obtain ⟨j, hj⟩ : ∃ j, p.curve = .inr j := by
      rcases hc : p.curve with j | j
      · simp [hc] at hrt
      · exact ⟨j, rfl⟩
    rw [Run.path, hj] at htz
    by_contra hne
    simp only [not_and_or, not_not] at hne
    rcases hR.endParam_cases j hne with ⟨c, hc⟩ | hc | hc
    · have : F.coupon c s 1 = z := by rw [← hc]; exact htz
      have := (h.coupon c (by rcases hzab with rfl | rfl <;> simp [this, hab.le])).1
      rcases hzab with rfl | rfl <;> simp_all
    all_goals linarith [hzI.1, hzI.2, hc, (show (F.edge j (s, t)).1 1 = z from htz)]
  refine ⟨fun hb1 (hk : p.hi = b) => ?_, fun ha1 (hk : p.lo = a) => ?_⟩
  · obtain ⟨t, ht, hty, -⟩ := p.exists_param (right_mem_Icc.2 p.lo_lt_hi.le)
    have hend : t = p.start ∨ t = p.stop := by
      by_contra hne
      simp only [not_or] at hne
      have := (p.path_mem_Ioo ht).2 ⟨ht.1.lt_of_ne (Ne.symm hne.1), ht.2.lt_of_ne hne.2⟩
      exact this.2.ne hty
    obtain ⟨q, hqp, hq, -⟩ := p.exists_adjacent hfin hend
      (hz (.inr rfl) ⟨ha.trans_lt hab, hb1⟩ t ht (hty.trans hk))
    obtain ⟨hqh, hqpl⟩ := hq hty
    have hqhi : (runChart hfin).hi (runEquiv hfin q) = b := by simp [runChart, hqh, hk]
    obtain ⟨i, hi'⟩ := hrange k (show p.lo < b from hk ▸ p.lo_lt_hi)
      (show a < p.hi from hk ▸ hab)
    obtain ⟨j, hj'⟩ := hrange (runEquiv hfin q)
      (hqhi ▸ (isGraphs_runChart hfin).2 _) (hqhi ▸ hab)
    obtain ⟨-, -, hi₂, hi₃⟩ := hr i
    obtain ⟨-, -, hj₂, hj₃⟩ := hr j
    rw [hi'] at hi₂ hi₃
    rw [hj', hqhi, min_self] at hj₂
    rw [show (runChart hfin).hi k = b from hk, min_self] at hi₂
    have heq : γ i b = γ j b := by
      rw [← hi₃ b ⟨hi₂ ▸ (h.lo_lt i).le, hi₂.le⟩, ← hj₃ b ⟨hj₂ ▸ (h.lo_lt j).le, hj₂.le⟩, hj']
      rw [show (runChart hfin).place (runEquiv hfin q) = q.place by simp [runChart],
        show (runChart hfin).place k = p.place from rfl, ← hk, ← hqpl, hqh]
    rcases h.apart i j b ⟨hi₂ ▸ (h.lo_lt i).le, hi₂.le⟩ ⟨hj₂ ▸ (h.lo_lt j).le, hj₂.le⟩ heq with
      rfl | e
    · exact hqp ((runEquiv hfin).eq_symm_apply.2 (hj'.symm.trans hi'))
    · exact e.1.2.false
  · obtain ⟨t, ht, hty, -⟩ := p.exists_param (left_mem_Icc.2 p.lo_lt_hi.le)
    have hend : t = p.start ∨ t = p.stop := by
      by_contra hne
      simp only [not_or] at hne
      have := (p.path_mem_Ioo ht).2 ⟨ht.1.lt_of_ne (Ne.symm hne.1), ht.2.lt_of_ne hne.2⟩
      exact this.1.ne' hty
    obtain ⟨q, hqp, -, hq⟩ := p.exists_adjacent hfin hend
      (hz (.inl rfl) ⟨ha1, hab.trans_le hb⟩ t ht (hty.trans hk))
    obtain ⟨hqh, hqpl⟩ := hq hty
    have hqlo : (runChart hfin).lo (runEquiv hfin q) = a := by simp [runChart, hqh, hk]
    obtain ⟨i, hi'⟩ := hrange k (show p.lo < b from hk ▸ hab)
      (show a < p.hi from hk ▸ p.lo_lt_hi)
    obtain ⟨j, hj'⟩ := hrange (runEquiv hfin q) (hqlo ▸ hab)
      (hqlo ▸ (isGraphs_runChart hfin).2 _)
    obtain ⟨-, hi₂, -, hi₃⟩ := hr i
    obtain ⟨-, hj₂, -, hj₃⟩ := hr j
    rw [hi'] at hi₂ hi₃
    rw [hj', hqlo, max_self] at hj₂
    rw [show (runChart hfin).lo k = a from hk, max_self] at hi₂
    have heq : γ i a = γ j a := by
      rw [← hi₃ a ⟨hi₂.ge, hi₂ ▸ (h.lo_lt i).le⟩, ← hj₃ a ⟨hj₂.ge, hj₂ ▸ (h.lo_lt j).le⟩, hj']
      rw [show (runChart hfin).place (runEquiv hfin q) = q.place by simp [runChart],
        show (runChart hfin).place k = p.place from rfl, ← hk, ← hqpl, hqh]
    rcases h.apart i j a ⟨hi₂.ge, hi₂ ▸ (h.lo_lt i).le⟩ ⟨hj₂.ge, hj₂ ▸ (h.lo_lt j).le⟩ heq with
      rfl | e
    · exact hqp ((runEquiv hfin).eq_symm_apply.2 (hj'.symm.trans hi'))
    · exact e.1.1.false

end Layer

end Canon.Skein.RibbonLevel.Strands.Family

end
