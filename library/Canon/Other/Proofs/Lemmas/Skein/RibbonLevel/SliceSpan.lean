import Canon.Other.Proofs.Lemmas.Skein.RibbonLevel.ElementarySpans

/-!
# Spans of slices

Two spans of one slab that are apart make a span of the ends of the first followed by those of the
second. So a span of an elementary tangle between spans of vertical strands, each in a strip of
its own, is a span that shows a slice.

## Main results

* `Canon.Skein.RibbonLevel.IsSpan.beside`: juxtaposition.
* `Canon.Skein.RibbonLevel.exists_span_slice`.
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology

namespace Canon.Skein.RibbonLevel

open RibbonExamples (Space framedPoint)

universe u v

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}

/-- The place of a member of the first of two lists in both together. -/
def firstIndex {α : Type*} (s s' : List α) (i : Fin s.length) : Fin (s ++ s').length :=
  ⟨i, by rw [List.length_append]; omega⟩

/-- The place of a member of the second of two lists in both together. -/
def secondIndex {α : Type*} (s s' : List α) (i : Fin s'.length) : Fin (s ++ s').length :=
  ⟨s.length + i, by rw [List.length_append]; omega⟩

/-- A member of the first list is at its place in both together. -/
lemma get_firstIndex {α : Type*} (s s' : List α) (i : Fin s.length) :
    (s ++ s').get (firstIndex s s' i) = s.get i := by
  simp [firstIndex, List.getElem_append_left]

/-- A member of the second list is at its place in both together. -/
lemma get_secondIndex {α : Type*} (s s' : List α) (i : Fin s'.length) :
    (s ++ s').get (secondIndex s s' i) = s'.get i := by
  simp [secondIndex, List.getElem_append_right]

/-- Every place is that of a member of one of the lists. -/
lemma exists_index {α : Type*} (s s' : List α) (i : Fin (s ++ s').length) :
    (∃ j, firstIndex s s' j = i) ∨ ∃ j, secondIndex s s' j = i := by
  have h : (i : ℕ) < s.length + s'.length := List.length_append ▸ i.isLt
  by_cases hi : (i : ℕ) < s.length
  · exact .inl ⟨⟨i, hi⟩, rfl⟩
  · exact .inr ⟨⟨(i : ℕ) - s.length, by omega⟩, Fin.ext (by simp [secondIndex]; omega)⟩

/-- Strictly increasing places of two lists are strictly increasing on each. -/
lemma strictMono_index {α : Type*} {s s' : List α} {P : Fin (s ++ s').length → ℝ}
    (hP : StrictMono P) :
    StrictMono (P ∘ firstIndex s s') ∧ StrictMono (P ∘ secondIndex s s') :=
  ⟨fun _ _ h => hP h, fun _ _ h => hP (Nat.add_lt_add_left h s.length)⟩

/-- Spans of one slab that are apart make a span of the ends of both, those of the first first. -/
theorem IsSpan.beside {A B : RibbonArrangement κ Coupon (𝓡 3) Space}
    {s t s' t' : List (TangleEnd κ)} {P : Fin (s ++ s').length → ℝ}
    {R : Fin (t ++ t').length → ℝ} {a b : ℝ}
    (hA : IsSpan A s t (P ∘ firstIndex s s') (R ∘ firstIndex t t') a b)
    (hB : IsSpan B s' t' (P ∘ secondIndex s s') (R ∘ secondIndex t t') a b)
    (hdis : Disjoint A.picture.points B.picture.points) :
    IsSpan (A.sum B) (s ++ s') (t ++ t') P R a b := by
  refine ⟨?_, ?_, ?_, ?_, ?_, fun i => ?_, ?_, fun i => ?_, ?_⟩
  · have := hA.no_loop
    have := hB.no_loop
    exact inferInstanceAs (IsEmpty (A.Loop ⊕ B.Loop))
  · exact hA.joinable.sum hB.joinable hA.no_loop hB.no_loop
      (fun k l u hu v hv e => (hdis.ne_of_mem (IsSpan.arc_mem_points k hu)
        (IsSpan.arc_mem_points l hv) e).elim)
      (fun k c u hu q hq e => hdis.ne_of_mem (IsSpan.arc_mem_points k hu)
        (IsSpan.square_mem_points c hq) e.symm)
      (fun k c u hu q hq e => hdis.ne_of_mem (IsSpan.square_mem_points c hq)
        (IsSpan.arc_mem_points k hu) e)
      fun c d q hq q' hq' e => hdis.ne_of_mem (IsSpan.square_mem_points c hq)
        (IsSpan.square_mem_points d hq') e
  · exact fun k => k.casesOn hA.arc_mem hB.arc_mem
  · exact fun c => c.casesOn hA.square_mem hB.square_mem
  · rintro (k | k) u hu he
    · obtain ⟨i, hi, hk⟩ := hA.bottom k u hu he
      exact ⟨firstIndex s s' i, by rw [get_firstIndex]; exact ⟨hi, hk⟩⟩
    · obtain ⟨i, hi, hk⟩ := hB.bottom k u hu he
      exact ⟨secondIndex s s' i, by rw [get_secondIndex]; exact ⟨hi, hk⟩⟩
  · obtain ⟨j, rfl⟩ | ⟨j, rfl⟩ := exists_index s s' i
    · obtain ⟨k, hk⟩ := hA.exists_bottom j
      exact ⟨.inl k, by rw [get_firstIndex]; exact hk⟩
    · obtain ⟨k, hk⟩ := hB.exists_bottom j
      exact ⟨.inr k, by rw [get_secondIndex]; exact hk⟩
  · rintro (k | k) u hu he
    · obtain ⟨i, hi, hk⟩ := hA.top k u hu he
      exact ⟨firstIndex t t' i, by rw [get_firstIndex]; exact ⟨hi, hk⟩⟩
    · obtain ⟨i, hi, hk⟩ := hB.top k u hu he
      exact ⟨secondIndex t t' i, by rw [get_secondIndex]; exact ⟨hi, hk⟩⟩
  · obtain ⟨j, rfl⟩ | ⟨j, rfl⟩ := exists_index t t' i
    · obtain ⟨k, hk⟩ := hA.exists_top j
      exact ⟨.inl k, by rw [get_firstIndex]; exact hk⟩
    · obtain ⟨k, hk⟩ := hB.exists_top j
      exact ⟨.inr k, by rw [get_secondIndex]; exact hk⟩
  · rintro (k | k) <;> constructor <;> intro hn hm
    · obtain ⟨l, hl⟩ := (hA.paired k).1 (mt RibbonArrangement.IsAttached.sum_inl hn) hm
      exact ⟨.inl l, hl.sum_inl⟩
    · obtain ⟨l, hl⟩ := (hA.paired k).2 (mt RibbonArrangement.IsAttached.sum_inl hn) hm
      exact ⟨.inl l, hl.sum_inl⟩
    · obtain ⟨l, hl⟩ := (hB.paired k).1 (mt RibbonArrangement.IsAttached.sum_inr hn) hm
      exact ⟨.inr l, hl.sum_inr⟩
    · obtain ⟨l, hl⟩ := (hB.paired k).2 (mt RibbonArrangement.IsAttached.sum_inr hn) hm
      exact ⟨.inr l, hl.sum_inr⟩

/-- Increasing places are cut at any index by a number in any interval that allows it. -/
lemma exists_cut {n : ℕ} {P : Fin n → ℝ} (hP : StrictMono P) (k : ℕ) {lo hi : ℝ} (h : lo < hi)
    (hlo : ∀ i : Fin n, k ≤ (i : ℕ) → lo < P i) (hhi : ∀ i : Fin n, (i : ℕ) < k → P i < hi) :
    ∃ α ∈ Ioo lo hi, (∀ i : Fin n, (i : ℕ) < k → P i < α) ∧
      ∀ i : Fin n, k ≤ (i : ℕ) → α < P i := by
  classical
  let S := insert lo ((Finset.univ.filter fun i : Fin n => (i : ℕ) < k).image P)
  let T := insert hi ((Finset.univ.filter fun i : Fin n => k ≤ (i : ℕ)).image P)
  have hS : S.Nonempty := Finset.insert_nonempty _ _
  have hT : T.Nonempty := Finset.insert_nonempty _ _
  have hlt : S.max' hS < T.min' hT := by
    refine (Finset.max'_lt_iff _ hS).2 fun x hx => (Finset.lt_min'_iff _ hT).2 fun y hy => ?_
    simp only [S, T, Finset.mem_insert, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
      true_and] at hx hy
    rcases hx with rfl | ⟨i, hi', rfl⟩ <;> rcases hy with rfl | ⟨j, hj, rfl⟩
    exacts [h, hlo j hj, hhi i hi', hP (show (i : ℕ) < j by omega)]
  obtain ⟨α, h1, h2⟩ := exists_between hlt
  have hS' : ∀ x ∈ S, x < α := fun x hx => (S.le_max' x hx).trans_lt h1
  have hT' : ∀ x ∈ T, α < x := fun x hx => h2.trans_le (T.min'_le x hx)
  exact ⟨α, ⟨hS' _ (Finset.mem_insert_self _ _), hT' _ (Finset.mem_insert_self _ _)⟩,
    fun i hi' => hS' _ (Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨i, by simp [hi'], rfl⟩)),
    fun i hi' => hT' _ (Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨i, by simp [hi'], rfl⟩))⟩

/-- Two cuts at two indices. -/
lemma exists_cuts {n : ℕ} {P : Fin n → ℝ} (hP : StrictMono P) (hPm : ∀ i, P i ∈ Ioo (-1 : ℝ) 1)
    {k m : ℕ} (hkm : k ≤ m) :
    ∃ α α', (-1 < α ∧ α < α' ∧ α' < 1) ∧ (∀ i : Fin n, (i : ℕ) < k → P i < α) ∧
      (∀ i : Fin n, k ≤ (i : ℕ) → (i : ℕ) < m → P i ∈ Ioo α α') ∧
      ∀ i : Fin n, m ≤ (i : ℕ) → α' < P i := by
  obtain ⟨α, hα, h1, h2⟩ := exists_cut hP k (show (-1 : ℝ) < 1 by norm_num)
    (fun i _ => (hPm i).1) fun i _ => (hPm i).2
  obtain ⟨α', hα', h3, h4⟩ := exists_cut hP m hα.2 (fun i hi => h2 i (hkm.trans hi))
    fun i _ => (hPm i).2
  exact ⟨α, α', ⟨hα.1, hα'.1, hα'.2⟩, h1, fun i hi hi' => ⟨h2 i hi, h3 i hi'⟩, h4⟩

/-- Every slice is shown by a span between any increasing places. -/
theorem exists_span_slice (x : SlicedTangle.Slice κ Coupon) {P : Fin x.src.length → ℝ}
    {R : Fin x.tgt.length → ℝ} {a b : ℝ} (hab : a < b) (hP : StrictMono P) (hR : StrictMono R)
    (hPm : ∀ i, P i ∈ Ioo (-1 : ℝ) 1) (hRm : ∀ i, R i ∈ Ioo (-1 : ℝ) 1) :
    ∃ A : RibbonArrangement κ Coupon (𝓡 3) Space, IsSpan A x.src x.tgt P R a b ∧
      IsSlice A.picture x a b := by
  obtain ⟨l, g, r⟩ := x
  obtain ⟨α, α', ⟨hα1, hαα', hα'1⟩, hPl, hPg, hPr⟩ :=
    exists_cuts hP hPm (Nat.le_add_right l.length g.src.length)
  obtain ⟨β, β', ⟨hβ1, hββ', hβ'1⟩, hRl, hRg, hRr⟩ :=
    exists_cuts hR hRm (Nat.le_add_right l.length g.tgt.length)
  change Fin (l ++ (g.src ++ r)).length → ℝ at P
  change Fin (l ++ (g.tgt ++ r)).length → ℝ at R
  obtain ⟨hP1, hP2⟩ := strictMono_index (s := l) (s' := g.src ++ r) hP
  obtain ⟨hR1, hR2⟩ := strictMono_index (s := l) (s' := g.tgt ++ r) hR
  obtain ⟨hP21, hP22⟩ := strictMono_index hP2
  obtain ⟨hR21, hR22⟩ := strictMono_index hR2
  obtain ⟨Al, hl, hlv, hls⟩ := exists_span_vertical (Coupon := Coupon) l (α := -1) (α' := α)
    (β := -1) (β' := β) hab ⟨le_rfl, by linarith⟩ ⟨le_rfl, by linarith⟩ hP1 hR1
    (fun i => ⟨(hPm _).1, hPl _ i.isLt⟩) fun i => ⟨(hRm _).1, hRl _ i.isLt⟩
  obtain ⟨Ag, hg, hgv, hgs⟩ := exists_span_elementary g (α := α) (α' := α') (β := β) (β' := β') hab
    ⟨hα1.le, hα'1.le⟩ ⟨hβ1.le, hβ'1.le⟩ hββ' hP21 hR21
    (fun i => hPg _ (Nat.le_add_right _ _) (Nat.add_lt_add_left i.isLt _))
    fun i => hRg _ (Nat.le_add_right _ _) (Nat.add_lt_add_left i.isLt _)
  obtain ⟨Ar, hr, hrv, hrs⟩ := exists_span_vertical (Coupon := Coupon) r (α := α') (α' := 1)
    (β := β') (β' := 1) hab ⟨by linarith, le_rfl⟩ ⟨by linarith, le_rfl⟩ hP22 hR22
    (fun i => ⟨hPr _ (Nat.add_le_add_left (Nat.le_add_right _ _) _), (hPm _).2⟩)
    fun i => ⟨hRr _ (Nat.add_le_add_left (Nat.le_add_right _ _) _), (hRm _).2⟩
  have hpq : ∀ y, wall a b α β y < wall a b α' β' y := fun y => wall_lt hαα' hββ'
  have hgr : Disjoint Ag.picture.points Ar.picture.points :=
    disjoint_left.2 fun z hz hz' => lt_asymm (hgs hz).2 (hrs hz').1
  have hlgr : Disjoint Al.picture.points (Ag.sum Ar).picture.points := by
    rw [RibbonArrangement.picture_sum, RibbonPicture.points_union, disjoint_union_right]
    exact ⟨disjoint_left.2 fun z hz hz' => lt_asymm (hls hz).2 (hgs hz').1,
      disjoint_left.2 fun z hz hz' => lt_asymm ((hls hz).2.trans (hpq _)) (hrs hz').1⟩
  refine ⟨Al.sum (Ag.sum Ar), hl.beside (hg.beside hr hgr) hlgr, wall a b α β, wall a b α' β',
    (contDiff_wall a b α β).continuous.continuousOn,
    (contDiff_wall a b α' β').continuous.continuousOn, fun y _ => hpq y, ?_⟩
  simp only [RibbonArrangement.picture_sum, RibbonPicture.restrict_union,
    RibbonPicture.points_union, mem_union]
  refine ⟨fun z hz _ => ?_, ?_, ?_, ?_⟩
  · rcases hz with hz | hz | hz
    · exact ⟨(hls hz).2.ne, ((hls hz).2.trans (hpq _)).ne⟩
    · exact ⟨(hgs hz).1.ne', (hgs hz).2.ne⟩
    · exact ⟨((hpq _).trans (hrs hz).1).ne', (hrs hz).1.ne'⟩
  · rwa [RibbonPicture.restrict_eq_self (P := Al.picture)
        (U := {z | z 1 ∈ Icc a b ∧ z 0 < wall a b α β (z 1)}) fun z hz =>
        ⟨(hl.points_mem hz).2.1, (hls hz).2⟩,
      RibbonPicture.restrict_eq_empty (P := Ag.picture)
        (disjoint_left.2 fun z hz h => lt_asymm h.2 (hgs hz).1),
      RibbonPicture.restrict_eq_empty (P := Ar.picture)
        (disjoint_left.2 fun z hz h => lt_asymm h.2 ((hpq _).trans (hrs hz).1)),
      (RibbonPicture.union_empty _).1, (RibbonPicture.union_empty _).1]
  · rwa [RibbonPicture.restrict_eq_self (P := Ag.picture)
        (U := {z | z 1 ∈ Icc a b ∧ wall a b α β (z 1) < z 0 ∧ z 0 < wall a b α' β' (z 1)})
        fun z hz =>
        ⟨(hg.points_mem hz).2.1, hgs hz⟩,
      RibbonPicture.restrict_eq_empty (P := Al.picture)
        (disjoint_left.2 fun z hz h => lt_asymm h.2.1 (hls hz).2),
      RibbonPicture.restrict_eq_empty (P := Ar.picture)
        (disjoint_left.2 fun z hz h => lt_asymm h.2.2 (hrs hz).1),
      (RibbonPicture.union_empty _).1, (RibbonPicture.union_empty _).2]
  · rwa [RibbonPicture.restrict_eq_self (P := Ar.picture)
        (U := {z | z 1 ∈ Icc a b ∧ wall a b α' β' (z 1) < z 0}) fun z hz =>
        ⟨(hr.points_mem hz).2.1, (hrs hz).1⟩,
      RibbonPicture.restrict_eq_empty (P := Al.picture)
        (disjoint_left.2 fun z hz h => lt_asymm h.2 ((hls hz).2.trans (hpq _))),
      RibbonPicture.restrict_eq_empty (P := Ag.picture)
        (disjoint_left.2 fun z hz h => lt_asymm h.2 (hgs hz).2),
      (RibbonPicture.union_empty _).2, (RibbonPicture.union_empty _).2]

end Canon.Skein.RibbonLevel
