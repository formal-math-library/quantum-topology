import Canon.Other.Proofs.Lemmas.Analysis.SeparatingFunction
import Canon.Other.Proofs.Lemmas.Skein.RibbonLevel.GluedStrands

/-!
# Pictures of two words, one above the other

A picture that shows a word of slices up to a level, with the ends of a second word on that level,
and shows the second word above it shows the two words together.

## Main results

* `Canon.Skein.IsSlice.extend_below`: a slice takes a slab of vertical strands below it.
* `Canon.Skein.IsWordPicture.append`.
-/

noncomputable section

open Set Filter
open scoped Manifold ContDiff

namespace Canon.Skein

open RibbonExamples (Space)
open RibbonTangle (restrict_ribbonSet IsEnd HasEnds)

universe u v

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
  {P : SpacePicture κ Coupon} {a b m : ℝ}

/-- The ends along a line are carried by its points in their order. -/
lemma isEnd_of_hasEnds {A : Set Space} {s : List (TangleEnd κ)} (h : HasEnds P A s)
    {f : Fin s.length → Space} (hf : StrictMono fun i => f i 0) (hA : range f = A)
    (i : Fin s.length) {d : RibbonPoint κ (𝓡 3) Space} (hd : d ∈ P.ribbons)
    (he : d.framed.proj = f i) : IsEnd d (s.get i) := by
  obtain ⟨l, rfl, hp, hm, -, hend⟩ := h
  set g : Fin (l.map Prod.fst).length → Space :=
    fun i => (l[(i : ℕ)]'(by simpa using i.isLt)).2 with hg
  have hgm : StrictMono fun i => g i 0 := fun i j hij =>
    List.pairwise_iff_getElem.1 hp i j (by simpa using i.isLt) (by simpa using j.isLt) hij
  have hgr : range g = A := Set.ext fun z => by
    rw [hm z, List.mem_map]
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨_, List.getElem_mem _, rfl⟩
    · rintro ⟨p, hpl, rfl⟩
      obtain ⟨n, hn, rfl⟩ := List.getElem_of_mem hpl
      exact ⟨⟨n, by simpa using hn⟩, rfl⟩
  rw [eq_of_range_eq hf hgm (hA.trans hgr.symm)] at he
  simpa using hend _ (List.getElem_mem _) d hd he

/-- An elementary tangle has its lower ends on the lowest level, in their order. -/
lemma IsElementary.exists_bottom {g : SlicedTangle.Generator κ Coupon}
    (h : IsElementary P a b g) :
    ∃ f : Fin g.src.length → Space, StrictMono (fun i => f i 0) ∧
      range f = {z ∈ P.ribbonSet | z 1 = a} := by
  cases g with
  | crossing x y o =>
    obtain ⟨-, γ, c, hc, hγ, hlt, -⟩ := h
    refine ⟨fun i : Fin 2 => γ i a, Fin.strictMono_iff_lt_succ.2 fun i => ?_, ?_⟩
    · obtain rfl := Fin.fin_one_eq_zero i
      exact hlt a ⟨le_rfl, hc.1⟩
    · rw [hγ.ribbonSet_level a]
      simp [mem_Icc, hc.1.le.trans hc.2.le]
      rfl
  | cup x =>
    obtain ⟨-, γ, c, hc, hγ, -⟩ := h
    refine ⟨Fin.elim0, fun i => i.elim0, ?_⟩
    rw [hγ.ribbonSet_level a]
    simp [not_le.2 hc.1]
    exact range_eq_empty_iff.2 ⟨fun i => i.elim0⟩
  | cap x =>
    obtain ⟨-, γ, c, hc, hγ, -, hlt⟩ := h
    refine ⟨fun i : Fin 2 => γ i a, Fin.strictMono_iff_lt_succ.2 fun i => ?_, ?_⟩
    · obtain rfl := Fin.fin_one_eq_zero i
      exact hlt a ⟨le_rfl, hc.1⟩
    · rw [hγ.ribbonSet_level a]
      simp [mem_Icc, hc.1.le]
      rfl
  | @coupon s t box =>
    obtain ⟨c, r, k, γ, -, hk, hc, -, -, hγ, -, -, hslt, -⟩ := h
    refine ⟨fun i : Fin s.length => γ (Fin.castAdd _ i) a,
      fun i j hij => hslt i j hij a ⟨le_rfl, hc.le⟩, ?_⟩
    rw [hγ.ribbonSet_level a]
    ext z
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨Fin.castAdd _ i, ⟨(Fin.append_left (fun _ => a) (fun _ => c 1 + k) i).le,
        hc.le.trans_eq (Fin.append_left (fun _ => c 1) (fun _ => b) i).symm⟩, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      revert hi
      refine Fin.addCases (fun i _ => ⟨i, rfl⟩) (fun i hi => ?_) i
      simp only [mem_ofPred_eq, Fin.append_right, mem_Icc] at hi
      linarith [hi.1]

/-- A slice over vertical strands with its lower ends is that slice over the larger range. -/
theorem IsSlice.extend_below {x : SlicedTangle.Slice κ Coupon} (h : IsSlice P x m b) (ham : a ≤ m)
    (hmb : m < b) (hv : IsVertical (P.restrict {z | z 1 ∈ Icc a m}) x.src a m)
    (hends : HasEnds P {z ∈ P.ribbonSet | z 1 = m} x.src) : IsSlice P x a b := by
  obtain ⟨l, g, r⟩ := x
  obtain ⟨p, q, hp, hq, hpq, havoid, hl, hm, hr⟩ := h
  obtain ⟨hQ, δ, hδ, hord⟩ := hv
  dsimp only at hl hm hr
  set n := g.src.length
  have hlen : (SlicedTangle.Slice.src ⟨l, g, r⟩).length = l.length + (n + r.length) := by
    simp [SlicedTangle.Slice.src, n]
  set il : Fin l.length → Fin (SlicedTangle.Slice.src ⟨l, g, r⟩).length :=
    fun i => ⟨i, by rw [hlen]; omega⟩
  set im : Fin n → Fin (SlicedTangle.Slice.src ⟨l, g, r⟩).length :=
    fun i => ⟨l.length + i, by rw [hlen]; omega⟩
  set ir : Fin r.length → Fin (SlicedTangle.Slice.src ⟨l, g, r⟩).length :=
    fun i => ⟨l.length + n + i, by rw [hlen]; omega⟩
  have hcases : ∀ i, (∃ j, il j = i) ∨ (∃ j, im j = i) ∨ ∃ j, ir j = i := fun i => by
    have hi := i.isLt
    rcases lt_or_ge (i : ℕ) l.length with h1 | h1
    · exact .inl ⟨⟨i, h1⟩, rfl⟩
    rcases lt_or_ge (i : ℕ) (l.length + n) with h2 | h2
    · exact .inr (.inl ⟨⟨i - l.length, by omega⟩, Fin.ext (by simp [im]; omega)⟩)
    · exact .inr (.inr ⟨⟨i - (l.length + n), by omega⟩, Fin.ext (by simp [ir]; omega)⟩)
  have hgl : ∀ i, l.get i = (SlicedTangle.Slice.src ⟨l, g, r⟩).get (il i) := fun i => by
    simp [il, SlicedTangle.Slice.src]
  have hgm : ∀ i, g.src.get i = (SlicedTangle.Slice.src ⟨l, g, r⟩).get (im i) := fun i => by
    simp [im, SlicedTangle.Slice.src, n, List.getElem_append_right, List.getElem_append_left]
  have hgr : ∀ i, r.get i = (SlicedTangle.Slice.src ⟨l, g, r⟩).get (ir i) := fun i => by
    simp [ir, SlicedTangle.Slice.src, n, List.getElem_append_right, Nat.add_assoc]
  -- the points on the level
  have hmI : m ∈ Icc m b := ⟨le_rfl, hmb.le⟩
  set A := {z ∈ P.ribbonSet | z 1 = m} with hAdef
  have hδA : range (δ · m) = A := by
    have h1 := hδ.ribbonSet_level m
    rw [restrict_ribbonSet] at h1
    have h2 : {z ∈ P.ribbonSet ∩ {z | z 1 ∈ Icc a m} | z 1 = m} = A := Set.ext fun z =>
      ⟨fun h => ⟨h.1.1, h.2⟩, fun h =>
        ⟨⟨h.1, show z 1 ∈ Icc a m from ⟨ham.trans_eq h.2.symm, h.2.le⟩⟩, h.2⟩⟩
    rw [h2] at h1
    rw [h1]
    simp [mem_Icc, ham]
  have hδmono : StrictMono fun i => δ i m 0 := fun i j hij => hord i j hij m ⟨ham, le_rfl⟩
  obtain ⟨-, γl, hγl, hlord⟩ := id hl
  obtain ⟨-, γr, hγr, hrord⟩ := id hr
  obtain ⟨fm, hfm, hfmA⟩ := hm.exists_bottom
  have hlA : range (γl · m) = {z ∈ A | z 0 < p m} := by
    have h1 := hγl.ribbonSet_level m
    rw [restrict_ribbonSet] at h1
    refine Eq.trans ?_ (h1.symm.trans (Set.ext fun z => ⟨fun h => ⟨⟨h.1.1, h.2⟩, ?_⟩, fun h =>
      ⟨⟨h.1.1, show z 1 ∈ Icc m b ∧ z 0 < p (z 1) from h.1.2.symm ▸ ⟨hmI, h.2⟩⟩, h.1.2⟩⟩))
    · simp [mem_Icc, hmb.le]
    · exact h.2 ▸ h.1.2.2
  have hrA : range (γr · m) = {z ∈ A | q m < z 0} := by
    have h1 := hγr.ribbonSet_level m
    rw [restrict_ribbonSet] at h1
    refine Eq.trans ?_ (h1.symm.trans (Set.ext fun z => ⟨fun h => ⟨⟨h.1.1, h.2⟩, ?_⟩, fun h =>
      ⟨⟨h.1.1, show z 1 ∈ Icc m b ∧ q (z 1) < z 0 from h.1.2.symm ▸ ⟨hmI, h.2⟩⟩, h.1.2⟩⟩))
    · simp [mem_Icc, hmb.le]
    · exact h.2 ▸ h.1.2.2
  have hmA : range fm = {z ∈ A | p m < z 0 ∧ z 0 < q m} := by
    rw [hfmA, restrict_ribbonSet]
    refine Set.ext fun z => ⟨fun h => ⟨⟨h.1.1, h.2⟩, h.2 ▸ h.1.2.2⟩, fun h =>
      ⟨⟨h.1.1, show z 1 ∈ Icc m b ∧ p (z 1) < z 0 ∧ z 0 < q (z 1) from h.1.2.symm ▸ ⟨hmI, h.2⟩⟩,
        h.1.2⟩⟩
  have hside : ∀ z ∈ A, z 0 ≠ p m ∧ z 0 ≠ q m := fun z hz => by
    have := havoid z (.inl hz.1) (show z 1 ∈ Icc m b from hz.2.symm ▸ hmI)
    rwa [hz.2] at this
  set E : Fin (SlicedTangle.Slice.src ⟨l, g, r⟩).length → Space := fun i =>
    if h₁ : (i : ℕ) < l.length then γl ⟨i, h₁⟩ m
    else if h₂ : (i : ℕ) < l.length + n then fm ⟨i - l.length, by omega⟩
    else γr ⟨i - (l.length + n), by have := i.isLt; omega⟩ m with hE
  have hEl : ∀ i, E (il i) = γl i m := fun i => dif_pos i.isLt
  have hEm : ∀ i, E (im i) = fm i := fun i => by
    simp only [hE]
    rw [dif_neg (by simp [im]), dif_pos (by simp [im])]
    exact congrArg fm (Fin.ext (by simp [im]))
  have hEr : ∀ i, E (ir i) = γr i m := fun i => by
    simp only [hE]
    rw [dif_neg (by simp [ir]; omega), dif_neg (by simp [ir])]
    exact congrArg (γr · m) (Fin.ext (by simp [ir]))
  have hxl : ∀ i, γl i m ∈ A ∧ γl i m 0 < p m := fun i =>
    (hlA ▸ ⟨i, rfl⟩ : γl i m ∈ {z ∈ A | z 0 < p m})
  have hxm : ∀ i, fm i ∈ A ∧ p m < fm i 0 ∧ fm i 0 < q m := fun i =>
    (hmA ▸ ⟨i, rfl⟩ : fm i ∈ {z ∈ A | p m < z 0 ∧ z 0 < q m})
  have hxr : ∀ i, γr i m ∈ A ∧ q m < γr i m 0 := fun i =>
    (hrA ▸ ⟨i, rfl⟩ : γr i m ∈ {z ∈ A | q m < z 0})
  have hpqm := hpq m hmI
  have hEmono : StrictMono fun i => E i 0 := fun i j hij => by
    have hij' : (i : ℕ) < j := hij
    show E i 0 < E j 0
    rcases hcases i with ⟨u, rfl⟩ | ⟨u, rfl⟩ | ⟨u, rfl⟩ <;>
      rcases hcases j with ⟨v, rfl⟩ | ⟨v, rfl⟩ | ⟨v, rfl⟩ <;>
      simp only [hEl, hEm, hEr] <;> simp only [il, im, ir] at hij'
    · exact hlord u v hij' m hmI
    · exact (hxl u).2.trans (hxm v).2.1
    · linarith [(hxl u).2, (hxr v).2]
    · omega
    · exact hfm (show u < v by rw [Fin.lt_def]; omega)
    · exact (hxm u).2.2.trans (hxr v).2
    · omega
    · omega
    · exact hrord u v (by rw [Fin.lt_def]; omega) m hmI
  have hEA : range E = A := by
    refine Subset.antisymm (range_subset_iff.2 fun i => ?_) fun z hz => ?_
    · rcases hcases i with ⟨u, rfl⟩ | ⟨u, rfl⟩ | ⟨u, rfl⟩ <;> simp only [hEl, hEm, hEr]
      exacts [(hxl u).1, (hxm u).1, (hxr u).1]
    · obtain ⟨h1, h2⟩ := hside z hz
      rcases lt_or_gt_of_ne h1 with h' | h'
      · obtain ⟨u, hu⟩ : z ∈ range (γl · m) := hlA.symm ▸ ⟨hz, h'⟩
        exact ⟨il u, (hEl u).trans hu⟩
      rcases lt_or_gt_of_ne h2 with h'' | h''
      · obtain ⟨u, hu⟩ : z ∈ range fm := hmA.symm ▸ ⟨hz, h', h''⟩
        exact ⟨im u, (hEm u).trans hu⟩
      · obtain ⟨u, hu⟩ : z ∈ range (γr · m) := hrA.symm ▸ ⟨hz, h''⟩
        exact ⟨ir u, (hEr u).trans hu⟩
  have hδE : ∀ i, δ i m = E i :=
    congrFun (eq_of_range_eq hδmono hEmono (hδA.trans hEA.symm))
  have hend : ∀ i, ∀ d ∈ P.ribbons, d.framed.proj = δ i m →
      IsEnd d ((SlicedTangle.Slice.src ⟨l, g, r⟩).get i) :=
    fun i d hd he => isEnd_of_hasEnds hends hδmono hδA i hd he
  have hδne : ∀ i, δ i m 0 ≠ p m ∧ δ i m 0 ≠ q m := fun i => hside _ (hδA ▸ ⟨i, rfl⟩)
  -- the walls below
  classical
  have hdord : ∀ i j, δ i m 0 < δ j m 0 → ∀ y ∈ Icc a m, δ i y 0 < δ j y 0 :=
    fun i j hij => hord i j (hδmono.lt_iff_lt.1 hij)
  have hcont : ∀ i, ContinuousOn (fun y => δ i y 0) (Icc a m) := fun i =>
    (EuclideanSpace.proj (0 : Fin 3) :
      Space →L[ℝ] ℝ).continuous.comp_continuousOn (hδ.1 i)
  obtain ⟨p₁, hp₁c, hp₁m, hp₁⟩ := exists_continuousOn_between
    (Finset.univ.filter fun i => δ i m 0 < p m) (Finset.univ.filter fun i => p m < δ i m 0)
    (fun i y => δ i y 0) (fun i _ => hcont i) (fun i hi => (Finset.mem_filter.1 hi).2)
    (fun i hi => (Finset.mem_filter.1 hi).2) fun i hi j hj =>
      hdord i j ((Finset.mem_filter.1 hi).2.trans (Finset.mem_filter.1 hj).2)
  have hp₁' : ∀ i, ∀ y ∈ Icc a m, (δ i m 0 < p m → δ i y 0 < p₁ y) ∧
      (p m < δ i m 0 → p₁ y < δ i y 0) := fun i y hy =>
    ⟨fun hi => (hp₁ y hy).1 i (Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩),
      fun hi => (hp₁ y hy).2 i (Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩)⟩
  set F : Option (Fin (SlicedTangle.Slice.src ⟨l, g, r⟩).length) → ℝ → ℝ :=
    fun o => o.elim p₁ fun i y => δ i y 0
  obtain ⟨q₁, hq₁c, hq₁m, hq₁⟩ := exists_continuousOn_between
    (Finset.univ.filter fun o => F o m < q m) (Finset.univ.filter fun o => q m < F o m) F
    (fun o _ => by cases o with | none => exact hp₁c | some i => exact hcont i)
    (fun i hi => (Finset.mem_filter.1 hi).2) (fun i hi => (Finset.mem_filter.1 hi).2)
    fun i hi j hj y hy => by
      have hi' := (Finset.mem_filter.1 hi).2
      have hj' := (Finset.mem_filter.1 hj).2
      rcases i with - | i <;> rcases j with - | j <;> simp only [F, Option.elim] at hi' hj' ⊢
      · linarith
      · exact (hp₁' j y hy).2 (hpqm.trans hj')
      · linarith
      · exact hdord i j (hi'.trans hj') y hy
  have hq₁' : ∀ i, ∀ y ∈ Icc a m, (δ i m 0 < q m → δ i y 0 < q₁ y) ∧
      (q m < δ i m 0 → q₁ y < δ i y 0) := fun i y hy =>
    ⟨fun hi => (hq₁ y hy).1 (some i) (Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩),
      fun hi => (hq₁ y hy).2 (some i) (Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩)⟩
  have hpq₁ : ∀ y ∈ Icc a m, p₁ y < q₁ y := fun y hy =>
    (hq₁ y hy).1 none (Finset.mem_filter.2 ⟨Finset.mem_univ _, by simpa [F, hp₁m] using hpqm⟩)
  -- the parts below
  set Sm : Set Space := {z | z 1 ∈ Icc a m}
  have hpart : ∀ {k : ℕ} {e : Fin k → TangleEnd κ}
      (ι : Fin k → Fin (SlicedTangle.Slice.src ⟨l, g, r⟩).length) (U : Set Space), U ⊆ Sm →
      (∀ j, e j = (SlicedTangle.Slice.src ⟨l, g, r⟩).get (ι j)) →
      (∀ i, ∀ y ∈ Icc a m, δ i y ∈ U ↔ i ∈ range ι) →
      IsStrands (P.restrict U) e (fun _ => a) (fun _ => m) (fun j => δ (ι j)) ∧
        (P.restrict U).coupons = ∅ := fun {k e} ι U hU he hiff => by
    have h1 := hδ.restrict U ι he (a := fun _ => a) (b := fun _ => m) (fun _ => ⟨le_rfl, le_rfl⟩)
      (fun j y hy => (hiff _ y hy).2 ⟨j, rfl⟩)
      (fun i y hy hi => let ⟨j, hj⟩ := (hiff i y hy).1 hi; ⟨j, hj, hy⟩)
    rw [RibbonPicture.restrict_restrict P hU] at h1
    refine ⟨h1, eq_empty_iff_forall_notMem.2 fun c hc => eq_empty_iff_forall_notMem.1 hQ c
      ⟨hc.1, hc.2.imp fun x hx => hU hx⟩⟩
  have hheight : ∀ i, ∀ y ∈ Icc a m, δ i y 1 = y := hδ.2.1
  have hclass : ∀ i, ((∃ j, il j = i) ↔ δ i m 0 < p m) ∧
      ((∃ j, im j = i) ↔ p m < δ i m 0 ∧ δ i m 0 < q m) ∧
      ((∃ j, ir j = i) ↔ q m < δ i m 0) := fun i => by
    rw [hδE i]
    rcases hcases i with ⟨u, rfl⟩ | ⟨u, rfl⟩ | ⟨u, rfl⟩ <;>
      simp only [hEl, hEm, hEr] <;>
      simp only [Fin.ext_iff, il, im, ir]
    · have := hxl u
      refine ⟨iff_of_true ⟨u, rfl⟩ this.2, iff_of_false ?_ fun h => ?_, iff_of_false ?_ ?_⟩
      · rintro ⟨j, hj⟩; omega
      · linarith [h.1]
      · rintro ⟨j, hj⟩; omega
      · linarith
    · have := hxm u
      refine ⟨iff_of_false ?_ (by linarith), iff_of_true ⟨u, rfl⟩ this.2,
        iff_of_false ?_ (by linarith)⟩
      · rintro ⟨j, hj⟩; omega
      · rintro ⟨j, hj⟩; omega
    · have := hxr u
      refine ⟨iff_of_false ?_ (by linarith), iff_of_false ?_ fun h => ?_,
        iff_of_true ⟨u, rfl⟩ this.2⟩
      · rintro ⟨j, hj⟩; omega
      · rintro ⟨j, hj⟩; omega
      · linarith [h.2]
  set P' : ℝ → ℝ := fun y => if y ≤ m then p₁ y else p y
  set Q' : ℝ → ℝ := fun y => if y ≤ m then q₁ y else q y
  have hwall : ∀ {f f₁ : ℝ → ℝ}, ContinuousOn f (Icc m b) → ContinuousOn f₁ (Icc a m) →
      f₁ m = f m → ContinuousOn (fun y => if y ≤ m then f₁ y else f y) (Icc a b) := by
    intro f f₁ hf hf₁ he
    rw [← Icc_union_Icc_eq_Icc ham hmb.le]
    refine (hf₁.congr fun y hy => if_pos hy.2).union_of_isClosed (hf.congr fun y hy => ?_)
      isClosed_Icc isClosed_Icc
    rcases hy.1.eq_or_lt with rfl | h'
    · rw [if_pos le_rfl, he]
    · exact if_neg (not_le.2 h')
  have hlow : ∀ y ≤ m, P' y = p₁ y ∧ Q' y = q₁ y := fun y hy => ⟨if_pos hy, if_pos hy⟩
  have hhigh : ∀ y, m ≤ y → P' y = p y ∧ Q' y = q y := fun y hy => by
    rcases hy.eq_or_lt with rfl | h'
    · exact ⟨(if_pos le_rfl).trans hp₁m, (if_pos le_rfl).trans hq₁m⟩
    · exact ⟨if_neg (not_le.2 h'), if_neg (not_le.2 h')⟩
  have hregion : ∀ (R : ℝ → ℝ → ℝ → Prop),
      {z : Space | z 1 ∈ Icc a b ∧ R (z 0) (P' (z 1)) (Q' (z 1))} =
        {z : Space | z 1 ∈ Icc a m ∧ R (z 0) (p₁ (z 1)) (q₁ (z 1))} ∪
          {z : Space | z 1 ∈ Icc m b ∧ R (z 0) (p (z 1)) (q (z 1))} := fun R => Set.ext fun z => by
    constructor
    · rintro ⟨hy, hR⟩
      rcases le_total (z 1) m with hm' | hm'
      · rw [(hlow _ hm').1, (hlow _ hm').2] at hR
        exact .inl ⟨⟨hy.1, hm'⟩, hR⟩
      · rw [(hhigh _ hm').1, (hhigh _ hm').2] at hR
        exact .inr ⟨⟨hm', hy.2⟩, hR⟩
    · rintro (⟨hy, hR⟩ | ⟨hy, hR⟩)
      · rw [← (hlow _ hy.2).1, ← (hlow _ hy.2).2] at hR
        exact ⟨⟨hy.1, hy.2.trans hmb.le⟩, hR⟩
      · rw [← (hhigh _ hy.1).1, ← (hhigh _ hy.1).2] at hR
        exact ⟨⟨ham.trans hy.1, hy.2⟩, hR⟩
  have hlev : ∀ (R : ℝ → ℝ → ℝ → Prop), ∀ z ∈ P.ribbonSet, z 1 = m →
      (z ∈ {z : Space | z 1 ∈ Icc a m ∧ R (z 0) (p₁ (z 1)) (q₁ (z 1))} ↔
        z ∈ {z : Space | z 1 ∈ Icc m b ∧ R (z 0) (p (z 1)) (q (z 1))}) := fun R z _ hz => by
    simp [hz, hp₁m, hq₁m, ham, hmb.le]
  refine ⟨P', Q', hwall hp hp₁c hp₁m, hwall hq hq₁c hq₁m, fun y hy => ?_, fun z hz hy => ?_,
    ?_, ?_, ?_⟩
  · rcases le_total y m with hym | hym
    · rw [(hlow y hym).1, (hlow y hym).2]
      exact hpq₁ y ⟨hy.1, hym⟩
    · rw [(hhigh y hym).1, (hhigh y hym).2]
      exact hpq y ⟨hym, hy.2⟩
  · rcases le_total (z 1) m with hym | hym
    · rw [(hlow _ hym).1, (hlow _ hym).2]
      have hzS : z ∈ Sm := ⟨hy.1, hym⟩
      rcases hz with hz | hz
      · have hz' : z ∈ (P.restrict Sm).ribbonSet := by
          rw [restrict_ribbonSet]; exact ⟨hz, hzS⟩
        rw [hδ.2.2.1, mem_iUnion] at hz'
        obtain ⟨i, y, hyi, rfl⟩ := hz'
        rw [hheight i y hyi]
        obtain ⟨hne, hne'⟩ := hδne i
        constructor
        · rcases lt_or_gt_of_ne hne with h' | h'
          exacts [((hp₁' i y hyi).1 h').ne, ((hp₁' i y hyi).2 h').ne']
        · rcases lt_or_gt_of_ne hne' with h' | h'
          exacts [((hq₁' i y hyi).1 h').ne, ((hq₁' i y hyi).2 h').ne']
      · obtain ⟨c, hc, x, rfl⟩ := mem_iUnion₂.1 hz
        exact absurd (show c ∈ (P.restrict Sm).coupons from ⟨hc, x, hzS⟩)
          (eq_empty_iff_forall_notMem.1 hQ c)
    · rw [(hhigh _ hym).1, (hhigh _ hym).2]
      exact havoid z hz ⟨hym, hy.2⟩
  · rw [hregion fun u v _ => u < v]
    obtain ⟨hs, hc⟩ := hpart (e := l.get) il {z | z 1 ∈ Icc a m ∧ z 0 < p₁ (z 1)}
      (fun z hz => hz.1) hgl fun i y hy => by
        show δ i y 1 ∈ Icc a m ∧ δ i y 0 < p₁ (δ i y 1) ↔ _
        rw [hheight i y hy, and_iff_right hy, mem_range, (hclass i).1]
        exact ⟨fun h' => (lt_or_gt_of_ne (hδne i).1).resolve_right fun h'' =>
          (((hp₁' i y hy).2 h'').trans h').false, (hp₁' i y hy).1⟩
    exact hl.glue_below hc hs (fun i j hij => hord _ _ hij) ham hmb.le (fun z hz => hz.1.2)
      (fun z hz => hz.1.1) (hlev fun u v _ => u < v) fun j d hd he => hgl j ▸ hend _ d hd he
  · rw [hregion fun u v w => v < u ∧ u < w]
    obtain ⟨hs, hc⟩ := hpart (e := g.src.get) im
      {z | z 1 ∈ Icc a m ∧ p₁ (z 1) < z 0 ∧ z 0 < q₁ (z 1)} (fun z hz => hz.1) hgm fun i y hy => by
        show δ i y 1 ∈ Icc a m ∧ p₁ (δ i y 1) < δ i y 0 ∧ δ i y 0 < q₁ (δ i y 1) ↔ _
        rw [hheight i y hy, and_iff_right hy, mem_range, (hclass i).2.1]
        exact ⟨fun h' => ⟨(lt_or_gt_of_ne (hδne i).1).resolve_left fun h'' =>
            (((hp₁' i y hy).1 h'').trans h'.1).false,
          (lt_or_gt_of_ne (hδne i).2).resolve_right fun h'' =>
            (((hq₁' i y hy).2 h'').trans h'.2).false⟩,
          fun h' => ⟨(hp₁' i y hy).2 h'.1, (hq₁' i y hy).1 h'.2⟩⟩
    exact hm.extend_below hc hs
      (fun i j hij => hord _ _ (show (l.length + (i : ℕ)) < l.length + j by
        have : (i : ℕ) < j := hij
        omega)) ham (fun z hz => hz.1.2) (fun z hz => hz.1.1)
      (hlev fun u v w => v < u ∧ u < w) fun j d hd he => hgm j ▸ hend _ d hd he
  · rw [hregion fun u _ w => w < u]
    obtain ⟨hs, hc⟩ := hpart (e := r.get) ir {z | z 1 ∈ Icc a m ∧ q₁ (z 1) < z 0}
      (fun z hz => hz.1) hgr fun i y hy => by
        show δ i y 1 ∈ Icc a m ∧ q₁ (δ i y 1) < δ i y 0 ↔ _
        rw [hheight i y hy, and_iff_right hy, mem_range, (hclass i).2.2]
        exact ⟨fun h' => (lt_or_gt_of_ne (hδne i).2).resolve_left fun h'' =>
          (((hq₁' i y hy).1 h'').trans h').false, (hq₁' i y hy).2⟩
    exact hr.glue_below hc hs (fun i j hij => hord _ _
      (show (l.length + n + (i : ℕ)) < l.length + n + j by
        have : (i : ℕ) < j := hij
        omega)) ham hmb.le (fun z hz => hz.1.2) (fun z hz => hz.1.1)
      (hlev fun u _ w => w < u) fun j d hd he => hgr j ▸ hend _ d hd he

/-- A picture of a word up to a level and of a second word above it shows the two words. -/
theorem IsWordPicture.append {w w' : List (SlicedTangle.Slice κ Coupon)}
    {s t u : List (TangleEnd κ)} (h : IsWordPicture P w s a m)
    (hw : SlicedTangle.IsPath s w t) (h' : IsWordPicture P w' t m b)
    (hw' : SlicedTangle.IsPath t w' u) (ham : a < m) (hmb : m < b)
    (hends : HasEnds P {z ∈ P.ribbonSet | z 1 = m} t) : IsWordPicture P (w ++ w') s a b := by
  induction w generalizing s a with
  | cons x w ih =>
    obtain ⟨c, hc, hx, hrest⟩ := h
    exact ⟨c, ⟨hc.1, hc.2.trans hmb⟩, hx, ih hrest hw.2 hc.2⟩
  | nil =>
    obtain rfl : s = t := hw
    cases w' with
    | cons y w' =>
      obtain ⟨c, hc, hy, hrest⟩ := h'
      have hsrc : y.src = s := hw'.1
      subst hsrc
      exact ⟨c, ⟨ham.trans hc.1, hc.2⟩, hy.extend_below ham.le hc.1 h hends, hrest⟩
    | nil =>
      show IsVertical _ _ _ _
      obtain ⟨hQ, δ, hδ, hord⟩ := h
      have hmono : StrictMono fun i => δ i m 0 := fun i j hij => hord i j hij m ⟨ham.le, le_rfl⟩
      have hrange : range (δ · m) = {z ∈ P.ribbonSet | z 1 = m} := by
        have h1 := hδ.ribbonSet_level m
        rw [restrict_ribbonSet] at h1
        refine Eq.trans ?_ (h1.symm.trans (Set.ext fun z => ⟨fun h => ⟨h.1.1, h.2⟩, fun h =>
          ⟨⟨h.1, show z 1 ∈ Icc a m from ⟨ham.le.trans_eq h.2.symm, h.2.le⟩⟩, h.2⟩⟩))
        simp [mem_Icc, ham.le]
      have := IsVertical.glue_below h' hQ hδ hord ham.le hmb.le (fun z hz => hz.2)
        (fun z hz => hz.1) (fun z _ hz => by simp [hz, ham.le, hmb.le])
        fun j d hd he => isEnd_of_hasEnds hends hmono hrange j hd he
      rwa [show {z : Space | z 1 ∈ Icc a m} ∪ {z | z 1 ∈ Icc m b} = {z | z 1 ∈ Icc a b} from
        Set.ext fun z => by
          rw [mem_union, mem_ofPred_eq, mem_ofPred_eq, mem_ofPred_eq, ← mem_union,
            Icc_union_Icc_eq_Icc ham.le hmb.le]] at this

/-- What a picture shows between two heights is shown by its part in a slab around them. -/
theorem isWordPicture_restrict_iff {A B : ℝ} {w : List (SlicedTangle.Slice κ Coupon)}
    {s : List (TangleEnd κ)} (hA : A ≤ a) (hB : b ≤ B) :
    IsWordPicture (P.restrict {z | z 1 ∈ Icc A B}) w s a b ↔ IsWordPicture P w s a b := by
  induction w generalizing s a with
  | nil =>
    show IsVertical _ _ _ _ ↔ IsVertical _ _ _ _
    rw [RibbonPicture.restrict_restrict P (U := {z : Space | z 1 ∈ Icc A B})
      fun z hz => ⟨hA.trans hz.1, hz.2.trans hB⟩]
  | cons x w ih =>
    refine exists_congr fun c => and_congr_right fun hc =>
      and_congr ?_ (ih (hA.trans hc.1.le))
    have hsub : ∀ z : Space, z 1 ∈ Icc a c → z 1 ∈ Icc A B := fun z hz =>
      ⟨hA.trans hz.1, hz.2.trans (hc.2.le.trans hB)⟩
    have hpts : ∀ z : Space, z 1 ∈ Icc a c →
        (z ∈ (P.restrict {z | z 1 ∈ Icc A B}).points ↔ z ∈ P.points) := fun z hz => by
      refine ⟨fun h => RibbonPicture.points_restrict_subset P _ h, ?_⟩
      rintro (⟨d, hd, rfl⟩ | h)
      · exact .inl ⟨d, ⟨hd, hsub _ hz⟩, rfl⟩
      · obtain ⟨q, hq, p, rfl⟩ := mem_iUnion₂.1 h
        exact .inr (mem_iUnion₂.2 ⟨q, ⟨hq, p, hsub _ hz⟩, p, rfl⟩)
    refine exists_congr fun p => exists_congr fun q => and_congr_right fun _ =>
      and_congr_right fun _ => and_congr_right fun _ => and_congr ?_ ?_
    · exact ⟨fun h z hz hy => h z ((hpts z hy).2 hz) hy,
        fun h z hz hy => h z ((hpts z hy).1 hz) hy⟩
    · rw [RibbonPicture.restrict_restrict P (U := {z : Space | z 1 ∈ Icc A B})
          fun z hz => hsub z hz.1,
        RibbonPicture.restrict_restrict P (U := {z : Space | z 1 ∈ Icc A B})
          fun z hz => hsub z hz.1,
        RibbonPicture.restrict_restrict P (U := {z : Space | z 1 ∈ Icc A B})
          fun z hz => hsub z hz.1]

end Canon.Skein

end
