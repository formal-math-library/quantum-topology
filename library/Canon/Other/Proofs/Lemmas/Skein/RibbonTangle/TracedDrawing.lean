import Canon.Other.Proofs.Knot.Tangle.NumberedDiagram
import Canon.Other.Proofs.Lemmas.Skein.RibbonDrawing.Component
import Canon.Other.Proofs.Lemmas.Skein.RibbonLinking.DrawingCrossings
import Canon.Other.Proofs.Lemmas.Skein.RibbonTangle.TracedStrand

/-!
# A drawing without coupons is traced along its link

When a link in general position runs along the ribbons of a drawing without coupons, the word of
the drawing is traced along the link: the points of a line are those of the link at its height,
each crossing lies in the slab of its slice, these are all the double points, and the labels at a
crossing are the colours of the two components there.

## Main results

* `Canon.Skein.RunsOnRibbons.exists_traced`
-/

noncomputable section

open Set Filter
open scoped Manifold ContDiff Topology

namespace Canon.Skein

open SlicedTangle

universe u

private abbrev E := EuclideanSpace ℝ (Fin 3)

variable {κ : Type u}

/-- The pair of colours is that of the components through a pair of points. -/
def IsLabelAt (L : Link) (c : Fin L.numComponents → κ) (a : κ × κ) (y : E × E) : Prop :=
  ∀ i u j w, L.curve i u = y.1 → L.curve j w = y.2 → a = (c i, c j)

namespace RunsOnRibbons

variable {L : Link} {c : Fin L.numComponents → κ} {P : SpacePicture κ (NoCoupon κ)}
  (h : RunsOnRibbons L c P) {U : Set E} {a b : ℝ}

omit h in
private lemma tracedStrands_ofFn : ∀ {l : List (TangleEnd κ)} (f g : Fin l.length → E),
    (∀ k : Fin l.length, L.Moves (l.get k).2 (f k) (g k)) →
      TracedStrands L l (List.ofFn f) (List.ofFn g)
  | [], _, _, _ => .nil
  | _ :: l, f, g, hk => by
    show TracedStrands L _ (List.ofFn (n := l.length + 1) f) (List.ofFn (n := l.length + 1) g)
    rw [List.ofFn_succ, List.ofFn_succ]
    exact .cons (hk ⟨0, Nat.succ_pos _⟩) (tracedStrands_ofFn _ _ fun k => hk k.succ)

include h

/-- Vertical strands without double point are traced. -/
private lemma exists_tracedStrands {s : List (TangleEnd κ)} (hab : a < b)
    (hP : IsVertical (P.restrict U) s a b)
    (hsimple : ∀ z ∈ (P.restrict U).ribbonSet, L.IsSimplePoint z) :
    ∃ A B, IsLineOf (P.restrict U).ribbonSet a A ∧ IsLineOf (P.restrict U).ribbonSet b B ∧
      TracedStrands L s A B := by
  obtain ⟨-, γ, hs, hord⟩ := hP
  have la : a ∈ Icc a b := left_mem_Icc.2 hab.le
  have lb : b ∈ Icc a b := right_mem_Icc.2 hab.le
  refine ⟨_, _, isLineOf_ofFn hs _root_.id a (fun _ => la) (fun i _ => ⟨i, rfl⟩)
      (fun k k' hk => hord k k' hk a la),
    isLineOf_ofFn hs _root_.id b (fun _ => lb) (fun i _ => ⟨i, rfl⟩)
      (fun k k' hk => hord k k' hk b lb),
    tracedStrands_ofFn _ _ fun k => .inr (h.dirLeads hs hab le_rfl le_rfl fun y hy => ?_)⟩
  exact hsimple _ (hs.2.2.1 ▸ mem_iUnion.2 ⟨k, y, Ioo_subset_Icc_self hy, rfl⟩)

/-- The two strands of a crossing turn as the order of the strands says. -/
private lemma turnsLeft (hL : L.IsGeneric) {e : Fin 2 → TangleEnd κ} {γ : Fin 2 → ℝ → E} {m : ℝ}
    (hs : IsStrands (P.restrict U) e (fun _ => a) (fun _ => b) γ) (hm : m ∈ Ioo a b)
    (habove : ∀ t ∈ Ioc m b, γ 1 t 0 < γ 0 t 0)
    (hmeet : γ 0 m 0 = γ 1 m 0) (hne : γ 0 m ≠ γ 1 m) :
    L.TurnsLeft (e 0).2 (e 1).2 (γ 0 m) (γ 1 m) := by
  intro i u j w hu hw
  have hD := ((h.hasDerivAt_position hs (k := 0) hm hu).sub
    (h.hasDerivAt_position hs (k := 1) hm hw)).hasDerivWithinAt (s := Ioi m)
  set D := deriv (L.curve i) u 0 / deriv (L.curve i) u 1 -
    deriv (L.curve j) w 0 / deriv (L.curve j) w 1 with hDdef
  have hD0 : 0 ≤ D := by
    refine ge_of_tendsto ((hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).1 hD) ?_
    filter_upwards [Ioo_mem_nhdsGT hm.2] with t ht
    rw [slope_def_field]
    refine div_nonneg ?_ (sub_pos.2 ht.1).le
    have := habove t ⟨ht.1, ht.2.le⟩
    simp only [Pi.sub_apply]
    linarith
  obtain ⟨-, hi⟩ := h.colour_and_climb hs hm hu
  obtain ⟨-, hj⟩ := h.colour_and_climb hs hm hw
  have hx : Link.planeCross (deriv (L.shadow i) u) (deriv (L.shadow j) w) ≠ 0 := by
    have hshu : L.shadow i u = L.shadow j w := by
      refine Prod.ext ?_ ?_
      · show L.curve i u 0 = L.curve j w 0
        rw [hu, hw, hmeet]
      · show L.curve i u 1 = L.curve j w 1
        rw [hu, hw, hs.2.1 0 m (Ioo_subset_Icc_self hm), hs.2.1 1 m (Ioo_subset_Icc_self hm)]
    have eu : u = Int.fract u + (⌊u⌋ : ℤ) := (Int.fract_add_floor u).symm
    have ew : w = Int.fract w + (⌊w⌋ : ℤ) := (Int.fract_add_floor w).symm
    rw [eu, ew, L.shadow_add_int, L.shadow_add_int] at hshu
    rw [eu, ew, L.deriv_shadow_add_int, L.deriv_shadow_add_int]
    refine hL.transverse (i, Int.fract u) (j, Int.fract w) ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
      ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩ (fun e => hne ?_) hshu
    obtain ⟨rfl, e⟩ := Prod.ext_iff.1 e
    rw [← hu, ← hw, eu, ew, L.curve_add_int, L.curve_add_int]
    exact congrArg _ e
  have hni : deriv (L.curve i) u 1 ≠ 0 := by
    cases hb : (e 0).2 <;> rw [hb] at hi
    exacts [ne_of_lt hi, ne_of_gt hi]
  have hnj : deriv (L.curve j) w 1 ≠ 0 := by
    cases hb : (e 1).2 <;> rw [hb] at hj
    exacts [ne_of_lt hj, ne_of_gt hj]
  have hcross : Link.planeCross (deriv (L.shadow i) u) (deriv (L.shadow j) w) =
      deriv (L.curve i) u 1 * deriv (L.curve j) w 1 * D := by
    rw [L.deriv_shadow, L.deriv_shadow, Link.planeCross, hDdef]
    field_simp
  rw [hcross] at hx ⊢
  have hDpos : 0 < D := hD0.lt_of_ne fun e => hx (by rw [← e, mul_zero])
  cases hb : (e 0).2 <;> cases hb' : (e 1).2 <;> rw [hb] at hi <;> rw [hb'] at hj <;>
    simp only [Bool.false_eq_true, Bool.true_eq_false, if_false, if_true, cond_true, cond_false]
      at hi hj ⊢
  · exact mul_pos (mul_pos_of_neg_of_neg hi hj) hDpos
  · exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hi hj) hDpos
  · exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hi hj) hDpos
  · exact mul_pos (mul_pos hi hj) hDpos

/-- The elementary tangle of a slice has at most its crossing and is traced if no other of its
points is a double point. -/
private lemma exists_tracedMiddle (hL : L.IsGeneric) {g : Generator κ (NoCoupon κ)} (hab : a < b)
    (hP : IsElementary (P.restrict U) a b g) :
    ∃ Y : List (E × E), Y.length ≤ 1 ∧
      (∀ y ∈ Y, y.1 1 ∈ Ioo a b ∧ y.2 1 = y.1 1 ∧ y.1 ∈ U ∧ y.2 ∈ U) ∧
      (∀ z ∈ (P.restrict U).points, ∀ z' ∈ (P.restrict U).points,
        z 0 = z' 0 → z 1 = z' 1 → z ≠ z' → ∃ y ∈ Y, z = y.1 ∨ z = y.2) ∧
      List.Forall₂ (IsLabelAt L c)
        ((⟨[], g, []⟩ : Slice κ (NoCoupon κ)).crossingLabels).toList Y ∧
      ((∀ z ∈ (P.restrict U).ribbonSet, (∀ y ∈ Y, z ≠ y.1 ∧ z ≠ y.2) → L.IsSimplePoint z) →
        ∃ A B, IsLineOf (P.restrict U).ribbonSet a A ∧ IsLineOf (P.restrict U).ribbonSet b B ∧
          TracedGenerator L g A B Y ∧ A.length = g.src.length) := by
  have hfirst : ∀ {γ : Fin 2 → ℝ → E} {y : ℝ}, γ 0 y 0 < γ 1 y 0 →
      ∀ k k' : Fin 2, k < k' → γ (_root_.id k) y 0 < γ (_root_.id k') y 0 := fun h k k' hk => by
    fin_cases k <;> fin_cases k' <;> first | exact h | simp at hk
  by_cases hg : ∀ x y o, g ≠ .crossing x y o
  · refine ⟨[], zero_le_one, by simp, fun z hz z' hz' h0 h1 hne =>
      absurd (RibbonLinking.eq_of_isElementary hP hg hz hz' h0 h1) hne, ?_, fun hsimple => ?_⟩
    · cases g with
      | crossing x y o => exact absurd rfl (hg x y o)
      | coupon box => exact nomatch box
      | _ => exact .nil
    cases g with
    | crossing x y o => exact absurd rfl (hg x y o)
    | coupon box => exact nomatch box
    | cup x =>
      obtain ⟨-, γ, m, hm, hs, he, hord⟩ := hP
      have lb : b ∈ Icc m b := right_mem_Icc.2 hm.2.le
      have hsim : ∀ k, ∀ y ∈ Icc m b, L.IsSimplePoint (γ k y) := fun k y hy =>
        hsimple _ (hs.2.2.1 ▸ mem_iUnion.2 ⟨k, y, hy, rfl⟩) (by simp)
      refine ⟨[], _, ⟨List.Pairwise.nil, fun z => ?_⟩, isLineOf_ofFn hs _root_.id b (fun _ => lb)
        (fun i _ => ⟨i, rfl⟩) (hfirst (hord b ⟨hm.2, le_rfl⟩)), ⟨γ 0 b, γ 1 b, rfl, rfl, rfl,
        fun e => (hord b ⟨hm.2, le_rfl⟩).ne (congrArg (· 0) e), ?_⟩, rfl⟩
      · simp only [List.not_mem_nil, false_iff, not_and]
        intro hz e
        rw [hs.2.2.1] at hz
        obtain ⟨i, y, hy, rfl⟩ := mem_iUnion.1 hz
        rw [hs.2.1 i y hy] at e
        linarith [hy.1, hm.1]
      · have h0 := h.dirLeads hs (k := 0) hm.2 le_rfl le_rfl fun y hy =>
          hsim 0 y (Ioo_subset_Icc_self hy)
        have h1 := (h.dirLeads hs (k := 1) hm.2 le_rfl le_rfl fun y hy =>
          hsim 1 y (Ioo_subset_Icc_self hy)).symm
        simp [TangleEnd.flip] at h0 h1
        rw [← he] at h1
        exact h1.trans h0 (hsim 0 m (left_mem_Icc.2 hm.2.le))
    | cap x =>
      obtain ⟨-, γ, m, hm, hs, he, hord⟩ := hP
      have la : a ∈ Icc a m := left_mem_Icc.2 hm.1.le
      have hsim : ∀ k, ∀ y ∈ Icc a m, L.IsSimplePoint (γ k y) := fun k y hy =>
        hsimple _ (hs.2.2.1 ▸ mem_iUnion.2 ⟨k, y, hy, rfl⟩) (by simp)
      refine ⟨_, [], isLineOf_ofFn hs _root_.id a (fun _ => la) (fun i _ => ⟨i, rfl⟩)
        (hfirst (hord a ⟨le_rfl, hm.1⟩)), ⟨List.Pairwise.nil, fun z => ?_⟩, ⟨γ 0 a, γ 1 a, rfl, rfl,
        rfl, fun e => (hord a ⟨le_rfl, hm.1⟩).ne (congrArg (· 0) e), ?_⟩, rfl⟩
      · simp only [List.not_mem_nil, false_iff, not_and]
        intro hz e
        rw [hs.2.2.1] at hz
        obtain ⟨i, y, hy, rfl⟩ := mem_iUnion.1 hz
        rw [hs.2.1 i y hy] at e
        linarith [hy.2, hm.2]
      · have h0 := h.dirLeads hs (k := 0) hm.1 le_rfl le_rfl fun y hy =>
          hsim 0 y (Ioo_subset_Icc_self hy)
        have h1 := (h.dirLeads hs (k := 1) hm.1 le_rfl le_rfl fun y hy =>
          hsim 1 y (Ioo_subset_Icc_self hy)).symm
        simp [TangleEnd.flip] at h0 h1
        rw [← he] at h1
        exact h0.trans h1 (hsim 0 m (right_mem_Icc.2 hm.1.le))
  push Not at hg
  obtain ⟨x, x', o, rfl⟩ := hg
  obtain ⟨hc, γ, m, hm, hs, hbelow, habove, hmeet, hover⟩ := hP
  have hmI : m ∈ Icc a b := Ioo_subset_Icc_self hm
  have hne : γ 0 m ≠ γ 1 m := fun e => by
    cases o <;> simp only [cond_true, cond_false, e] at hover <;> exact lt_irrefl _ hover
  have hU : ∀ k, γ k m ∈ U := fun k => (mem_region hs hmI).2
  refine ⟨[if o then (γ 0 m, γ 1 m) else (γ 1 m, γ 0 m)], le_rfl, ?_, ?_, ?_, fun hsimple => ?_⟩
  · simp only [List.mem_singleton, forall_eq]
    cases o <;> simp [hs.2.1 _ m hmI, hm.1, hm.2, hU]
  · intro z hz z' hz' h0 h1 hzz
    obtain ⟨i, hi, ei⟩ := RibbonLinking.exists_strand_eq hc hs hz
    obtain ⟨j, -, ej⟩ := RibbonLinking.exists_strand_eq hc hs hz'
    rw [← h1] at ej
    have hij : i ≠ j := fun e => hzz (by rw [← ei, ← ej, e])
    have hx : γ i (z 1) 0 = γ j (z 1) 0 := by rw [ei, ej, h0]
    have hzm : z 1 = m := by
      by_contra hne'
      rcases lt_or_gt_of_ne hne' with hlt | hlt
      · have := hbelow _ ⟨hi.1, hlt⟩
        fin_cases i <;> fin_cases j <;> simp at hij hx <;> linarith
      · have := habove _ ⟨hlt, hi.2⟩
        fin_cases i <;> fin_cases j <;> simp at hij hx <;> linarith
    rw [hzm] at ei
    refine ⟨_, List.mem_singleton_self _, ?_⟩
    fin_cases i <;> cases o <;> simp at ei ⊢ <;> simp [ei]
  · refine .cons ?_ .nil
    intro i u j w hu hw
    have key : ∀ {i j : Fin L.numComponents} {u w : ℝ}, L.curve i u = γ 0 m → L.curve j w = γ 1 m →
        (x.1, x'.1) = (c i, c j) := fun hu hw => by
      rw [(h.colour_and_climb hs hm hu).1, (h.colour_and_climb hs hm hw).1]
      rfl
    cases o <;> simp at hu hw ⊢
    · have := Prod.mk.injEq .. ▸ key hw hu
      exact ⟨this.2, this.1⟩
    · exact Prod.mk.injEq .. ▸ key hu hw
  have la : a ∈ Icc a b := left_mem_Icc.2 hab.le
  have lb : b ∈ Icc a b := right_mem_Icc.2 hab.le
  have hrun : ∀ k u v, u < v → a ≤ u → v ≤ b → m ∉ Ioo u v →
      L.DirLeads (![x, x'] k).2 (γ k u) (γ k v) := fun k u v huv hu hv hmm =>
    h.dirLeads hs huv hu hv fun y hy => by
      have hyI : y ∈ Icc a b := ⟨hu.trans hy.1.le, hy.2.le.trans hv⟩
      refine hsimple _ (hs.2.2.1 ▸ mem_iUnion.2 ⟨k, y, hyI, rfl⟩) ?_
      simp only [List.mem_singleton, forall_eq]
      have : ∀ k', γ k y ≠ γ k' m := fun k' e => hmm (by
        have := congrArg (fun p : E => p 1) e
        simp only [hs.2.1 _ y hyI, hs.2.1 _ m hmI] at this
        exact this ▸ hy)
      cases o <;> exact ⟨this _, this _⟩
  refine ⟨_, _, isLineOf_ofFn hs _root_.id a (fun _ => la) (fun i _ => ⟨i, rfl⟩)
      (hfirst (hbelow a ⟨le_rfl, hm.1⟩)),
    isLineOf_ofFn hs ![1, 0] b (fun _ => lb)
      (fun i _ => ⟨![1, 0] i, by fin_cases i <;> rfl⟩) (fun k k' hk => ?_),
    ⟨γ 0 a, γ 1 a, γ 0 b, γ 1 b, γ 0 m, γ 1 m, rfl, rfl, rfl, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_, ?_⟩,
    rfl⟩
  · fin_cases k <;> fin_cases k' <;> first | exact habove b ⟨hm.2, le_rfl⟩ | simp at hk
  · exact hrun 0 a m hm.1 le_rfl hm.2.le (fun e => lt_irrefl _ e.2)
  · exact hrun 0 m b hm.2 hm.1.le le_rfl (fun e => lt_irrefl _ e.1)
  · exact hrun 1 a m hm.1 le_rfl hm.2.le (fun e => lt_irrefl _ e.2)
  · exact hrun 1 m b hm.2 hm.1.le le_rfl (fun e => lt_irrefl _ e.1)
  · exact Prod.ext hmeet ((hs.2.1 0 m hmI).trans (hs.2.1 1 m hmI).symm)
  · cases o <;> simpa using hover
  · exact turnsLeft h hL hs hm habove hmeet hne

/-- A slice of a drawing is traced. -/
private lemma exists_tracedSlice (hL : L.IsGeneric) {x : Slice κ (NoCoupon κ)} (hab : a < b)
    (hP : IsSlice P x a b) :
    ∃ A B Y, IsLineOf P.ribbonSet a A ∧ IsLineOf P.ribbonSet b B ∧ TracedSlice L x A B Y ∧
      Y.length ≤ 1 ∧ (∀ y ∈ Y, y.1 1 ∈ Ioo a b) ∧
      (∀ i u, L.IsDoublePoint (i, u) → L.curve i u 1 ∈ Icc a b →
        ∃ y ∈ Y, L.curve i u = y.1 ∨ L.curve i u = y.2) ∧
      List.Forall₂ (IsLabelAt L c) x.crossingLabels.toList Y ∧ A.length = x.src.length := by
  obtain ⟨p, q, -, -, hpq, hwall, hl, hg, hr⟩ := hP
  obtain ⟨xl, g, xr⟩ := x
  obtain ⟨Y, hlen, hY, hcover, hlab, hmid⟩ := exists_tracedMiddle h hL hab hg
  set U := {z : E | z 1 ∈ Icc a b ∧ p (z 1) < z 0 ∧ z 0 < q (z 1)} with hUdef
  have hpts : ∀ z ∈ L.image, z ∈ P.points := fun z hz => .inl (h.image ▸ hz)
  have hall : ∀ i u, L.IsDoublePoint (i, u) → L.curve i u 1 ∈ Icc a b →
      ∃ y ∈ Y, L.curve i u = y.1 ∨ L.curve i u = y.2 := fun i u hd hu => by
    obtain ⟨z', hz', hne, h0, h1⟩ := hd.exists_other
    rcases RibbonLinking.eq_or_mem_middle hwall hl hr (hpts _ (mem_iUnion.2 ⟨i, u, rfl⟩))
      (hpts z' hz') hu h0.symm h1.symm with e | ⟨hm, hm'⟩
    · exact absurd e hne.symm
    · exact hcover _ hm _ hm' h0.symm h1.symm hne.symm
  have hsimple : ∀ z : E, z 1 ∈ Icc a b → (∀ y ∈ Y, z ≠ y.1 ∧ z ≠ y.2) → L.IsSimplePoint z := by
    rintro _ hz hne i u rfl hd
    obtain ⟨y, hy, e | e⟩ := hall i u hd hz
    exacts [(hne y hy).1 e, (hne y hy).2 e]
  have mem : ∀ {V : Set E} {z : E}, z ∈ (P.restrict V).ribbonSet ↔ z ∈ P.ribbonSet ∧ z ∈ V :=
    fun {V z} => ⟨fun ⟨d, hd, e⟩ => ⟨⟨d, hd.1, e⟩, e ▸ hd.2⟩,
      fun ⟨⟨d, hd, e⟩, hz⟩ => by
      subst e
      exact ⟨d, ⟨hd, hz⟩, rfl⟩⟩
  obtain ⟨Al, Bl, al, bl, tl⟩ := exists_tracedStrands h hab hl fun z hz =>
    hsimple z (mem.1 hz).2.1 fun y hy => by
      obtain ⟨-, -, h₁, h₂⟩ := hY y hy
      constructor <;> rintro rfl
      exacts [lt_asymm (mem.1 hz).2.2 h₁.2.1, lt_asymm (mem.1 hz).2.2 h₂.2.1]
  obtain ⟨Ar, Br, ar, br, tr⟩ := exists_tracedStrands h hab hr fun z hz =>
    hsimple z (mem.1 hz).2.1 fun y hy => by
      obtain ⟨-, -, h₁, h₂⟩ := hY y hy
      constructor <;> rintro rfl
      exacts [lt_asymm (mem.1 hz).2.2 h₁.2.2, lt_asymm (mem.1 hz).2.2 h₂.2.2]
  obtain ⟨Am, Bm, am, bm, tm, hAm⟩ := hmid fun z hz => hsimple z (mem.1 hz).2.1
  have line : ∀ {y : ℝ} {A₁ A₂ A₃ : List E}, y ∈ Icc a b →
      IsLineOf (P.restrict {z | z 1 ∈ Icc a b ∧ z 0 < p (z 1)}).ribbonSet y A₁ →
      IsLineOf (P.restrict U).ribbonSet y A₂ →
      IsLineOf (P.restrict {z | z 1 ∈ Icc a b ∧ q (z 1) < z 0}).ribbonSet y A₃ →
      IsLineOf P.ribbonSet y (A₁ ++ (A₂ ++ A₃)) := by
    intro y A₁ A₂ A₃ hy g₁ g₂ g₃
    have k₁ : ∀ z ∈ A₁, z 1 = y ∧ z 0 < p y := fun z hz => by
      obtain ⟨hz, e⟩ := (g₁.2 z).1 hz
      exact ⟨e, e ▸ (mem.1 hz).2.2⟩
    have k₂ : ∀ z ∈ A₂, p y < z 0 ∧ z 0 < q y := fun z hz => by
      obtain ⟨hz, e⟩ := (g₂.2 z).1 hz
      exact e ▸ (mem.1 hz).2.2
    have k₃ : ∀ z ∈ A₃, q y < z 0 := fun z hz => by
      obtain ⟨hz, e⟩ := (g₃.2 z).1 hz
      exact e ▸ (mem.1 hz).2.2
    refine ⟨List.pairwise_append.2 ⟨g₁.1, List.pairwise_append.2 ⟨g₂.1, g₃.1,
        fun z hz z' hz' => ?_⟩,
      fun z hz z' hz' => ?_⟩, fun z => ?_⟩
    · exact (k₂ z hz).2.trans (k₃ z' hz')
    · rcases List.mem_append.1 hz' with hz' | hz'
      · exact (k₁ z hz).2.trans (k₂ z' hz').1
      · exact ((k₁ z hz).2.trans (hpq y hy)).trans (k₃ z' hz')
    · simp only [List.mem_append, g₁.2, g₂.2, g₃.2, mem]
      constructor
      · rintro (⟨⟨h', -⟩, e⟩ | ⟨⟨h', -⟩, e⟩ | ⟨⟨h', -⟩, e⟩) <;> exact ⟨h', e⟩
      · rintro ⟨hz, rfl⟩
        obtain ⟨hp', hq'⟩ := hwall z (.inl hz) hy
        rcases lt_or_gt_of_ne hp' with h₁ | h₁
        · exact .inl ⟨⟨hz, hy, h₁⟩, rfl⟩
        rcases lt_or_gt_of_ne hq' with h₂ | h₂
        · exact .inr (.inl ⟨⟨hz, hy, h₁, h₂⟩, rfl⟩)
        · exact .inr (.inr ⟨⟨hz, hy, h₂⟩, rfl⟩)
  refine ⟨_, _, Y, line (left_mem_Icc.2 hab.le) al am ar, line (right_mem_Icc.2 hab.le) bl bm br,
    ⟨fun z hz => ?_, Al, Am, Ar, Bl, Bm, Br, rfl, rfl, tl, tr, tm⟩, hlen, fun y hy => (hY y hy).1,
    hall, hlab, by simp [Slice.src, tl.length.1, tr.length.1, hAm]⟩
  rcases List.mem_append.1 hz with hz | hz
  · obtain ⟨-, e⟩ := ((line (left_mem_Icc.2 hab.le) al am ar).2 z).1 hz
    refine hsimple z (by rw [e]; exact left_mem_Icc.2 hab.le) fun y hy => ?_
    obtain ⟨hh, hh', -⟩ := hY y hy
    constructor <;> rintro rfl <;> linarith [hh.1]
  · obtain ⟨-, e⟩ := ((line (right_mem_Icc.2 hab.le) bl bm br).2 z).1 hz
    refine hsimple z (by rw [e]; exact right_mem_Icc.2 hab.le) fun y hy => ?_
    obtain ⟨hh, hh', -⟩ := hY y hy
    constructor <;> rintro rfl <;> linarith [hh.2]

/-- **A drawing is traced along the link that runs along its ribbons**: the points of its lines
are the points of the link there, the crossings lie one above another and are all the double
points, and their labels are the colours of the components. -/
theorem exists_traced (hL : L.IsGeneric) :
    ∀ {w : List (Slice κ (NoCoupon κ))} {s : List (TangleEnd κ)} {a : ℝ}, a < b →
      IsPath s w [] → IsWordPicture P w s a b →
      ∃ A X, IsLineOf P.ribbonSet a A ∧ A.length = s.length ∧ Traced L w A [] X ∧
        X.Pairwise (fun y y' => y.1 1 < y'.1 1) ∧ (∀ y ∈ X, a < y.1 1) ∧
        (∀ i u, L.IsDoublePoint (i, u) → L.curve i u 1 ∈ Icc a b →
          ∃ y ∈ X, L.curve i u = y.1 ∨ L.curve i u = y.2) ∧
        List.Forall₂ (IsLabelAt L c) (w.filterMap Slice.crossingLabels) X
  | [], s, a, hab, hw, hP => by
    obtain rfl : s = [] := hw
    obtain ⟨-, γ, hs, -⟩ := hP
    have hempty : ∀ z ∈ P.ribbonSet, z 1 ∉ Icc a b := fun z hz hy => by
      obtain ⟨d, hd, rfl⟩ := hz
      have : d.framed.proj ∈ (P.restrict {z | z 1 ∈ Icc a b}).ribbonSet := ⟨d, ⟨hd, hy⟩, rfl⟩
      rw [hs.2.2.1] at this
      obtain ⟨i, -⟩ := mem_iUnion.1 this
      exact i.elim0
    exact ⟨[], [], ⟨List.Pairwise.nil, fun z => by
      simpa using fun hz e => hempty z hz (by rw [e]; exact left_mem_Icc.2 hab.le)⟩, rfl, .nil _,
        List.Pairwise.nil,
      by simp, fun i u _ hu => absurd hu (hempty _ (h.image ▸ mem_iUnion.2 ⟨i, u, rfl⟩)), .nil⟩
  | x :: w, s, a, hab, hw, hP => by
    obtain ⟨m, hm, hx, hrest⟩ := hP
    obtain ⟨A, B, Y, hA, hB, hT, hlen, hY, hcover, hlab, hlenA⟩ :=
      exists_tracedSlice h hL hm.1 hx
    obtain ⟨B', X, hB', -, hT', hpair, hlow, hcover', hlab'⟩ := exists_traced hL hm.2 hw.2 hrest
    obtain rfl : B = B' := hB.eq hB' fun _ _ => Iff.rfl
    refine ⟨A, Y ++ X, hA, hlenA.trans (congrArg List.length hw.1), .cons hT hT',
        List.pairwise_append.2 ⟨?_, hpair, fun y hy y' hy' =>
      (hY y hy).2.trans (hlow y' hy')⟩, fun y hy => ?_, fun i u hd hu => ?_, ?_⟩
    · rcases Y with _ | ⟨y, _ | ⟨y', Y⟩⟩
      exacts [List.Pairwise.nil, List.pairwise_singleton _ _, absurd hlen (by simp)]
    · rcases List.mem_append.1 hy with hy | hy
      exacts [(hY y hy).1, hm.1.trans (hlow y hy)]
    · rcases le_total (L.curve i u 1) m with hle | hle
      · obtain ⟨y, hy, e⟩ := hcover i u hd ⟨hu.1, hle⟩
        exact ⟨y, List.mem_append_left _ hy, e⟩
      · obtain ⟨y, hy, e⟩ := hcover' i u hd ⟨hle, hu.2⟩
        exact ⟨y, List.mem_append_right _ hy, e⟩
    · rw [show x :: w = [x] ++ w from rfl, List.filterMap_append]
      refine List.rel_append ?_ hlab'
      cases hx' : x.crossingLabels <;> simpa [List.filterMap_cons, hx'] using hlab

end RunsOnRibbons

end Canon.Skein
