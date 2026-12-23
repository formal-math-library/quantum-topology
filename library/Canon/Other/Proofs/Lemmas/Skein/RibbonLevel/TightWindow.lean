import Canon.Other.Proofs.Lemmas.Skein.RibbonLevel.Across
import Canon.Other.Proofs.Lemmas.Skein.RibbonLevel.ClusterWord
import Canon.Other.Proofs.Lemmas.Skein.RibbonLevel.Beside

/-!
# Tight windows round two events

A window of heights that holds two vertices or coupons and no other is tight when it is so short
that none of the segments in it comes near another one: the segments through it stay apart from
each other and from the two events, and the legs of the two events from one another. Then the
levels in the window, with the legs of each event cut at any distance inside, are levels.

## Main definitions

* `Canon.Skein.RibbonLevel.Layout.IsTightWindow`: short windows round two events far apart.
* `Canon.Skein.RibbonLevel.Layout.IsPassing`: a naming of the segments through a window.
-/

noncomputable section

open Set

namespace Canon.Skein.RibbonLevel

universe u v w

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
  {S : Shape κ Coupon}

namespace Layout

variable (L : Layout S)

/-- The segment passes through all heights from `p` to `q`. -/
def Through (p q : ℝ) (k : Fin S.numSegments) : Prop :=
  L.pos (L.lowNode k) 1 ≤ p ∧ q ≤ L.pos (L.highNode k) 1

/-- The names stand for the segments through the window, one for each. -/
structure IsPassing {ι : Type w} (f : ι → Fin S.numSegments) (p q : ℝ) : Prop where
  injective : Function.Injective f
  through_iff : ∀ k, L.Through p q k ↔ ∃ i, f i = k

/-- The window holds the events `a` and `b` and no other, they are not joined, and in it the
segments are far from one another compared with their slopes times its length. -/
structure IsTightWindow (a b : S.EventNode) (p q : ℝ) : Prop where
  neg_one_le : -1 ≤ p
  lt_one : q < 1
  mem_fst : L.height a ∈ Ioo p q
  mem_snd : L.height b ∈ Ioo p q
  eq_or : ∀ c, L.height c ∈ Icc p q → c = a ∨ c = b
  not_joined : ∀ k i, S.node k i = Shape.eventNode a → S.node k (!i) ≠ Shape.eventNode b
  centre_ne : planeCoords (L.pos (Shape.eventNode a)) ≠ planeCoords (L.pos (Shape.eventNode b))
  far : ∀ k k', L.Through p q k → L.Through p q k' → k ≠ k' →
    (q - p) * (8 * (‖slope (L.dir k)‖ + ‖slope (L.dir k')‖)) <
      ‖(L.levelPoint k p p).1 - (L.levelPoint k' p p).1‖
  far_centre : ∀ k, L.Through p q k → ∀ c, (c = a ∨ c = b) → ∀ k' i,
    S.node k' i = Shape.eventNode c →
    (q - p) * (8 * (‖slope (L.dir k)‖ + ‖slope (L.dir k')‖)) <
      ‖(L.levelPoint k (L.height c) (L.height c)).1 - planeCoords (L.pos (Shape.eventNode c))‖
  far_centres : ∀ k i c, (c = a ∨ c = b) → S.node k i = Shape.eventNode c →
    (q - p) * (32 * ‖slope (L.dir k)‖) <
      ‖planeCoords (L.pos (Shape.eventNode a)) - planeCoords (L.pos (Shape.eventNode b))‖

/-- Legs at the event `c`, with different slopes, placed at the height `u` and framed at `s`. -/
structure IsLegs {α : Type w} (c : S.EventNode) (f : α → Fin S.numSegments) (p q u s : ℝ) :
    Prop where
  exists_end : ∀ j, ∃ i, S.node (f j) i = Shape.eventNode c
  injective : Function.Injective fun j => slope (L.dir (f j))
  mem : u ∈ Icc p q
  ne : u ≠ L.height c
  reaches : ∀ j, L.Reaches (f j) s

variable {L} {a b c : S.EventNode} {p q : ℝ}

/-- The place of a leg, from that of its event. -/
theorem levelPoint_fst_eq_centre {k : Fin S.numSegments} (hd : L.dir k 1 ≠ 0) {i : Bool}
    (hk : S.node k i = Shape.eventNode c) (u s : ℝ) :
    (L.levelPoint k u s).1 =
      planeCoords (L.pos (Shape.eventNode c)) + (u - L.height c) • slope (L.dir k) := by
  have e := L.levelPoint_fst_node hd i (L.height c)
  rw [hk, ← L.height_eq] at e
  rw [← e, ← L.levelPoint_fst_sub k u (L.height c) s (L.height c)]
  abel

/-- Two heights in a window are at most its length apart. -/
theorem norm_sub_smul_le {x y : ℝ} (hx : x ∈ Icc p q) (hy : y ∈ Icc p q) (v : ℝ × ℝ) :
    ‖(x - y) • v‖ ≤ (q - p) * ‖v‖ := by
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (abs_le.2 ⟨by linarith [hx.1, hy.2], by linarith [hx.2, hy.1]⟩)
    (norm_nonneg _)

namespace IsTightWindow

theorem symm (h : L.IsTightWindow a b p q) : L.IsTightWindow b a p q :=
  ⟨h.neg_one_le, h.lt_one, h.mem_snd, h.mem_fst, fun c hc => (h.eq_or c hc).symm,
    fun k i hb ha => h.not_joined k (!i) ha (by simpa using hb), h.centre_ne.symm, h.far,
    fun k hk c hc => h.far_centre k hk c hc.symm, fun k i c hc hk => by
      rw [norm_sub_rev]
      exact h.far_centres k i c hc.symm hk⟩

variable (h : L.IsTightWindow a b p q)
include h

theorem lt : p < q := h.mem_fst.1.trans h.mem_fst.2

theorem height_mem (hc : c = a ∨ c = b) : L.height c ∈ Ioo p q := by
  rcases hc with rfl | rfl
  exacts [h.mem_fst, h.mem_snd]

/-- The lower half of the window is a slab. -/
theorem isSlab_fst (hab : L.height a < L.height b) :
    L.IsSlab a p ((L.height a + L.height b) / 2) :=
  ⟨h.neg_one_le, by linarith [h.lt_one, h.mem_fst.2, h.mem_snd.2], h.mem_fst.1, by linarith,
    fun c hc => (h.eq_or c ⟨hc.1, by linarith [hc.2, h.mem_fst.2, h.mem_snd.2]⟩).resolve_right
      fun e => by subst e; linarith [hc.2]⟩

/-- The upper half of the window is a slab. -/
theorem isSlab_snd (hab : L.height a < L.height b) :
    L.IsSlab b ((L.height a + L.height b) / 2) q :=
  ⟨by linarith [h.neg_one_le, h.mem_fst.1, h.mem_snd.1], h.lt_one.le, by linarith, h.mem_snd.2,
    fun c hc => (h.eq_or c ⟨by linarith [hc.1, h.mem_fst.1, h.mem_snd.1], hc.2⟩).resolve_left
      fun e => by subst e; linarith [hc.1]⟩

/-- The other nodes are outside the window or on its boundary. -/
theorem node_outside {n : S.Node} (ha : n ≠ Shape.eventNode a) (hb : n ≠ Shape.eventNode b) :
    L.pos n 1 ≤ p ∨ q ≤ L.pos n 1 := by
  obtain ⟨c, rfl⟩ | ⟨i, rfl⟩ := S.exists_eventNode_or_end n
  · rw [← L.height_eq]
    by_contra! hc
    rcases h.eq_or c ⟨hc.1.le, hc.2.le⟩ with rfl | rfl
    exacts [ha rfl, hb rfl]
  · rcases i with i | j
    · exact .inl (by simpa [pos] using h.neg_one_le)
    · exact .inr (by simpa [pos] using h.lt_one.le)

variable (hL : L.IsAdmissible)
include hL

/-- No segment at one of the two events is horizontal, and its other node is outside. -/
theorem other_end {k : Fin S.numSegments} {i : Bool} (hc : c = a ∨ c = b)
    (hk : S.node k i = Shape.eventNode c) :
    L.pos (S.node k (!i)) 1 ≤ p ∨ q ≤ L.pos (S.node k (!i)) 1 := by
  have hne : S.node k (!i) ≠ Shape.eventNode c := fun e => by
    simpa using hL.end_unique (e.trans hk.symm)
  rcases hc with rfl | rfl
  · exact h.node_outside hne (h.not_joined k i hk)
  · exact h.node_outside (h.symm.not_joined k i hk) hne

theorem isSloped (hc : c = a ∨ c = b) : L.IsSloped c := fun k i hk hd => by
  have hm := h.height_mem hc
  have e : L.pos (S.node k (!i)) 1 = L.height c := by
    rw [dir_apply_one, sub_eq_zero] at hd
    rw [L.height_eq, ← hk]
    cases i
    exacts [hd, hd.symm]
  rcases h.other_end hL hc hk with h' | h' <;> linarith [hm.1, hm.2]

/-- A leg below reaches the window below its event. -/
theorem below_bounds (hc : c = a ∨ c = b) (j : Fin (L.eventAt c).event.src.length) :
    L.dir ((L.eventAt c).below j) 1 ≠ 0 ∧ L.highNode ((L.eventAt c).below j) = Shape.eventNode c ∧
      L.pos (L.lowNode ((L.eventAt c).below j)) 1 ≤ p := by
  have hs := h.isSloped hL hc
  obtain ⟨i, hi⟩ := L.exists_end_below c j
  set k := (L.eventAt c).below j
  have hd := hs k i hi
  have hg := (hL.mem_below_iff hs k).1 ⟨j, rfl⟩
  refine ⟨hd, hg, ?_⟩
  have hlt := L.pos_lowNode_lt_highNode hd
  rw [hg, ← L.height_eq] at hlt
  rcases L.nodes_cases k hd with ⟨h₀, h₁⟩ | ⟨h₀, h₁⟩
  · rw [← h₁] at hg
    rw [← h₀] at hlt ⊢
    exact (h.other_end hL hc (i := true) hg).resolve_right
      (by simp; linarith [(h.height_mem hc).2])
  · rw [← h₀] at hg
    rw [← h₁] at hlt ⊢
    exact (h.other_end hL hc (i := false) hg).resolve_right
      (by simp; linarith [(h.height_mem hc).2])

/-- A leg above reaches the window above its event. -/
theorem above_bounds (hc : c = a ∨ c = b) (j : Fin (L.eventAt c).event.tgt.length) :
    L.dir ((L.eventAt c).above j) 1 ≠ 0 ∧ L.lowNode ((L.eventAt c).above j) = Shape.eventNode c ∧
      q ≤ L.pos (L.highNode ((L.eventAt c).above j)) 1 := by
  have hs := h.isSloped hL hc
  obtain ⟨i, hi⟩ := L.exists_end_above c j
  set k := (L.eventAt c).above j
  have hd := hs k i hi
  have hg := (hL.mem_above_iff hs k).1 ⟨j, rfl⟩
  refine ⟨hd, hg, ?_⟩
  have hlt := L.pos_lowNode_lt_highNode hd
  rw [hg, ← L.height_eq] at hlt
  rcases L.nodes_cases k hd with ⟨h₀, h₁⟩ | ⟨h₀, h₁⟩
  · rw [← h₀] at hg
    rw [← h₁] at hlt ⊢
    exact (h.other_end hL hc (i := false) hg).resolve_left
      (by simp; linarith [(h.height_mem hc).1])
  · rw [← h₁] at hg
    rw [← h₀] at hlt ⊢
    exact (h.other_end hL hc (i := true) hg).resolve_left
      (by simp; linarith [(h.height_mem hc).1])

theorem slope_below_injective (hc : c = a ∨ c = b) :
    Function.Injective fun j => slope (L.dir ((L.eventAt c).below j)) := fun i j e => by
  have hs := h.isSloped hL hc
  refine (Event.IsShaped.isLevel (hL.isShaped_clusterAt hs zero_lt_one)).1.1 ?_
  simp only [hs.clusterAt_below_fst 1, e]

theorem slope_above_injective (hc : c = a ∨ c = b) :
    Function.Injective fun j => slope (L.dir ((L.eventAt c).above j)) := fun i j e => by
  have hs := h.isSloped hL hc
  refine (Event.IsShaped.isLevel (hL.isShaped_clusterAt hs zero_lt_one)).2.1 ?_
  simp only [hs.clusterAt_above_fst 1, e]

theorem isLegs_below (hc : c = a ∨ c = b) {δ s : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ L.height c - p)
    (hs : s ∈ Icc p (L.height c)) :
    L.IsLegs c (L.eventAt c).below p q (min s (L.height c - δ)) s := by
  refine ⟨L.exists_end_below c, h.slope_below_injective hL hc,
    ⟨le_min hs.1 (by linarith), (min_le_left _ _).trans (hs.2.trans (h.height_mem hc).2.le)⟩,
    ((min_le_right _ _).trans_lt (by linarith)).ne, fun j => ?_⟩
  obtain ⟨hd, hg, hl⟩ := h.below_bounds hL hc j
  exact (L.reaches_iff hd).2 ⟨hl.trans hs.1, by rw [hg, ← L.height_eq]; exact hs.2⟩

theorem isLegs_above (hc : c = a ∨ c = b) {δ s : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ q - L.height c)
    (hs : s ∈ Icc (L.height c) q) :
    L.IsLegs c (L.eventAt c).above p q (max s (L.height c + δ)) s := by
  refine ⟨L.exists_end_above c, h.slope_above_injective hL hc,
    ⟨((h.height_mem hc).1.le.trans hs.1).trans (le_max_left _ _), max_le hs.2 (by linarith)⟩,
    ((show L.height c < L.height c + δ by linarith).trans_le (le_max_right _ _)).ne', fun j => ?_⟩
  obtain ⟨hd, hg, hl⟩ := h.above_bounds hL hc j
  exact (L.reaches_iff hd).2 ⟨by rw [hg, ← L.height_eq]; exact hs.1, hs.2.trans hl⟩

omit hL in
theorem through_reaches {k : Fin S.numSegments} (hk : L.Through p q k) {s : ℝ}
    (hs : s ∈ Icc p q) : L.Reaches k s := by
  have hd : L.dir k 1 ≠ 0 := fun e => by
    have := hk.1.trans_lt (h.lt.trans_le hk.2)
    simp [lowNode, highNode, e] at this
  exact (L.reaches_iff hd).2 ⟨hk.1.trans hs.1, hs.2.trans hk.2⟩

omit hL in
theorem through_ne {k k' : Fin S.numSegments} (hk : L.Through p q k) {i : Bool}
    (hc : c = a ∨ c = b) (hk' : S.node k' i = Shape.eventNode c) : k ≠ k' := by
  rintro rfl
  have hm := h.height_mem hc
  rw [L.height_eq, ← hk'] at hm
  have hd : L.dir k 1 ≠ 0 := (h.through_reaches hk (left_mem_Icc.2 h.lt.le)).2
  rcases L.nodes_cases k hd with ⟨h₀, h₁⟩ | ⟨h₀, h₁⟩ <;> have := hk.1 <;> have := hk.2 <;>
    cases i <;> simp only [h₀, h₁] at * <;> linarith [hm.1, hm.2]

/-- A segment through the window misses the legs. -/
theorem passing_ne_leg {k k' : Fin S.numSegments} (hk : L.Through p q k) (hc : c = a ∨ c = b)
    {i : Bool} (hk' : S.node k' i = Shape.eventNode c) {u s g : ℝ} (hu : u ∈ Icc p q)
    (hs : s ∈ Icc p q) :
    (L.levelPoint k s g).1 ≠ (L.levelPoint k' u g).1 := by
  intro e
  have hm := Ioo_subset_Icc_self (h.height_mem hc)
  have far := h.far_centre k hk c hc k' i hk'
  have e' : (L.levelPoint k (L.height c) (L.height c)).1 - planeCoords (L.pos (Shape.eventNode c)) =
      (u - L.height c) • slope (L.dir k') - (s - L.height c) • slope (L.dir k) := by
    have e₁ := L.levelPoint_fst_eq_centre (h.isSloped hL hc _ _ hk') hk' u g
    rw [← e, ← sub_eq_iff_eq_add'] at e₁
    rw [← e₁, ← L.levelPoint_fst_sub k s (L.height c) g (L.height c)]
    abel
  rw [e'] at far
  have := (norm_sub_le _ _).trans (add_le_add (norm_sub_smul_le hu hm (slope (L.dir k')))
    (norm_sub_smul_le hs hm (slope (L.dir k))))
  nlinarith [h.lt, norm_nonneg (slope (L.dir k)), norm_nonneg (slope (L.dir k'))]

/-- The legs of the two events miss each other. -/
theorem leg_ne_leg {k k' : Fin S.numSegments} {i i' : Bool} (hk : S.node k i = Shape.eventNode a)
    (hk' : S.node k' i' = Shape.eventNode b) {u v g : ℝ} (hu : u ∈ Icc p q) (hv : v ∈ Icc p q) :
    (L.levelPoint k u g).1 ≠ (L.levelPoint k' v g).1 := by
  intro e
  have far := h.far_centres k i a (.inl rfl) hk
  have far' := h.far_centres k' i' b (.inr rfl) hk'
  rw [L.levelPoint_fst_eq_centre (h.isSloped hL (.inl rfl) _ _ hk) hk,
    L.levelPoint_fst_eq_centre (h.isSloped hL (.inr rfl) _ _ hk') hk', ← sub_eq_iff_eq_add,
    add_sub_assoc, ← eq_sub_iff_add_eq'] at e
  rw [← norm_sub_rev, ← e] at far far'
  have := (norm_sub_le _ _).trans (add_le_add
    (norm_sub_smul_le hu (Ioo_subset_Icc_self h.mem_fst) (slope (L.dir k)))
    (norm_sub_smul_le hv (Ioo_subset_Icc_self h.mem_snd) (slope (L.dir k'))))
  nlinarith [h.lt, norm_nonneg (slope (L.dir k)), norm_nonneg (slope (L.dir k'))]

variable {ι : Type} {f : ι → Fin S.numSegments} (hf : L.IsPassing f p q)
include hf

/-- The segments through the window form a level at each of its heights. -/
theorem isLevel_passing {s : ℝ} (hs : s ∈ Icc p q) :
    IsLevel fun i => L.levelPoint (f i) s s := by
  have hT : ∀ i, L.Through p q (f i) := fun i => (hf.through_iff _).2 ⟨i, rfl⟩
  refine ⟨fun i j e => ?_, fun i => hL.levelPoint_snd_ne_zero (h.through_reaches (hT i) hs) s⟩
  by_contra hne
  have far := h.far _ _ (hT i) (hT j) (hf.injective.ne hne)
  have e₁ := L.levelPoint_fst_sub (f i) p s p s
  have e₂ := L.levelPoint_fst_sub (f j) p s p s
  simp only at e
  have hp := left_mem_Icc.2 h.lt.le
  have hn := (norm_sub_le _ _).trans
    (add_le_add (norm_sub_smul_le hp hs (slope (L.dir (f i))))
      (norm_sub_smul_le hp hs (slope (L.dir (f j)))))
  rw [← e₁, ← e₂, e, sub_sub_sub_cancel_right] at hn
  nlinarith [h.lt, norm_nonneg (slope (L.dir (f i))), norm_nonneg (slope (L.dir (f j)))]

/-- The segments through the window with legs of both events form a level. -/
theorem isLevel_legs {α β : Type} {fa : α → Fin S.numSegments} {fb : β → Fin S.numSegments}
    {u v s : ℝ} (hs : s ∈ Icc p q) (ha : L.IsLegs a fa p q u s) (hb : L.IsLegs b fb p q v s) :
    IsLevel (Sum.elim (Sum.elim (fun i => L.levelPoint (f i) s s)
      fun j => L.levelPoint (fb j) v s) fun j => L.levelPoint (fa j) u s) := by
  have hT : ∀ i, L.Through p q (f i) := fun i => (hf.through_iff _).2 ⟨i, rfl⟩
  have group : ∀ {c : S.EventNode} {γ : Type} {g : γ → Fin S.numSegments} {u : ℝ},
      (c = a ∨ c = b) → L.IsLegs c g p q u s → IsLevel fun j => L.levelPoint (g j) u s := by
    intro c γ g u hc hg
    refine ⟨fun i j e => hg.injective ?_, fun j => hL.levelPoint_snd_ne_zero (hg.reaches j) _⟩
    obtain ⟨bi, hi⟩ := hg.exists_end i
    obtain ⟨bj, hj⟩ := hg.exists_end j
    simp only [L.levelPoint_fst_eq_centre (h.isSloped hL hc _ _ hi) hi,
      L.levelPoint_fst_eq_centre (h.isSloped hL hc _ _ hj) hj, add_right_inj] at e
    exact smul_right_injective _ (sub_ne_zero.2 hg.ne) e
  have pb : ∀ i j, (L.levelPoint (f i) s s).1 ≠ (L.levelPoint (fb j) v s).1 := fun i j =>
    (hb.exists_end j).elim fun _ hj => h.passing_ne_leg hL (hT i) (.inr rfl) hj hb.mem hs
  have pa : ∀ i j, (L.levelPoint (f i) s s).1 ≠ (L.levelPoint (fa j) u s).1 := fun i j =>
    (ha.exists_end j).elim fun _ hj => h.passing_ne_leg hL (hT i) (.inl rfl) hj ha.mem hs
  refine ((IsLevel.sumElim_of_ne (h.isLevel_passing hL hf hs) (group
      (.inr rfl) hb) pb).sumElim_of_ne
    (group (.inl rfl) ha) ?_)
  rintro (i | i) j
  · exact pa i j
  · obtain ⟨bi, hi⟩ := hb.exists_end i
    obtain ⟨bj, hj⟩ := ha.exists_end j
    exact (h.leg_ne_leg hL hj hi ha.mem hb.mem).symm

/-- Which segments go on from the bottom of the window. -/
theorem exists_acrossEquiv_below :
    ∃ ρ : (ι ⊕ Fin (L.eventAt b).event.src.length) ⊕ Fin (L.eventAt a).event.src.length ≃
      L.Across p, ∀ i,
        (ρ i).1 = Sum.elim (Sum.elim f (L.eventAt b).below) (L.eventAt a).below i := by
  have hp := left_mem_Icc.2 h.lt.le
  have mem : ∀ i, L.pos (L.lowNode (Sum.elim (Sum.elim f (L.eventAt b).below)
      (L.eventAt a).below i)) 1 ≤ p ∧ p < L.pos (L.highNode (Sum.elim (Sum.elim f
        (L.eventAt b).below) (L.eventAt a).below i)) 1 := by
    rintro ((i | j) | j) <;> simp only [Sum.elim_inl, Sum.elim_inr]
    · obtain ⟨h₁, h₂⟩ := (hf.through_iff _).2 ⟨i, rfl⟩
      exact ⟨h₁, h.lt.trans_le h₂⟩
    · obtain ⟨-, hg, hl⟩ := h.below_bounds hL (.inr rfl) j
      exact ⟨hl, by rw [hg, ← L.height_eq]; exact h.mem_snd.1⟩
    · obtain ⟨-, hg, hl⟩ := h.below_bounds hL (.inl rfl) j
      exact ⟨hl, by rw [hg, ← L.height_eq]; exact h.mem_fst.1⟩
  refine ⟨Equiv.ofBijective (fun i => (⟨_, mem i⟩ : L.Across p)) ⟨?_, fun k => ?_⟩, fun i => rfl⟩
  · intro x y e
    have e' := Subtype.mk.inj e
    rcases x with (i | i) | i <;> rcases y with (j | j) | j <;>
      simp only [Sum.elim_inl, Sum.elim_inr] at e'
    · rw [hf.injective e']
    · exact ((L.exists_end_below b j).elim fun _ hj =>
        absurd e' (h.through_ne ((hf.through_iff _).2 ⟨i, rfl⟩) (.inr rfl) hj))
    · exact ((L.exists_end_below a j).elim fun _ hj =>
        absurd e' (h.through_ne ((hf.through_iff _).2 ⟨i, rfl⟩) (.inl rfl) hj))
    · exact ((L.exists_end_below b i).elim fun _ hi =>
        absurd e'.symm (h.through_ne ((hf.through_iff _).2 ⟨j, rfl⟩) (.inr rfl) hi))
    · rw [hL.below_injective b e']
    · obtain ⟨bi, hi⟩ := L.exists_end_below b i
      obtain ⟨bj, hj⟩ := L.exists_end_below a j
      exact absurd (congrArg (fun k => (L.levelPoint k p p).1) e')
        (h.leg_ne_leg hL hj hi hp hp).symm
    · exact ((L.exists_end_below a i).elim fun _ hi =>
        absurd e'.symm (h.through_ne ((hf.through_iff _).2 ⟨j, rfl⟩) (.inl rfl) hi))
    · obtain ⟨bj, hj⟩ := L.exists_end_below b j
      obtain ⟨bi, hi⟩ := L.exists_end_below a i
      exact absurd (congrArg (fun k => (L.levelPoint k p p).1) e') (h.leg_ne_leg hL hi hj hp hp)
    · rw [hL.below_injective a e']
  · by_cases ea : L.highNode k.1 = Shape.eventNode a
    · obtain ⟨j, hj⟩ := (hL.mem_below_iff (h.isSloped hL (.inl rfl)) _).2 ea
      exact ⟨.inr j, Subtype.ext hj⟩
    by_cases eb : L.highNode k.1 = Shape.eventNode b
    · obtain ⟨j, hj⟩ := (hL.mem_below_iff (h.isSloped hL (.inr rfl)) _).2 eb
      exact ⟨.inl (.inr j), Subtype.ext hj⟩
    obtain ⟨i, hi⟩ := (hf.through_iff k.1).1
      ⟨k.2.1, (h.node_outside ea eb).resolve_left k.2.2.not_ge⟩
    exact ⟨.inl (.inl i), Subtype.ext hi⟩

omit hL hf in
/-- No node is at the top of the window. -/
theorem pos_ne_right (n : S.Node) : L.pos n 1 ≠ q := by
  obtain ⟨c, rfl⟩ | ⟨i, rfl⟩ := S.exists_eventNode_or_end n
  · intro e
    rw [← L.height_eq] at e
    rcases h.eq_or c ⟨e ▸ h.lt.le, e.le⟩ with rfl | rfl
    exacts [h.mem_fst.2.ne e, h.mem_snd.2.ne e]
  · rcases i with i | j <;> simp only [pos] <;> simp <;>
      linarith [h.neg_one_le, h.lt, h.lt_one]

/-- Which segments go on from the top of the window. -/
theorem exists_acrossEquiv_above :
    ∃ ρ : (ι ⊕ Fin (L.eventAt a).event.tgt.length) ⊕ Fin (L.eventAt b).event.tgt.length ≃
      L.Across q, ∀ i,
        (ρ i).1 = Sum.elim (Sum.elim f (L.eventAt a).above) (L.eventAt b).above i := by
  have hq := right_mem_Icc.2 h.lt.le
  have up : ∀ {k}, q ≤ L.pos (L.highNode k) 1 → q < L.pos (L.highNode k) 1 := fun h' =>
    h'.lt_of_ne (h.pos_ne_right _).symm
  have mem : ∀ i, L.pos (L.lowNode (Sum.elim (Sum.elim f (L.eventAt a).above)
      (L.eventAt b).above i)) 1 ≤ q ∧ q < L.pos (L.highNode (Sum.elim (Sum.elim f
        (L.eventAt a).above) (L.eventAt b).above i)) 1 := by
    rintro ((i | j) | j) <;> simp only [Sum.elim_inl, Sum.elim_inr]
    · obtain ⟨h₁, h₂⟩ := (hf.through_iff _).2 ⟨i, rfl⟩
      exact ⟨h₁.trans h.lt.le, up h₂⟩
    · obtain ⟨-, hl, hg⟩ := h.above_bounds hL (.inl rfl) j
      exact ⟨by rw [hl, ← L.height_eq]; exact h.mem_fst.2.le, up hg⟩
    · obtain ⟨-, hl, hg⟩ := h.above_bounds hL (.inr rfl) j
      exact ⟨by rw [hl, ← L.height_eq]; exact h.mem_snd.2.le, up hg⟩
  refine ⟨Equiv.ofBijective (fun i => (⟨_, mem i⟩ : L.Across q)) ⟨?_, fun k => ?_⟩, fun i => rfl⟩
  · intro x y e
    have e' := Subtype.mk.inj e
    rcases x with (i | i) | i <;> rcases y with (j | j) | j <;>
      simp only [Sum.elim_inl, Sum.elim_inr] at e'
    · rw [hf.injective e']
    · exact ((L.exists_end_above a j).elim fun _ hj =>
        absurd e' (h.through_ne ((hf.through_iff _).2 ⟨i, rfl⟩) (.inl rfl) hj))
    · exact ((L.exists_end_above b j).elim fun _ hj =>
        absurd e' (h.through_ne ((hf.through_iff _).2 ⟨i, rfl⟩) (.inr rfl) hj))
    · exact ((L.exists_end_above a i).elim fun _ hi =>
        absurd e'.symm (h.through_ne ((hf.through_iff _).2 ⟨j, rfl⟩) (.inl rfl) hi))
    · rw [hL.above_injective a e']
    · obtain ⟨bi, hi⟩ := L.exists_end_above a i
      obtain ⟨bj, hj⟩ := L.exists_end_above b j
      exact absurd (congrArg (fun k => (L.levelPoint k q q).1) e') (h.leg_ne_leg hL hi hj hq hq)
    · exact ((L.exists_end_above b i).elim fun _ hi =>
        absurd e'.symm (h.through_ne ((hf.through_iff _).2 ⟨j, rfl⟩) (.inr rfl) hi))
    · obtain ⟨bi, hi⟩ := L.exists_end_above b i
      obtain ⟨bj, hj⟩ := L.exists_end_above a j
      exact absurd (congrArg (fun k => (L.levelPoint k q q).1) e')
        (h.leg_ne_leg hL hj hi hq hq).symm
    · rw [hL.above_injective b e']
  · by_cases ea : L.lowNode k.1 = Shape.eventNode a
    · obtain ⟨j, hj⟩ := (hL.mem_above_iff (h.isSloped hL (.inl rfl)) _).2 ea
      exact ⟨.inl (.inr j), Subtype.ext hj⟩
    by_cases eb : L.lowNode k.1 = Shape.eventNode b
    · obtain ⟨j, hj⟩ := (hL.mem_above_iff (h.isSloped hL (.inr rfl)) _).2 eb
      exact ⟨.inr j, Subtype.ext hj⟩
    obtain ⟨i, hi⟩ := (hf.through_iff k.1).1 ⟨(h.node_outside ea eb).resolve_right
      fun h' => h.pos_ne_right _ (le_antisymm k.2.1 h'), k.2.2.le⟩
    exact ⟨.inl (.inl i), Subtype.ext hi⟩

variable (hab : L.height a < L.height b)
include hab

/-- Which segments pass the height of the lower event. -/
theorem exists_crossingEquiv_fst :
    ∃ σ : ι ⊕ Fin (L.eventAt b).event.src.length ≃ L.Crossing (L.height a),
      ∀ i, (σ i).1 = Sum.elim f (L.eventAt b).below i := by
  have mem : ∀ i, (L.pos (S.node (Sum.elim f (L.eventAt b).below i) false) 1 - L.height a) *
      (L.pos (S.node (Sum.elim f (L.eventAt b).below i) true) 1 - L.height a) < 0 := by
    rintro (i | j) <;> simp only [Sum.elim_inl, Sum.elim_inr]
    · have hT := (hf.through_iff _).2 ⟨i, rfl⟩
      refine (L.crossing_iff (h.through_reaches hT (left_mem_Icc.2 h.lt.le)).2).2
        ⟨hT.1.trans_lt h.mem_fst.1, h.mem_fst.2.trans_le hT.2⟩
    · obtain ⟨hd, hg, hl⟩ := h.below_bounds hL (.inr rfl) j
      exact (L.crossing_iff hd).2
        ⟨hl.trans_lt h.mem_fst.1, by rw [hg, ← L.height_eq]; exact hab⟩
  refine ⟨Equiv.ofBijective (fun i => (⟨_, mem i⟩ : L.Crossing (L.height a))) ⟨?_, fun k => ?_⟩,
    fun i => rfl⟩
  · intro x y e
    have e' := Subtype.mk.inj e
    rcases x with i | i <;> rcases y with j | j <;> simp only [Sum.elim_inl, Sum.elim_inr] at e'
    · rw [hf.injective e']
    · exact ((L.exists_end_below b j).elim fun _ hj =>
        absurd e' (h.through_ne ((hf.through_iff _).2 ⟨i, rfl⟩) (.inr rfl) hj))
    · exact ((L.exists_end_below b i).elim fun _ hi =>
        absurd e'.symm (h.through_ne ((hf.through_iff _).2 ⟨j, rfl⟩) (.inr rfl) hi))
    · rw [hL.below_injective b e']
  · obtain ⟨hl, hg⟩ := (L.crossing_iff (L.reaches_of_crossing k).2).1 k.2
    have ea : ∀ {n}, n = Shape.eventNode a → L.pos n 1 = L.height a := fun e => by
      rw [e, L.height_eq]
    have low : L.pos (L.lowNode k.1) 1 ≤ p := by
      refine (h.node_outside (fun e => hl.ne (ea e)) fun e => ?_).resolve_right
        (by linarith [h.mem_fst.2])
      rw [e, ← L.height_eq] at hl
      linarith
    by_cases eb : L.highNode k.1 = Shape.eventNode b
    · obtain ⟨j, hj⟩ := (hL.mem_below_iff (h.isSloped hL (.inr rfl)) _).2 eb
      exact ⟨.inr j, Subtype.ext hj⟩
    obtain ⟨i, hi⟩ := (hf.through_iff k.1).1 ⟨low, (h.node_outside (fun e => hg.ne' (ea e))
      eb).resolve_left (by linarith [h.mem_fst.1])⟩
    exact ⟨.inl i, Subtype.ext hi⟩

/-- Which segments pass the height of the upper event. -/
theorem exists_crossingEquiv_snd :
    ∃ σ : ι ⊕ Fin (L.eventAt a).event.tgt.length ≃ L.Crossing (L.height b),
      ∀ i, (σ i).1 = Sum.elim f (L.eventAt a).above i := by
  have mem : ∀ i, (L.pos (S.node (Sum.elim f (L.eventAt a).above i) false) 1 - L.height b) *
      (L.pos (S.node (Sum.elim f (L.eventAt a).above i) true) 1 - L.height b) < 0 := by
    rintro (i | j) <;> simp only [Sum.elim_inl, Sum.elim_inr]
    · have hT := (hf.through_iff _).2 ⟨i, rfl⟩
      refine (L.crossing_iff (h.through_reaches hT (left_mem_Icc.2 h.lt.le)).2).2
        ⟨hT.1.trans_lt h.mem_snd.1, h.mem_snd.2.trans_le hT.2⟩
    · obtain ⟨hd, hl, hg⟩ := h.above_bounds hL (.inl rfl) j
      exact (L.crossing_iff hd).2
        ⟨by rw [hl, ← L.height_eq]; exact hab, h.mem_snd.2.trans_le hg⟩
  refine ⟨Equiv.ofBijective (fun i => (⟨_, mem i⟩ : L.Crossing (L.height b))) ⟨?_, fun k => ?_⟩,
    fun i => rfl⟩
  · intro x y e
    have e' := Subtype.mk.inj e
    rcases x with i | i <;> rcases y with j | j <;> simp only [Sum.elim_inl, Sum.elim_inr] at e'
    · rw [hf.injective e']
    · exact ((L.exists_end_above a j).elim fun _ hj =>
        absurd e' (h.through_ne ((hf.through_iff _).2 ⟨i, rfl⟩) (.inl rfl) hj))
    · exact ((L.exists_end_above a i).elim fun _ hi =>
        absurd e'.symm (h.through_ne ((hf.through_iff _).2 ⟨j, rfl⟩) (.inl rfl) hi))
    · rw [hL.above_injective a e']
  · obtain ⟨hl, hg⟩ := (L.crossing_iff (L.reaches_of_crossing k).2).1 k.2
    have eb : ∀ {n}, n = Shape.eventNode b → L.pos n 1 = L.height b := fun e => by
      rw [e, L.height_eq]
    have high : q ≤ L.pos (L.highNode k.1) 1 := by
      refine (h.node_outside (fun e => ?_) fun e => hg.ne' (eb e)).resolve_left
        (by linarith [h.mem_snd.1])
      rw [e, ← L.height_eq] at hg
      linarith
    by_cases ea : L.lowNode k.1 = Shape.eventNode a
    · obtain ⟨j, hj⟩ := (hL.mem_above_iff (h.isSloped hL (.inl rfl)) _).2 ea
      exact ⟨.inr j, Subtype.ext hj⟩
    obtain ⟨i, hi⟩ := (hf.through_iff k.1).1 ⟨(h.node_outside ea fun e => hl.ne (eb e)
      ).resolve_right (by linarith [h.mem_snd.2]), high⟩
    exact ⟨.inl i, Subtype.ext hi⟩

end IsTightWindow

end Layout

end Canon.Skein.RibbonLevel

end
