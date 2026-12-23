import Canon.Other.Proofs.Lemmas.Skein.RibbonLevel.DoubleEvent
import Canon.Other.Proofs.Lemmas.Skein.RibbonLevel.PairWindow
import Canon.Other.Proofs.Lemmas.Skein.RibbonLevel.TightWindow

/-!
# The word of a tight window

In a tight window the levels up to the lower event, between the two events and from the upper one
make a word which is that of the two slabs when the events differ in height, and which still makes
sense when they are level; then it is the word of a pair of clusters, and the order of the two
events does not matter. The word of a moving window slides along its two edges.

## Main definitions

* `Canon.Skein.RibbonLevel.Layout.windowWord`: the word of a window round two events.

## Main results

* `Canon.Skein.RibbonLevel.Layout.IsWindowCut.wordIsotopic_pairWord`: the word of two slabs.
* `Canon.Skein.RibbonLevel.Layout.IsWindowCut.wordIsotopic_windowWord_swap`: two events at one
  height in either order.
-/

noncomputable section

open Set

namespace Canon.Skein.RibbonLevel

open SlicedTangle

universe u v

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
  {S : Shape κ Coupon} {ι : Type}

namespace Layout

variable (L : Layout S) (f : ι → Fin S.numSegments) (a b : S.EventNode) (E E' : S.NodeEvent)
  (p q δ : ℝ)

/-- The ends of named segments. -/
def namedEnd (i : ι) : TangleEnd κ := L.segmentEnd (f i)

/-- The levels of a window up to its lower event. -/
def windowBelow (s : ℝ) : Level ((ι ⊕ Fin E'.event.src.length) ⊕ Fin E.event.src.length) :=
  Sum.elim (Sum.elim (fun i => L.levelPoint (f i) s s)
    fun j => L.levelPoint (E'.below j) (min s (L.height b - δ)) s)
    fun j => L.levelPoint (E.below j) (min s (L.height a - δ)) s

/-- The levels of a window between its events. -/
def windowMid (s : ℝ) : Level ((ι ⊕ Fin E'.event.src.length) ⊕ Fin E.event.tgt.length) :=
  Sum.elim (Sum.elim (fun i => L.levelPoint (f i) s s)
    fun j => L.levelPoint (E'.below j) (min s (L.height b - δ)) s)
    fun j => L.levelPoint (E.above j) (max s (L.height a + δ)) s

/-- The levels of a window from its upper event. -/
def windowAbove (s : ℝ) : Level ((ι ⊕ Fin E.event.tgt.length) ⊕ Fin E'.event.tgt.length) :=
  Sum.elim (Sum.elim (fun i => L.levelPoint (f i) s s)
    fun j => L.levelPoint (E.above j) (max s (L.height a + δ)) s)
    fun j => L.levelPoint (E'.above j) (max s (L.height b + δ)) s

/-- The lower cluster of a window. -/
def windowFst : Cluster E.event (ι ⊕ Fin E'.event.src.length) :=
  (L.clusterAt a E δ).among (Sum.elim (fun i => L.levelPoint (f i) (L.height a) (L.height a))
    fun j => L.levelPoint (E'.below j) (min (L.height a) (L.height b - δ)) (L.height a))

/-- The cluster of an event among named segments. -/
def eventCluster : Cluster E.event ι :=
  (L.clusterAt a E δ).among fun i => L.levelPoint (f i) (L.height a) (L.height a)

/-- The upper cluster of a window. -/
def windowSnd : Cluster E'.event (ι ⊕ Fin E.event.tgt.length) :=
  (L.clusterAt b E' δ).among (Sum.elim (fun i => L.levelPoint (f i) (L.height b) (L.height b))
    fun j => L.levelPoint (E.above j) (max (L.height b) (L.height a + δ)) (L.height b))

variable [Fintype ι]

/-- The word of a window round two events, the first not above the second. -/
def windowWord : List (Slice κ Coupon) :=
  levelWord (Cluster.belowEnd (Cluster.belowEnd (L.namedEnd f) E'.event) E.event)
      (fun u => L.windowBelow f a b E E' δ (p + u * (L.height a - p))) 0 1 ++
      (L.windowFst f a b E E' δ).word (Cluster.belowEnd (L.namedEnd f) E'.event) ++
    levelWord (Cluster.aboveEnd (Cluster.belowEnd (L.namedEnd f) E'.event) E.event)
      (fun u => L.windowMid f a b E E' δ (L.height a + u * (L.height b - L.height a))) 0 1 ++
    ((L.windowSnd f a b E E' δ).word (Cluster.aboveEnd (L.namedEnd f) E.event) ++
      levelWord (Cluster.aboveEnd (Cluster.aboveEnd (L.namedEnd f) E.event) E'.event)
        (fun u => L.windowAbove f a b E E' δ (L.height b + u * (q - L.height b))) 0 1)

/-- A tight window with the first event not above the second, and a cut of the legs inside it. -/
structure IsWindowCut (a b : S.EventNode) (p q δ : ℝ) : Prop extends L.IsTightWindow a b p q where
  pos : 0 < δ
  height_le : L.height a ≤ L.height b
  le_below : δ ≤ L.height a - p
  le_above : δ ≤ q - L.height b

variable {L f a b p q δ}

omit [Fintype ι] in
/-- The levels of the paths of a window lie between the heights of their ends. -/
theorem mem_Icc_of_mem_unit {x y u : ℝ} (hxy : x ≤ y) (hu : u ∈ Icc (0 : ℝ) 1) :
    x + u * (y - x) ∈ Icc x y :=
  ⟨by nlinarith [hu.1], by nlinarith [hu.2]⟩

namespace IsWindowCut

variable (h : L.IsWindowCut a b p q δ) (hL : L.IsAdmissible)
include h

omit [Fintype ι] in
theorem symm (he : L.height a = L.height b) : L.IsWindowCut b a p q δ :=
  ⟨h.toIsTightWindow.symm, h.pos, he.ge, he ▸ h.le_below, he.symm ▸ h.le_above⟩

omit [Fintype ι] in
theorem bounds : p < L.height a ∧ L.height a ≤ L.height b ∧ L.height b < q ∧
    δ ≤ L.height b - p ∧ δ ≤ q - L.height a :=
  ⟨h.mem_fst.1, h.height_le, h.mem_snd.2, by linarith [h.le_below, h.height_le],
    by linarith [h.le_above, h.height_le]⟩

variable (hf : L.IsPassing f p q)
include hL hf

omit [Fintype ι] in
theorem isLevel_windowBelow {s : ℝ} (hs : s ∈ Icc p (L.height a)) :
    IsLevel (L.windowBelow f a b (L.eventAt a) (L.eventAt b) δ s) := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := h.bounds
  exact h.isLevel_legs hL hf ⟨hs.1, by linarith [hs.2]⟩
    (h.isLegs_below hL (.inl rfl) h.pos h.le_below hs)
    (h.isLegs_below hL (.inr rfl) h.pos h₄ ⟨hs.1, hs.2.trans h₂⟩)

omit [Fintype ι] in
theorem isLevel_windowMid {s : ℝ} (hs : s ∈ Icc (L.height a) (L.height b)) :
    IsLevel (L.windowMid f a b (L.eventAt a) (L.eventAt b) δ s) := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := h.bounds
  exact h.isLevel_legs hL hf ⟨h₁.le.trans hs.1, hs.2.trans h₃.le⟩
    (h.isLegs_above hL (.inl rfl) h.pos h₅ ⟨hs.1, hs.2.trans h₃.le⟩)
    (h.isLegs_below hL (.inr rfl) h.pos h₄ ⟨h₁.le.trans hs.1, hs.2⟩)

omit [Fintype ι] in
theorem isLevel_windowAbove {s : ℝ} (hs : s ∈ Icc (L.height b) q) :
    IsLevel (L.windowAbove f a b (L.eventAt a) (L.eventAt b) δ s) := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := h.bounds
  exact h.toIsTightWindow.symm.isLevel_legs hL hf ⟨by linarith [hs.1], hs.2⟩
    (h.isLegs_above hL (.inr rfl) h.pos h.le_above hs)
    (h.isLegs_above hL (.inl rfl) h.pos h₅ ⟨h₂.trans hs.1, hs.2⟩)

omit [Fintype ι] hL hf in
/-- The offsets of the legs are small against the distances to the other points. -/
theorem four_mul_lt {k : Fin S.numSegments} {X : ℝ}
    (hX : (q - p) * (4 * ‖slope (L.dir k)‖) < X) {y : ℝ} (hy : |y| ≤ δ) :
    4 * ‖y • slope (L.dir k)‖ < X := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := h.bounds
  rw [norm_smul, Real.norm_eq_abs]
  have : |y| ≤ q - p := hy.trans (by linarith)
  nlinarith [norm_nonneg (slope (L.dir k))]

omit [Fintype ι] hf in
/-- A leg of one event misses the other event by much more than their offsets. -/
theorem far_leg {c d : S.EventNode} (hcd : (c = a ∧ d = b) ∨ (c = b ∧ d = a))
    {k k' : Fin S.numSegments} {i i' : Bool} (hk : S.node k i = Shape.eventNode c)
    (hk' : S.node k' i' = Shape.eventNode d) {u g : ℝ} (hu : u ∈ Icc p q) :
    (q - p) * (4 * ‖slope (L.dir k)‖) <
      ‖(L.levelPoint k' u g).1 - planeCoords (L.pos (Shape.eventNode c))‖ := by
  have hc : c = a ∨ c = b := hcd.imp And.left And.left
  have hd : d = a ∨ d = b := hcd.symm.imp And.right And.right
  have f₁ := h.far_centres k i c hc hk
  have f₂ := h.far_centres k' i' d hd hk'
  have hn : ‖planeCoords (L.pos (Shape.eventNode a)) - planeCoords (L.pos (Shape.eventNode b))‖ =
      ‖planeCoords (L.pos (Shape.eventNode d)) - planeCoords (L.pos (Shape.eventNode c))‖ := by
    rcases hcd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [norm_sub_rev _ _, rfl]
  rw [hn] at f₁ f₂
  rw [L.levelPoint_fst_eq_centre (h.isSloped hL hd _ _ hk') hk', add_sub_right_comm]
  have := norm_le_norm_add_norm_sub'
    (planeCoords (L.pos (Shape.eventNode d)) - planeCoords (L.pos (Shape.eventNode c)))
    (planeCoords (L.pos (Shape.eventNode d)) - planeCoords (L.pos (Shape.eventNode c)) +
      (u - L.height d) • slope (L.dir k'))
  rw [sub_add_cancel_left, norm_neg] at this
  have := norm_sub_smul_le hu (Ioo_subset_Icc_self (h.height_mem hd)) (slope (L.dir k'))
  nlinarith [h.lt, norm_nonneg (slope (L.dir k)), norm_nonneg (slope (L.dir k'))]

omit [Fintype ι] in
/-- A segment through the window misses the events. -/
theorem ne_centre {c : S.EventNode} (hc : c = a ∨ c = b) (i : ι) :
    (L.levelPoint (f i) (L.height c) (L.height c)).1 ≠ planeCoords (L.pos (Shape.eventNode c)) := by
  have hT := (hf.through_iff _).2 ⟨i, rfl⟩
  have hm := h.height_mem hc
  exact hL.levelPoint_ne_centre c ⟨f i, (L.crossing_iff
    (h.through_reaches hT (left_mem_Icc.2 h.lt.le)).2).2
      ⟨hT.1.trans_lt hm.1, hm.2.trans_le hT.2⟩⟩ _

omit [Fintype ι] hL in
theorem far_passing {c : S.EventNode} (hc : c = a ∨ c = b) (i : ι) {k : Fin S.numSegments}
    {x : Bool} (hk : S.node k x = Shape.eventNode c) :
    (q - p) * (4 * ‖slope (L.dir k)‖) <
      ‖(L.levelPoint (f i) (L.height c) (L.height c)).1 -
        planeCoords (L.pos (Shape.eventNode c))‖ := by
  have := h.far_centre (f i) ((hf.through_iff _).2 ⟨i, rfl⟩) c hc k x hk
  nlinarith [h.lt, norm_nonneg (slope (L.dir (f i))), norm_nonneg (slope (L.dir k))]

omit [Fintype ι] in
theorem isValid_windowFst : (L.windowFst f a b (L.eventAt a) (L.eventAt b) δ).IsValid := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := h.bounds
  have hs := h.isSloped hL (.inl rfl)
  have hlev := (h.isLevel_windowMid hL hf (left_mem_Icc.2 h₂)).inl
  refine ⟨hlev, ?_, ?_, ?_, hL.isShaped_clusterAt hs h.pos⟩
  · rintro (i | j)
    · exact h.ne_centre hL hf (.inl rfl) i
    · intro e
      obtain ⟨i', hi'⟩ := L.exists_end_below b j
      rcases lt_or_ge (L.height a) (L.height b - δ) with hlt | hge
      · simp only [windowFst, Cluster.among, Cluster.others, Cluster.centre, clusterAt,
          Sum.elim_inr, min_eq_left hlt.le] at e
        obtain ⟨hd, hg, hl⟩ := h.below_bounds hL (.inr rfl) j
        exact hL.levelPoint_ne_centre a ⟨_, (L.crossing_iff hd).2
          ⟨hl.trans_lt h₁, by rw [hg, ← L.height_eq]; linarith [h.pos]⟩⟩ _ e
      · have far := h.far_centres _ i' b (.inr rfl) hi'
        rw [show (L.windowFst f a b (L.eventAt a) (L.eventAt b) δ).others (.inr j) =
          L.levelPoint ((L.eventAt b).below j) (L.height b - δ) (L.height a) by
            simp [windowFst, Cluster.among, Cluster.others, min_eq_right hge]] at e
        rw [L.levelPoint_fst_eq_centre (h.isSloped hL (.inr rfl) _ _ hi') hi'] at e
        simp only [windowFst, Cluster.among, Cluster.centre, clusterAt] at e
        rw [← e, add_sub_cancel_left] at far
        have := norm_sub_smul_le (p := p) (q := q) (x := L.height b - δ) (y := L.height b)
          ⟨by linarith, by linarith [h.pos]⟩ ⟨by linarith, h₃.le⟩
          (slope (L.dir ((L.eventAt b).below j)))
        nlinarith [h.lt, norm_nonneg (slope (L.dir ((L.eventAt b).below j)))]
  all_goals
    intro i j
    first
    | (obtain ⟨x, hx⟩ := L.exists_end_below a j
       rw [show (L.windowFst f a b (L.eventAt a) (L.eventAt b) δ).below j =
        (L.clusterAt a (L.eventAt a) δ).below j from rfl, hs.clusterAt_below_fst δ j]
       refine h.four_mul_lt ?_ (by rw [abs_neg, abs_of_pos h.pos]))
    | (obtain ⟨x, hx⟩ := L.exists_end_above a j
       rw [show (L.windowFst f a b (L.eventAt a) (L.eventAt b) δ).above j =
        (L.clusterAt a (L.eventAt a) δ).above j from rfl, hs.clusterAt_above_fst δ j]
       refine h.four_mul_lt ?_ (abs_of_pos h.pos).le)
    rcases i with i | i
    · exact h.far_passing hf (.inl rfl) i hx
    · obtain ⟨y, hy⟩ := L.exists_end_below b i
      exact h.far_leg hL (.inl ⟨rfl, rfl⟩) hx hy
        ⟨le_min h₁.le (by linarith), (min_le_left _ _).trans (h₂.trans h₃.le)⟩

omit [Fintype ι] in
theorem isValid_windowSnd : (L.windowSnd f a b (L.eventAt a) (L.eventAt b) δ).IsValid := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := h.bounds
  have hs := h.isSloped hL (.inr rfl)
  have hlev := (h.isLevel_windowAbove hL hf (left_mem_Icc.2 h₃.le)).inl
  refine ⟨hlev, ?_, ?_, ?_, hL.isShaped_clusterAt hs h.pos⟩
  · rintro (i | j)
    · exact h.ne_centre hL hf (.inr rfl) i
    · intro e
      obtain ⟨i', hi'⟩ := L.exists_end_above a j
      rcases lt_or_ge (L.height a + δ) (L.height b) with hlt | hge
      · simp only [windowSnd, Cluster.among, Cluster.others, Cluster.centre, clusterAt,
          Sum.elim_inr, max_eq_left hlt.le] at e
        obtain ⟨hd, hl, hg⟩ := h.above_bounds hL (.inl rfl) j
        exact hL.levelPoint_ne_centre b ⟨_, (L.crossing_iff hd).2
          ⟨by rw [hl, ← L.height_eq]; linarith [h.pos], h₃.trans_le hg⟩⟩ _ e
      · have far := h.far_centres _ i' a (.inl rfl) hi'
        rw [show (L.windowSnd f a b (L.eventAt a) (L.eventAt b) δ).others (.inr j) =
          L.levelPoint ((L.eventAt a).above j) (L.height a + δ) (L.height b) by
            simp [windowSnd, Cluster.among, Cluster.others, max_eq_right hge]] at e
        rw [L.levelPoint_fst_eq_centre (h.isSloped hL (.inl rfl) _ _ hi') hi'] at e
        simp only [windowSnd, Cluster.among, Cluster.centre, clusterAt] at e
        rw [← e, sub_add_cancel_left, norm_neg] at far
        have := norm_sub_smul_le (p := p) (q := q) (x := L.height a + δ) (y := L.height a)
          ⟨by linarith [h.pos], by linarith⟩ ⟨h₁.le, by linarith⟩
          (slope (L.dir ((L.eventAt a).above j)))
        nlinarith [h.lt, norm_nonneg (slope (L.dir ((L.eventAt a).above j)))]
  all_goals
    intro i j
    first
    | (obtain ⟨x, hx⟩ := L.exists_end_below b j
       rw [show (L.windowSnd f a b (L.eventAt a) (L.eventAt b) δ).below j =
        (L.clusterAt b (L.eventAt b) δ).below j from rfl, hs.clusterAt_below_fst δ j]
       refine h.four_mul_lt ?_ (by rw [abs_neg, abs_of_pos h.pos]))
    | (obtain ⟨x, hx⟩ := L.exists_end_above b j
       rw [show (L.windowSnd f a b (L.eventAt a) (L.eventAt b) δ).above j =
        (L.clusterAt b (L.eventAt b) δ).above j from rfl, hs.clusterAt_above_fst δ j]
       refine h.four_mul_lt ?_ (abs_of_pos h.pos).le)
    rcases i with i | i
    · exact h.far_passing hf (.inr rfl) i hx
    · obtain ⟨y, hy⟩ := L.exists_end_above a i
      exact h.far_leg hL (.inr ⟨rfl, rfl⟩) hx hy
        ⟨(h₁.le.trans h₂).trans (le_max_left _ _), max_le h₃.le (by linarith)⟩

end IsWindowCut

section Edges

omit [Fintype ι] in
theorem windowFst_belowLevel (hδ : 0 ≤ δ) (E E' : S.NodeEvent) :
    (L.windowFst f a b E E' δ).belowLevel = L.windowBelow f a b E E' δ (L.height a) := by
  funext i
  rcases i with i | j
  · rcases i with i | i <;> rfl
  · simp [windowBelow, windowFst, Cluster.among, Cluster.belowLevel, Cluster.centre, Cluster.below,
      clusterAt, hδ]

omit [Fintype ι] in
theorem windowFst_aboveLevel (hδ : 0 ≤ δ) (E E' : S.NodeEvent) :
    (L.windowFst f a b E E' δ).aboveLevel = L.windowMid f a b E E' δ (L.height a) := by
  funext i
  rcases i with i | j
  · rcases i with i | i <;> rfl
  · simp [windowMid, windowFst, Cluster.among, Cluster.aboveLevel, Cluster.centre, Cluster.above,
      clusterAt, hδ]

omit [Fintype ι] in
theorem windowSnd_belowLevel (hδ : 0 ≤ δ) (E E' : S.NodeEvent) :
    (L.windowSnd f a b E E' δ).belowLevel = fun i =>
      L.windowMid f a b E E' δ (L.height b) (swapGroups ι _ _ i) := by
  funext i
  rcases i with i | j
  · rcases i with i | i <;> rfl
  · simp [windowMid, windowSnd, Cluster.among, Cluster.belowLevel, Cluster.centre, Cluster.below,
      clusterAt, hδ, swapGroups]

omit [Fintype ι] in
theorem windowSnd_aboveLevel (hδ : 0 ≤ δ) (E E' : S.NodeEvent) :
    (L.windowSnd f a b E E' δ).aboveLevel = L.windowAbove f a b E E' δ (L.height b) := by
  funext i
  rcases i with i | j
  · rcases i with i | i <;> rfl
  · simp [windowAbove, windowSnd, Cluster.among, Cluster.aboveLevel, Cluster.centre, Cluster.above,
      clusterAt, hδ]

omit [Fintype ι] in
theorem namedEnd_swap (E E' : S.NodeEvent) :
    (fun i => Cluster.aboveEnd (Cluster.belowEnd (L.namedEnd f) E'.event) E.event
      (swapGroups ι _ _ i)) = Cluster.belowEnd (Cluster.aboveEnd (L.namedEnd f) E.event) E'.event :=
  sumElim_swapGroups _ _ _

variable {E E' : S.NodeEvent}

omit [Fintype ι] in
/-- The lower cluster of a window with level events. -/
theorem windowFst_eq (hδ : 0 ≤ δ) (he : L.height a = L.height b) :
    L.windowFst f a b E E' δ =
      (L.eventCluster f a E δ).among (L.eventCluster f b E' δ).belowLevel := by
  refine Prod.ext (funext fun i => ?_) rfl
  rcases i with i | j
  · simp [windowFst, eventCluster, Cluster.among, Cluster.belowLevel, Cluster.others, he]
  · simp [windowFst, eventCluster, Cluster.among, Cluster.belowLevel, Cluster.centre,
        Cluster.below, clusterAt, he, hδ]

omit [Fintype ι] in
/-- The upper cluster of a window with level events. -/
theorem windowSnd_eq (hδ : 0 ≤ δ) (he : L.height a = L.height b) :
    L.windowSnd f a b E E' δ =
      (L.eventCluster f b E' δ).among (L.eventCluster f a E δ).aboveLevel := by
  refine Prod.ext (funext fun i => ?_) rfl
  rcases i with i | j
  · simp [windowSnd, eventCluster, Cluster.among, Cluster.aboveLevel, Cluster.others, he]
  · simp [windowSnd, eventCluster, Cluster.among, Cluster.aboveLevel, Cluster.centre,
        Cluster.above, clusterAt, he, hδ]

end Edges

end Layout

end Canon.Skein.RibbonLevel

end
