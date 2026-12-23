import Canon.Other.Proofs.Lemmas.Skein.RibbonLevel.Approximation
import Canon.Other.Proofs.Lemmas.Skein.RibbonLevel.SegmentLevel

/-!
# The pieces of inscribed polygons and layouts near a layout

The nodes of a piece of an inscribed polygon are points of its curve at the two ends of its
interval of parameters, so with many pieces a piece is as short as one likes and as flat, steep or
framed as its curve. What depends continuously on a layout is nearly the same at all layouts near
it, which is said by a filter.

## Main definitions

* `Canon.Skein.RibbonLevel.Layout.nearby`: the filter of the layouts near a layout.

## Main statements

* `Canon.Skein.RibbonLevel.Strands.Family.polygon_segment`: the nodes of a piece.
* `Canon.Skein.RibbonLevel.Strands.Family.eventually_dir_lt`: pieces are short.
* `Canon.Skein.RibbonLevel.Strands.Family.eventually_frame_det_pos`: pieces keep their framing side.
-/

noncomputable section

open Set Filter Topology

namespace Canon.Skein.RibbonLevel

universe u v

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}

namespace Layout

variable {S : Shape κ Coupon} (L : Layout S)

/-- The layouts near a layout: with its ends and with nodes near its nodes. -/
def nearby : Filter (Layout S) :=
  comap (fun L' => (L'.vertex, L'.coupon)) (𝓝 (L.vertex, L.coupon)) ⊓
    𝓟 {L' | L'.bottom = L.bottom ∧ L'.top = L.top}

/-- What holds at all layouts near a layout holds within some distance of it. -/
theorem exists_isNear_of_eventually {Q : Layout S → Prop} (h : ∀ᶠ L' in L.nearby, Q L') :
    ∃ η > 0, ∀ L', L.IsNear L' η → Q L' := by
  rw [nearby, eventually_inf_principal, eventually_comap, Metric.eventually_nhds_iff] at h
  obtain ⟨η, hη, hQ⟩ := h
  refine ⟨η, hη, fun L' ⟨hb, ht, hv, hc⟩ => hQ ?_ L' rfl ⟨hb, ht⟩⟩
  rw [Prod.dist_eq, max_lt_iff, dist_pi_lt_iff hη, dist_pi_lt_iff hη]
  exact ⟨hv, hc⟩

theorem tendsto_vertex (v : Fin S.numVertices) :
    Tendsto (fun L' => L'.vertex v) L.nearby (𝓝 (L.vertex v)) :=
  Tendsto.mono_left
    ((((continuous_apply v).comp continuous_fst).tendsto (L.vertex, L.coupon)).comp tendsto_comap)
    inf_le_left

theorem tendsto_coupon (c : Fin S.numCoupons) :
    Tendsto (fun L' => L'.coupon c) L.nearby (𝓝 (L.coupon c)) :=
  Tendsto.mono_left
    ((((continuous_apply c).comp continuous_snd).tendsto (L.vertex, L.coupon)).comp tendsto_comap)
    inf_le_left

theorem eventually_ends : ∀ᶠ L' in L.nearby, L'.bottom = L.bottom ∧ L'.top = L.top :=
  Eventually.filter_mono inf_le_right (eventually_principal.2 fun _ h => h)

theorem tendsto_pos (n : S.Node) : Tendsto (fun L' => L'.pos n) L.nearby (𝓝 (L.pos n)) := by
  rcases n with v | c | i | j
  · exact (continuous_fst.tendsto _).comp (L.tendsto_vertex v)
  · exact L.tendsto_coupon c
  · exact tendsto_const_nhds.congr' (L.eventually_ends.mono fun L' h => by simp [pos, h.1])
  · exact tendsto_const_nhds.congr' (L.eventually_ends.mono fun L' h => by simp [pos, h.2])

theorem tendsto_height (a : Fin S.numVertices ⊕ Fin S.numCoupons) :
    Tendsto (fun L' => L'.height a) L.nearby (𝓝 (L.height a)) := by
  rcases a with v | c
  · exact ((PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 1).tendsto _).comp
      ((continuous_fst.tendsto _).comp (L.tendsto_vertex v))
  · exact ((PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 1).tendsto _).comp (L.tendsto_coupon c)

theorem tendsto_frame (k : Fin S.numSegments) (b : Bool) :
    Tendsto (fun L' => L'.frame k b) L.nearby (𝓝 (L.frame k b)) := by
  have hstop : ∀ a, Tendsto (fun L' => L'.stopFrame a) L.nearby (𝓝 (L.stopFrame a)) := by
    rintro (p | i | j) <;>
      exact tendsto_const_nhds.congr' (L.eventually_ends.mono fun L' h => by
        simp [stopFrame, h.1, h.2])
  cases b
  · rcases h : S.tail k with v | a <;> simp only [frame, h, Sum.elim_inl, Sum.elim_inr]
    exacts [(continuous_snd.tendsto _).comp (L.tendsto_vertex v), hstop a.1]
  · rcases h : S.head k with v | a <;> simp only [frame, h, Sum.elim_inl, Sum.elim_inr]
    exacts [(continuous_snd.tendsto _).comp (L.tendsto_vertex v), hstop a.1]

theorem tendsto_dir (k : Fin S.numSegments) :
    Tendsto (fun L' => L'.dir k) L.nearby (𝓝 (L.dir k)) :=
  (L.tendsto_pos _).sub (L.tendsto_pos _)

end Layout

namespace Strands.Family

variable {K : Strands κ Coupon} {F : K.Family} {s : ℝ}

/-- The parameter of the beginning or the end of a piece. -/
def pieceParam (N : ℕ) (j : Fin (N + 1)) (b : Bool) : ℝ :=
  ((j : ℕ) + if b then 1 else 0) / (N + 1 : ℝ)

lemma pieceParam_lt (N : ℕ) (j : Fin (N + 1)) : pieceParam N j false < pieceParam N j true := by
  simp only [pieceParam, if_true, Bool.false_eq_true, if_false]
  gcongr
  linarith

lemma pieceParam_mem (N : ℕ) (j : Fin (N + 1)) (b : Bool) :
    pieceParam N j b ∈ Icc (0 : ℝ) 1 := by
  have hj : ((j : ℕ) : ℝ) ≤ N := by exact_mod_cast Nat.lt_succ_iff.1 j.isLt
  refine ⟨by simp only [pieceParam]; positivity, ?_⟩
  rw [pieceParam, div_le_one (by positivity)]
  split_ifs <;> linarith

lemma piece_subset (N : ℕ) (j : Fin (N + 1)) :
    Icc (pieceParam N j false) (pieceParam N j true) ⊆ Icc (0 : ℝ) 1 :=
  Icc_subset_Icc (pieceParam_mem N j false).1 (pieceParam_mem N j true).2

lemma pieceParam_sub (N : ℕ) (j : Fin (N + 1)) :
    pieceParam N j true - pieceParam N j false = 1 / (N + 1 : ℝ) := by
  simp [pieceParam, ← sub_div]

/-- A parameter lies inside one piece only. -/
lemma pieceParam_unique {N : ℕ} {j j' : Fin (N + 1)} {u : ℝ}
    (h : u ∈ Ioo (pieceParam N j false) (pieceParam N j true))
    (h' : u ∈ Ioo (pieceParam N j' false) (pieceParam N j' true)) : j = j' := by
  simp only [pieceParam, mem_Ioo, if_true, Bool.false_eq_true, if_false, add_zero] at h h'
  have hN : (0 : ℝ) < N + 1 := by positivity
  rw [div_lt_iff₀ hN, lt_div_iff₀ hN] at h h'
  have h1 : (j : ℕ) < (j' : ℕ) + 1 := by exact_mod_cast (lt_trans h.1 h'.2)
  have h2 : (j' : ℕ) < (j : ℕ) + 1 := by exact_mod_cast (lt_trans h'.1 h.2)
  exact Fin.ext (by omega)

/-- The nodes of a piece of an inscribed polygon lie on its curve. -/
lemma polygon_segment (hs : F.IsRibbon s) (N : ℕ) (e : K.Curve) (j : Fin (N + 1)) (b : Bool) :
    ((F.polygon N s).pos ((K.shape N).node (K.segment N e j) b),
        (F.polygon N s).frame (K.segment N e j) b) = F.curve e s (pieceParam N j b) := by
  have hj : ((j : ℕ) : ℤ) ≤ N := by exact_mod_cast Nat.lt_succ_iff.1 j.isLt
  have key : ∀ l : ℤ, 0 ≤ l → l ≤ N + 1 →
      K.grid N (F.polygon N s) e l = F.curve e s (l / (N + 1 : ℝ)) := fun l h0 h1 => by
    rcases e with i | i
    exacts [grid_polygon_loop N s i l, grid_polygon_edge hs N i h0 h1]
  cases b
  · rw [← grid_tail, key _ (by positivity) (by omega)]
    simp [pieceParam]
  · rw [← grid_head, key _ (by positivity) (by omega)]
    simp [pieceParam]

lemma polygon_pos (hs : F.IsRibbon s) (N : ℕ) (e : K.Curve) (j : Fin (N + 1)) (b : Bool) :
    (F.polygon N s).pos ((K.shape N).node (K.segment N e j) b) =
      (F.curve e s (pieceParam N j b)).1 :=
  congrArg Prod.fst (polygon_segment hs N e j b)

lemma polygon_frame (hs : F.IsRibbon s) (N : ℕ) (e : K.Curve) (j : Fin (N + 1)) (b : Bool) :
    (F.polygon N s).frame (K.segment N e j) b = (F.curve e s (pieceParam N j b)).2 :=
  congrArg Prod.snd (polygon_segment hs N e j b)

lemma unit_subset_window (e : K.Curve) : Icc (0 : ℝ) 1 ⊆ K.window e := by
  rcases e with i | i
  · exact Icc_subset_Icc (by norm_num) (by norm_num)
  · exact subset_rfl

variable (F) (s) in
lemma continuousOn_data (e : K.Curve) :
    ContinuousOn (fun t => (F.curve e s t, F.velocity e s t)) (Icc (0 : ℝ) 1) := by
  have h : MapsTo (fun t : ℝ => ((s, t) : ℝ × ℝ)) (Icc 0 1) (univ ×ˢ K.window e) :=
    fun t ht => ⟨trivial, unit_subset_window e ht⟩
  exact ((F.continuousOn_curve e).comp (by fun_prop) h).prodMk
    ((F.continuousOn_velocity e).comp (by fun_prop) h)

variable (F) (s) in
/-- With many pieces the curves and their velocities vary little on each piece. -/
lemma eventually_segment_dist {ε : ℝ} (hε : 0 < ε) : ∀ᶠ N : ℕ in atTop, ∀ e (j : Fin (N + 1)),
    ∀ t ∈ Icc (pieceParam N j false) (pieceParam N j true),
    ∀ t' ∈ Icc (pieceParam N j false) (pieceParam N j true),
      dist (F.curve e s t, F.velocity e s t) (F.curve e s t', F.velocity e s t') < ε := by
  have key : ∀ e : K.Curve, ∀ᶠ N : ℕ in atTop, ∀ j : Fin (N + 1),
      ∀ t ∈ Icc (pieceParam N j false) (pieceParam N j true),
      ∀ t' ∈ Icc (pieceParam N j false) (pieceParam N j true),
        dist (F.curve e s t, F.velocity e s t) (F.curve e s t', F.velocity e s t') < ε := by
    intro e
    obtain ⟨δ, hδ, hu⟩ := Metric.uniformContinuousOn_iff.1
      (isCompact_Icc.uniformContinuousOn_of_continuous (continuousOn_data F s e)) ε hε
    filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually (Iio_mem_nhds hδ)]
      with N hN j t ht t' ht'
    refine hu t (piece_subset N j ht) t' (piece_subset N j ht') ?_
    have := pieceParam_sub N j
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [ht.1, ht.2, ht'.1, ht'.2, (show (1 : ℝ) / (N + 1) < δ from hN)]
  simpa only [eventually_all] using key

/-- With many pieces no piece rises or falls by more than a given amount. -/
lemma eventually_dir_lt (hs : F.IsRibbon s) {g : ℝ} (hg : 0 < g) :
    ∀ᶠ N : ℕ in atTop, ∀ k, |(F.polygon N s).dir k 1| < g := by
  filter_upwards [eventually_segment_dist F s hg] with N hN k
  obtain ⟨e, j, rfl⟩ := K.exists_segment_eq N k
  have h := hN e j _ (right_mem_Icc.2 (pieceParam_lt N j).le) _
    (left_mem_Icc.2 (pieceParam_lt N j).le)
  rw [Layout.dir_apply_one, polygon_pos hs, polygon_pos hs]
  refine lt_of_le_of_lt ?_ h
  refine le_trans ?_ ((le_max_left _ _).trans (le_max_left _ _))
  rw [dist_eq_norm]
  simpa using PiLp.norm_apply_le
    ((F.curve e s (pieceParam N j true)).1 - (F.curve e s (pieceParam N j false)).1) 1

/-- A curve is differentiable on the unit interval with its velocity as derivative. -/
lemma hasDerivWithinAt_unit (e : K.Curve) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    HasDerivWithinAt (fun u => (F.curve e s u).1) (F.velocity e s t) (Icc 0 1) t :=
  (F.hasDerivWithinAt_curve e s (unit_subset_window e ht)).mono (unit_subset_window e)

/-- A linear combination of the first two coordinates of a curve with positive derivative on an
interval increases over it. -/
lemma combination_lt (e : K.Curve) {a b u v : ℝ} (huv : u < v) (hsub : Icc u v ⊆ Icc (0 : ℝ) 1)
    (h : ∀ t ∈ Icc u v, 0 < a * F.velocity e s t 0 + b * F.velocity e s t 1) :
    a * (F.curve e s u).1 0 + b * (F.curve e s u).1 1 <
      a * (F.curve e s v).1 0 + b * (F.curve e s v).1 1 := by
  have hd : ∀ t ∈ Icc u v,
      HasDerivWithinAt (fun w => a * (F.curve e s w).1 0 + b * (F.curve e s w).1 1)
        (a * F.velocity e s t 0 + b * F.velocity e s t 1) (Icc u v) t := fun t ht => by
    have hc : ∀ i : Fin 3, HasDerivWithinAt (fun w => (F.curve e s w).1 i)
        (F.velocity e s t i) (Icc u v) t := fun i =>
      (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivWithinAt t
        ((hasDerivWithinAt_unit e (hsub ht)).mono hsub)
    exact ((hc 0).const_mul a).add ((hc 1).const_mul b)
  refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc u v)
    (fun t ht => (hd t ht).continuousWithinAt)
    (fun t ht => (hd t (interior_subset ht)).mono interior_subset)
    (fun t ht => h t (interior_subset ht)) (left_mem_Icc.2 huv.le) (right_mem_Icc.2 huv.le) huv

/-- If the curves are framed to the left, so are the pieces with many pieces. -/
lemma eventually_frame_det_pos (hs : F.IsRibbon s)
    (hleft : ∀ q, ∀ t ∈ Icc (0 : ℝ) 1,
      0 < F.velocity q s t 0 * (F.curve q s t).2 1 - F.velocity q s t 1 * (F.curve q s t).2 0) :
    ∀ᶠ N : ℕ in atTop, ∀ k b, 0 < (F.polygon N s).dir k 0 * (F.polygon N s).frame k b 1 -
      (F.polygon N s).dir k 1 * (F.polygon N s).frame k b 0 := by
  -- the positive numbers stay positive for nearby velocities and framings
  have hmargin : ∀ e : K.Curve, ∃ ε > 0, ∀ t ∈ Icc (0 : ℝ) 1, ∀ x : (Point × Point) × Point,
      dist x (F.curve e s t, F.velocity e s t) < ε → 0 < x.2 0 * x.1.2 1 - x.2 1 * x.1.2 0 := by
    intro e
    obtain ⟨ε, hε, hε0 : 0 < ε⟩ := ((eventually_mem_of_isCompact isCompact_Icc
      (continuousOn_data F s e)
      (isOpen_lt (f := fun _ : (Point × Point) × Point => (0 : ℝ))
        (g := fun x => x.2 0 * x.1.2 1 - x.2 1 * x.1.2 0) continuous_const (by fun_prop))
      fun t ht => hleft e t ht).and self_mem_nhdsWithin).exists
    exact ⟨ε, hε0, fun t ht x hx => hε t ht x hx.le⟩
  choose ε hε hpos using hmargin
  have hall : ∀ e, ∀ᶠ N : ℕ in atTop, ∀ (j : Fin (N + 1)) b,
      0 < (F.polygon N s).dir (K.segment N e j) 0 * (F.polygon N s).frame (K.segment N e j) b 1 -
        (F.polygon N s).dir (K.segment N e j) 1 *
          (F.polygon N s).frame (K.segment N e j) b 0 := by
    intro e
    filter_upwards [eventually_segment_dist F s (hε e)] with N hN j b
    have hlt := pieceParam_lt N j
    set u := pieceParam N j b
    have hu : u ∈ Icc (pieceParam N j false) (pieceParam N j true) := by
      cases b
      exacts [left_mem_Icc.2 hlt.le, right_mem_Icc.2 hlt.le]
    have key := combination_lt (F := F) (s := s) e (a := (F.curve e s u).2 1)
      (b := -(F.curve e s u).2 0) hlt (piece_subset N j) fun t ht => by
        have h := hpos e u (piece_subset N j hu)
          ((((F.curve e s u).1, (F.curve e s u).2), F.velocity e s t)) ?_
        · linarith [h]
        · refine lt_of_le_of_lt ?_ (hN e j t ht u hu)
          rw [Prod.dist_eq (x := (((F.curve e s u).1, (F.curve e s u).2), F.velocity e s t))]
          exact max_le (by simp) (le_max_right _ _)
    simp only [Layout.dir, polygon_pos hs, polygon_frame hs, PiLp.sub_apply]
    linarith [key]
  rw [← eventually_all] at hall
  filter_upwards [hall] with N hN k b
  obtain ⟨e, j, rfl⟩ := K.exists_segment_eq N k
  exact hN e j b

/-- The velocities at one point are equal, a circle being the same after a period. -/
lemma IsRibbon.eq_velocity (hs : F.IsRibbon s) {e e' : K.Curve} {t t' : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) (ht' : t' ∈ Icc (0 : ℝ) 1)
    (h : (F.curve e s t).1 = (F.curve e' s t').1) (hc : ∀ c, (F.curve e s t).1 ≠ F.coupon c s) :
    e = e' ∧ F.velocity e s t = F.velocity e' s t' := by
  obtain ⟨m, hm, hm'⟩ := exists_mem_paramSet (unit_subset_window e ht)
  obtain ⟨n, hn, hn'⟩ := exists_mem_paramSet (unit_subset_window e' ht')
  rcases hs.embedded e e' _ hm' _ hn'
    (by rw [F.curve_add_intCast hm, F.curve_add_intCast hn]; exact h) with
    ⟨rfl, he⟩ | ⟨-, -, c, hcc, -⟩
  · exact ⟨rfl, by rw [← F.velocity_add_intCast hm s t, he, F.velocity_add_intCast hn]⟩
  · rw [F.curve_add_intCast hm] at hcc
    exact absurd hcc (hc c)

end Strands.Family

end Canon.Skein.RibbonLevel

end
