import Canon.Other.Proofs.Lemmas.Skein.RibbonLevel.DrawnChartStable
import Canon.Other.Proofs.Lemmas.Skein.RibbonLevel.DrawnRunEnds

/-!
# The lines of near layouts track the runs

A layout near the curves that orders its nodes as they do by the height and by finitely many
sheared coordinates has lines along the runs that begin and end as the runs do and keep their
order next to common ends.

## Main statements

* `Canon.Skein.RibbonLevel.Strands.Family.exists_tracking`
-/

noncomputable section

open Set Filter Topology

namespace Canon.Skein.RibbonLevel.Strands.Family

universe u v

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
  {K : Strands κ Coupon} {F : K.Family} {s : ℝ} {N : ℕ}

variable (F s) in
/-- The lines of the layout are `ρ`-near the curves at parameters at most two pieces away. -/
def IsLineNear (L : Layout (K.shape N)) (ρ : ℝ) : Prop :=
  ∀ (e : K.Curve) (x u : ℝ),
    (e.isRight → x ∈ Icc (0 : ℝ) (N + 1) ∧ u ∈ Icc (0 : ℝ) 1) → |x - u * (N + 1)| ≤ 2 →
      dist (polyLine (fun l => (K.grid N L e l).1) x) (F.curve e s u).1 ≤ ρ

/-- Coordinates of near points are near. -/
theorem abs_apply_sub_le {a b : Point} {ρ : ℝ} (h : dist a b ≤ ρ) (i : Fin 3) :
    |a i - b i| ≤ ρ := by
  have := (PiLp.norm_apply_le (a - b) i).trans ((dist_eq_norm a b).symm.trans_le h)
  simpa using this

namespace Run

variable {L : Layout (K.shape N)} (p : F.Run s)

/-- The node at an end is one of the window of the run. -/
theorem node_mem (hle : p.first L ≤ p.last L) (top : Bool) :
    (p.node L top : ℝ) ∈ Icc (p.first L : ℝ) (p.last L) := by
  cases hb : p.strandEnd.2 == top <;>
    simp [node, first, last, turnParam, hb] <;> simpa [first, last] using hle

/-- The line meets the extreme heights at the nodes of the ends. -/
theorem lineLo_hi_eq (hlong : ∀ p : F.Run s, 2 ≤ (N + 1 : ℝ) * (p.stop - p.start))
    (hfin : {z : K.Curve × ℝ | z.2 ∈ paramSet z.1 ∧ F.IsCut s z.1 z.2}.Finite) (hs : L.HasSlopes)
    (hKO : F.KeepsOrder s L fun z => z 1) :
    (p.lineLo L = p.line L (p.node L false) 1 ∧
      p.linePlace L (p.lineLo L) = p.line L (p.node L false)) ∧
    p.lineHi L = p.line L (p.node L true) 1 ∧
      p.linePlace L (p.lineHi L) = p.line L (p.node L true) := by
  have hlt : (p.first L : ℝ) < p.last L := Int.cast_lt.2 (p.first_lt_last hlong hfin)
  have hm := p.line_monotone hlong hfin hs hKO (L := L)
  have hi := p.injOn_line hlong hfin hs hKO (L := L)
  have hl := left_mem_Icc.2 hlt.le
  have hr := right_mem_Icc.2 hlt.le
  have e : p.lineLo L = p.line L (p.node L false) 1 ∧ p.lineHi L = p.line L (p.node L true) 1 := by
    cases hb : p.strandEnd.2 <;> simp only [hb, cond_false, cond_true] at hm <;>
      have h := hm hl hr hlt <;>
      simp [lineLo, lineHi, node, first, last, turnParam, hb] at h ⊢ <;>
      exact h.le
  refine ⟨⟨e.1, ?_⟩, e.2, ?_⟩
  · rw [e.1, linePlace, heightGraph_height hi (p.node_mem (Int.cast_le.1 hlt.le) false)]
  · rw [e.2, linePlace, heightGraph_height hi (p.node_mem (Int.cast_le.1 hlt.le) true)]

/-- A parameter of the line is near one of the run. -/
theorem exists_near {ρ : ℝ} (hN : F.IsLineNear s L ρ) {x : ℝ}
    (hx : x ∈ Icc (p.first L : ℝ) (p.last L)) :
    ∃ u ∈ Icc p.start p.stop, |x - u * (N + 1)| ≤ 1 ∧ dist (p.line L x) (p.path u) ≤ ρ := by
  have hM : (0 : ℝ) < N + 1 := by positivity
  have h₁ := (abs_le.1 (F.abs_turnIndex_sub_le (s := s) L p.curve p.start)).1
  have h₂ := (abs_le.1 (F.abs_turnIndex_sub_le (s := s) L p.curve p.stop)).2
  simp only [first, last] at hx
  obtain ⟨u, hu, hd⟩ : ∃ u ∈ Icc p.start p.stop, |x - u * (N + 1)| ≤ 1 := by
    by_cases ha : x < p.start * (N + 1)
    · exact ⟨p.start, left_mem_Icc.2 p.start_lt_stop.le,
        abs_le.2 ⟨by linarith [hx.1], by linarith⟩⟩
    by_cases hb : p.stop * (N + 1) < x
    · exact ⟨p.stop, right_mem_Icc.2 p.start_lt_stop.le,
        abs_le.2 ⟨by linarith, by linarith [hx.2]⟩⟩
    refine ⟨x / (N + 1), ⟨(le_div_iff₀ hM).2 (not_lt.1 ha), (div_le_iff₀ hM).2 (not_lt.1 hb)⟩, ?_⟩
    rw [div_mul_cancel₀ _ hM.ne', sub_self, abs_zero]
    exact zero_le_one
  refine ⟨u, hu, hd, hN p.curve x u (fun he => ⟨?_, p.subset_domain he hu⟩) (hd.trans one_le_two)⟩
  have a := Int.cast_le (R := ℝ).2 (F.turnIndex_mem_range (s := s) L p.isCut_start he).1
  have b := Int.cast_le (R := ℝ).2 (F.turnIndex_mem_range (s := s) L p.isCut_stop he).2
  push_cast at a b
  exact ⟨a.trans hx.1, hx.2.trans b⟩

/-- The line at the node of an end is near the end. -/
theorem dist_line_node {ρ : ℝ} (hN : F.IsLineNear s L ρ) (top : Bool) :
    dist (p.line L (p.node L top)) (p.path (p.turnParam top)) ≤ ρ := by
  refine hN p.curve _ _ (fun he => ⟨?_, (p.isCut_turnParam top).1.mem_Icc he⟩)
    ((F.abs_turnIndex_sub_le (s := s) L p.curve _).trans one_le_two)
  obtain ⟨a, b⟩ := F.turnIndex_mem_range (s := s) L (p.isCut_turnParam top).1 he
  exact ⟨by exact_mod_cast a, by simp only [node]; exact_mod_cast b⟩

/-- Heights near that of an end of a run are taken only near that end. -/
theorem eventually_near_end {δ : ℝ} (hδ : 0 < δ) (top : Bool) :
    ∀ᶠ σ in 𝓝[>] (0 : ℝ), ∀ u ∈ Icc p.start p.stop,
      |p.path u 1 - p.path (p.turnParam top) 1| ≤ σ → |u - p.turnParam top| < δ := by
  set t := p.turnParam top
  have hK : IsCompact (Icc p.start p.stop ∩ {u | δ ≤ |u - t|}) :=
    isCompact_Icc.inter_right (isClosed_le continuous_const (by fun_prop))
  obtain ⟨σ₀, hσ₀, hK'⟩ := hK.exists_forall_le' (f := fun u => |p.path u 1 - p.path t 1|) (a := 0)
    ((((PiLp.continuous_apply 2 _ 1).comp_continuousOn p.continuousOn_path).mono
      inter_subset_left).sub continuousOn_const).abs
    fun u hu => abs_pos.2 <| sub_ne_zero.2 fun h => by
      have := p.injOn_path hu.1 (p.isCut_turnParam top).2 h
      have h' : δ ≤ |u - t| := hu.2
      rw [this, sub_self, abs_zero] at h'
      linarith
  filter_upwards [Ioo_mem_nhdsGT hσ₀] with σ hσ u hu hd
  exact not_le.1 fun h => (hK' u ⟨hu, h⟩).not_gt (hd.trans_lt hσ.2)

end Run

variable (hR : F.IsRibbon s)
  (hleft : ∀ e, ∀ t ∈ Icc (0 : ℝ) 1,
    0 < F.velocity e s t 0 * (F.curve e s t).2 1 - F.velocity e s t 1 * (F.curve e s t).2 0)
  (hfin : {z : K.Curve × ℝ | z.2 ∈ paramSet z.1 ∧ F.IsCut s z.1 z.2}.Finite)
include hR hleft hfin

/-- Near layouts that keep the order of the heights and of finitely many sheared coordinates
track the chart of the runs. -/
theorem exists_tracking :
    ∃ R : Set ℝ, R.Finite ∧ ∀ᶠ σ in 𝓝[>] (0 : ℝ), ∀ᶠ ρ in 𝓝[>] (0 : ℝ),
      ∀ (N : ℕ) (L : Layout (K.shape N)), L.HasSlopes → F.KeepsOrder s L (fun z => z 1) →
        (∀ r ∈ R, F.KeepsOrder s L (shear r)) → F.IsLineNear s L ρ → 6 ≤ ρ * (N + 1) →
        (∀ c, dist (L.coupon c) (F.coupon c s) ≤ ρ) →
        (∀ p : F.Run s, 2 ≤ (N + 1 : ℝ) * (p.stop - p.start)) ∧
        (runChart hfin).IsTracking (fun c => F.coupon c s) σ ρ (polygonChart L hfin).lo
          (polygonChart L hfin).hi (polygonChart L hfin).place L.coupon ∧
        (∀ i, (runChart hfin).lo i ≤ -1 → (polygonChart L hfin).lo i ≤ -1) ∧
        ∀ i, 1 ≤ (runChart hfin).hi i → 1 ≤ (polygonChart L hfin).hi i := by
  classical
  have := finite_run hfin
  have hex : ∀ x : F.Run s × F.Run s × Bool, ∃ r, x.1 ≠ x.2.1 →
      x.1.path (x.1.turnParam x.2.2) = x.2.1.path (x.2.1.turnParam x.2.2) →
      shear r (x.1.away x.2.2) * shear r (x.2.1.away x.2.2) < 0 := fun x => by
    by_cases h : x.1 ≠ x.2.1 ∧
        x.1.path (x.1.turnParam x.2.2) = x.2.1.path (x.2.1.turnParam x.2.2)
    · obtain ⟨r, hr⟩ := hR.exists_shear hleft h.1 h.2
      exact ⟨r, fun _ _ => hr⟩
    · exact ⟨0, fun h₁ h₂ => absurd ⟨h₁, h₂⟩ h⟩
  choose r hr using hex
  refine ⟨range r, finite_range r, ?_⟩
  obtain ⟨δ, hδfall, hδ : 0 < δ⟩ :
      ∃ δ, (∀ x : F.Run s × F.Run s × Bool, x.1 ≠ x.2.1 →
        x.1.path (x.1.turnParam x.2.2) = x.2.1.path (x.2.1.turnParam x.2.2) →
        (x.1.Descends x.2.2 (shear (r x)) δ ∧ x.2.1.Descends x.2.2 (-shear (r x)) δ) ∨
          (x.1.Descends x.2.2 (-shear (r x)) δ ∧ x.2.1.Descends x.2.2 (shear (r x)) δ)) ∧
        δ ∈ Ioi 0 := by
    refine ((eventually_all.2 fun x => ?_).and
      (self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0))).exists
    refine eventually_imp_distrib_left.2 fun h₁ => eventually_imp_distrib_left.2 fun h₂ => ?_
    rcases mul_neg_iff.1 (hr x h₁ h₂) with ⟨a, b⟩ | ⟨a, b⟩
    · exact ((x.1.eventually_descends (φ := -shear (r x)) (by simpa using a)).and
        (x.2.1.eventually_descends b)).mono fun _ h => .inr h
    · exact ((x.1.eventually_descends a).and
        (x.2.1.eventually_descends (φ := -shear (r x)) (by simpa using b))).mono
        fun _ h => .inl h
  filter_upwards [eventually_all.2 fun p : F.Run s => eventually_all.2 fun top =>
      (eventually_nhdsGT_zero_mul_left two_pos
        (p.eventually_near_end (half_pos hδ) top) : ∀ᶠ σ in 𝓝[>] (0 : ℝ), _),
    eventually_all.2 fun p : F.Run s =>
      (Ioo_mem_nhdsGT (show (0 : ℝ) < (p.hi - p.lo) / 3 by linarith [p.lo_lt_hi]) :
        ∀ᶠ σ in 𝓝[>] (0 : ℝ), _),
    self_mem_nhdsWithin] with σ hend hσlen (hσ : 0 < σ)
  filter_upwards [Ioo_mem_nhdsGT hσ, Ioo_mem_nhdsGT hδ,
    eventually_all.2 fun p : F.Run s =>
      (Ioo_mem_nhdsGT (show (0 : ℝ) < p.stop - p.start by linarith [p.start_lt_stop]) :
        ∀ᶠ ρ in 𝓝[>] (0 : ℝ), _)]
    with ρ hρσ hρδ hρlen N L hs hKO hKOr hN hρN hcd
  have hM : (0 : ℝ) < N + 1 := by positivity
  have hlong : ∀ p : F.Run s, 2 ≤ (N + 1 : ℝ) * (p.stop - p.start) := fun p => by
    have := mul_le_mul_of_nonneg_right (hρlen p).2.le hM.le
    linarith
  -- the order next to a common end
  have order : ∀ (top : Bool) (p q : F.Run s),
      p.path (p.turnParam top) = q.path (q.turnParam top) →
      ∀ u ∈ Icc p.start p.stop, ∀ u' ∈ Icc q.start q.stop, u ≠ p.turnParam top →
        u' ≠ q.turnParam top → p.path u 1 = q.path u' 1 →
        |p.path u 1 - p.path (p.turnParam top) 1| ≤ σ → p.path u 0 < q.path u' 0 →
      ∀ x ∈ Icc (p.first L : ℝ) (p.last L), ∀ x' ∈ Icc (q.first L : ℝ) (q.last L),
        x ≠ p.node L top → x' ≠ q.node L top → p.line L x 1 = q.line L x' 1 →
        |p.line L x 1 - p.path (p.turnParam top) 1| ≤ σ → p.line L x 0 < q.line L x' 0 := by
    intro top p q he u hu u' hu' hne hne' hy hyσ hlt x hx x' hx' hxn hxn' hz hzσ
    have hpq : p ≠ q := by
      rintro rfl
      exact hlt.ne (by rw [p.injOn_path hu hu' hy])
    have near_u : ∀ (p : F.Run s) (u : ℝ), u ∈ Icc p.start p.stop →
        |p.path u 1 - p.path (p.turnParam top) 1| ≤ σ → |u - p.turnParam top| ≤ δ :=
      fun p u hu h => ((hend p top u hu (by linarith)).le.trans (by linarith))
    have near_x : ∀ (p : F.Run s) (x : ℝ), x ∈ Icc (p.first L : ℝ) (p.last L) →
        |p.line L x 1 - p.path (p.turnParam top) 1| ≤ σ →
        |x - p.turnParam top * (N + 1)| + 2 ≤ δ * (N + 1) := fun p x hx h => by
      obtain ⟨w, hw, hxw, hd⟩ := p.exists_near hN hx
      have := hend p top w hw (by
        have := abs_le.1 (abs_apply_sub_le hd 1)
        rw [abs_le] at h ⊢
        constructor <;> linarith [hρσ.2])
      have h6 : 6 ≤ δ * (N + 1) := hρN.trans (mul_le_mul_of_nonneg_right hρδ.2.le hM.le)
      have e := abs_add_le (x - w * (N + 1)) ((w - p.turnParam top) * (N + 1))
      rw [show x - w * (N + 1) + (w - p.turnParam top) * (N + 1) =
        x - p.turnParam top * (N + 1) by ring, abs_mul, abs_of_pos hM] at e
      have := mul_le_mul_of_nonneg_right this.le hM.le
      linarith
    have he1 : q.path (q.turnParam top) 1 = p.path (p.turnParam top) 1 := by rw [he]
    have node := Run.line_node_eq (L := L) hR he
    set R := r (p, q, top)
    have hK₁ : F.KeepsOrder s L (shear R) := hKOr R ⟨_, rfl⟩
    have hK₂ : F.KeepsOrder s L (-shear R : Point →L[ℝ] ℝ) := fun e l l' hl h => by
      simpa using hK₁ e l' l (fun he => (hl he).symm) (by simpa using h)
    rcases hδfall (p, q, top) hpq he with ⟨dp, dq⟩ | ⟨dp, dq⟩
    · have a := dp.line_lt hK₁ hx hxn (near_x p x hx hzσ)
      have b := dq.line_lt hK₂ hx' hxn' (near_x q x' hx' (by rw [he1, ← hz]; exact hzσ))
      rw [node] at a
      simp only [neg_apply, neg_lt_neg_iff, shear_apply] at a b
      rw [hz] at a
      linarith
    · have a := dp.path_lt hu (near_u p u hu hyσ) hne
      have b := dq.path_lt hu' (near_u q u' hu' (by rw [he1, ← hy]; exact hyσ)) hne'
      rw [he] at a
      simp only [neg_apply, neg_lt_neg_iff, shear_apply] at a b
      rw [hy] at a
      linarith
  have ends := fun p : F.Run s => p.lineLo_hi_eq hlong hfin hs hKO (L := L)
  have dlo : ∀ p : F.Run s, |p.lineLo L - p.lo| ≤ ρ ∧ |p.lineHi L - p.hi| ≤ ρ := fun p => by
    rw [(ends p).1.1, (ends p).2.1, p.lo_hi_eq.1, p.lo_hi_eq.2]
    exact ⟨abs_apply_sub_le (p.dist_line_node hN false) 1,
      abs_apply_sub_le (p.dist_line_node hN true) 1⟩
  have param : ∀ p : F.Run s, ∀ y ∈ Icc (p.lineLo L) (p.lineHi L),
      ∃ x ∈ Icc (p.first L : ℝ) (p.last L), p.line L x 1 = y ∧ p.linePlace L y = p.line L x :=
    fun p y hy => exists_heightGraph_eq (Int.cast_lt.2 (p.first_lt_last hlong hfin))
      (p.continuousOn_line hlong hfin) (p.injOn_line hlong hfin hs hKO) hy
  have pair : ∀ (p q : F.Run s) (top : Bool) (y₀ y : ℝ), y₀ ∈ Icc p.lo p.hi →
      y₀ ∈ Icc q.lo q.hi → p.path (p.turnParam top) = q.path (q.turnParam top) →
      y₀ ≠ p.path (p.turnParam top) 1 → |y₀ - p.path (p.turnParam top) 1| ≤ σ →
      p.place y₀ 0 < q.place y₀ 0 → y ∈ Icc (p.lineLo L) (p.lineHi L) →
      y ∈ Icc (q.lineLo L) (q.lineHi L) → y ≠ p.line L (p.node L top) 1 →
      |y - p.path (p.turnParam top) 1| ≤ σ → p.linePlace L y 0 < q.linePlace L y 0 := by
    intro p q top y₀ y hy₀ hy₀' he hne hσ₀ hlt hy hy' hyn hyσ
    obtain ⟨u, hu, e₁, e₂⟩ := p.exists_param hy₀
    obtain ⟨u', hu', f₁, f₂⟩ := q.exists_param hy₀'
    obtain ⟨x, hx, g₁, g₂⟩ := param p y hy
    obtain ⟨x', hx', k₁, k₂⟩ := param q y hy'
    rw [g₂, k₂]
    refine order top p q he u hu u' hu' (fun e => hne (by rw [← e₁, e]))
      (fun e => hne (by rw [← f₁, e, he])) (e₁.trans f₁.symm) (by rw [e₁]; exact hσ₀)
      (by rw [← e₂, ← f₂]; exact hlt) x hx x' hx' (fun e => hyn (by rw [← g₁, e]))
      (fun e => hyn (by rw [← k₁, e, Run.line_node_eq (L := L) hR he]))
      (g₁.trans k₁.symm) (by rw [g₁]; exact hyσ)
  refine ⟨hlong, ⟨fun i => (dlo _).1, fun i => (dlo _).2, fun i y hy => ?_, hcd,
    fun i c h₁ h₂ => ?_, fun i c h₁ h₂ => ?_, fun i j hij he => ?_, fun i j hij he => ?_⟩,
    fun i hi => ?_, fun i hi => ?_⟩
  all_goals simp only [polygonChart, runChart, Chart.moved] at *
  · set p := (runEquiv hfin).symm i
    obtain ⟨x, hx, h₁, h₂⟩ := param p y hy
    obtain ⟨u, hu, -, hd⟩ := p.exists_near hN hx
    refine ⟨by rw [h₂, h₁], p.path u 1, (p.place_path hu).1, ?_⟩
    rw [h₂, (p.place_path hu).2]
    exact hd
  · set p := (runEquiv hfin).symm i
    rw [p.place_lo_hi.1] at h₂
    have e := (Run.line_node_eq_coupon (L := L) hR (p := p) (top := false)).1 c h₂
    exact ⟨by rw [(ends p).1.1, e], by rw [(ends p).1.2, e]⟩
  · set p := (runEquiv hfin).symm i
    rw [p.place_lo_hi.2] at h₂
    have e := (Run.line_node_eq_coupon (L := L) hR (p := p) (top := true)).1 c h₂
    exact ⟨by rw [(ends p).2.1, e], by rw [(ends p).2.2, e]⟩
  · set p := (runEquiv hfin).symm i
    set q := (runEquiv hfin).symm j
    rw [p.place_lo_hi.1, q.place_lo_hi.1] at he
    have node := Run.line_node_eq (L := L) hR he
    refine ⟨by rw [(ends p).1.1, (ends q).1.1, node], by rw [(ends p).1.2, (ends q).1.2, node],
      fun hord y hy => ?_⟩
    have hp := hσlen p; have hq := hσlen q
    have h₁ := abs_le.1 (dlo p).1; have h₂ := abs_le.1 (dlo p).2
    have h₃ := abs_le.1 (dlo q).1; have h₄ := abs_le.1 (dlo q).2
    have hlq : q.lineLo L = p.lineLo L := by rw [(ends p).1.1, (ends q).1.1, node]
    refine pair p q false (p.lo + σ) y ⟨by linarith, by linarith [hp.2]⟩
      ⟨by linarith, by linarith [hq.2]⟩ he (by rw [← p.lo_hi_eq.1]; linarith)
      (by rw [← p.lo_hi_eq.1, add_sub_cancel_left, abs_of_pos hσ])
      (hord _ ⟨by linarith, le_rfl⟩) ⟨hy.1.le, by linarith [hy.2, hp.2, hρσ.2]⟩
      ⟨by linarith [hy.1], by linarith [hy.2, hq.2, hρσ.2]⟩
      (by rw [← (ends p).1.1]; exact hy.1.ne')
      (by rw [← p.lo_hi_eq.1, abs_le]; constructor <;> linarith [hy.1, hy.2, hρσ.2])
  · set p := (runEquiv hfin).symm i
    set q := (runEquiv hfin).symm j
    rw [p.place_lo_hi.2, q.place_lo_hi.2] at he
    have node := Run.line_node_eq (L := L) hR he
    refine ⟨by rw [(ends p).2.1, (ends q).2.1, node], by rw [(ends p).2.2, (ends q).2.2, node],
      fun hord y hy => ?_⟩
    have hp := hσlen p; have hq := hσlen q
    have h₁ := abs_le.1 (dlo p).1; have h₂ := abs_le.1 (dlo p).2
    have h₃ := abs_le.1 (dlo q).1; have h₄ := abs_le.1 (dlo q).2
    have hlq : q.lineHi L = p.lineHi L := by rw [(ends p).2.1, (ends q).2.1, node]
    refine pair p q true (p.hi - σ) y ⟨by linarith [hp.2], by linarith⟩
      ⟨by linarith [hq.2], by linarith⟩ he (by rw [← p.lo_hi_eq.2]; linarith)
      (by rw [← p.lo_hi_eq.2, sub_sub_cancel_left, abs_neg, abs_of_pos hσ])
      (hord _ ⟨le_rfl, by linarith⟩) ⟨by linarith [hy.1, hp.2, hρσ.2], hy.2.le⟩
      ⟨by linarith [hy.1, hq.2, hρσ.2], by linarith [hy.2]⟩
      (by rw [← (ends p).2.1]; exact hy.2.ne)
      (by rw [← p.lo_hi_eq.2, abs_le]; constructor <;> linarith [hy.1, hy.2, hρσ.2])
  · set p := (runEquiv hfin).symm i
    have hI := (hR.height_mem p.curve fun he => (p.isCut_turnParam false).1.mem_Icc he).1
    have e : p.path (p.turnParam false) 1 = -1 :=
      le_antisymm (p.lo_hi_eq.1 ▸ hi) hI
    rw [(ends p).1.1, (Run.line_node_eq_coupon hR).2 _ (.inl rfl) e]
  · set p := (runEquiv hfin).symm i
    have hI := (hR.height_mem p.curve fun he => (p.isCut_turnParam true).1.mem_Icc he).2
    have e : p.path (p.turnParam true) 1 = 1 :=
      le_antisymm hI (p.lo_hi_eq.2 ▸ hi)
    rw [(ends p).2.1, (Run.line_node_eq_coupon hR).2 _ (.inr rfl) e]

end Canon.Skein.RibbonLevel.Strands.Family

end
