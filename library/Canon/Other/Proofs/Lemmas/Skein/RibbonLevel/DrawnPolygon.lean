import Canon.Other.Proofs.Lemmas.Skein.RibbonLevel.DrawnLayout
import Canon.Other.Proofs.Lemmas.Skein.RibbonLevel.DrawnTurns
import Mathlib.Order.Monotone.Union

/-!
# The chart of the runs of a polygon

A layout that turns next to the turns of curves has one line for each run between two turns, the
graph of a function of the height. These lines form a chart, with the colours and directions of
the runs, that reads the layout.

## Main definitions

* `Canon.Skein.RibbonLevel.Strands.Family.polygonChart`: the chart of the lines of a layout along
  the runs.

## Main statements

* `Canon.Skein.RibbonLevel.Strands.Family.exists_isRead_polygonChart`
-/

noncomputable section

open Set Filter Topology

namespace Canon.Skein.RibbonLevel

universe u v

section PolyLine

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (V : ℤ → E)

/-- A polygonal line is continuous. -/
theorem continuousOn_polyLine {a b : ℤ} (h : a ≤ b) :
    ContinuousOn (polyLine V) (Icc (a : ℝ) b) := by
  induction b, h using Int.leInduction with
  | base => rw [Icc_self]; exact continuousOn_singleton _ _
  | succ b hb ih =>
    rw [← Icc_union_Icc_eq_Icc (b := (b : ℝ)) (Int.cast_le.2 hb) (by push_cast; linarith)]
    refine ih.union_of_isClosed ?_ isClosed_Icc isClosed_Icc
    refine ((by fun_prop : Continuous fun x : ℝ =>
      (1 - (x - b)) • V b + (x - b) • V (b + 1)).continuousOn).congr fun x hx => ?_
    have ht : x - b ∈ Icc (0 : ℝ) 1 :=
      ⟨by linarith [hx.1], by have := hx.2; push_cast at this; linarith⟩
    simpa using polyLine_intCast_add V b ht

/-- A polygonal line through increasing numbers increases. -/
theorem strictMonoOn_polyLine (W : ℤ → ℝ) {a b : ℤ} (hab : a ≤ b)
    (h : ∀ l, a ≤ l → l < b → W l < W (l + 1)) :
    StrictMonoOn (polyLine W) (Icc (a : ℝ) b) := by
  induction b, hab using Int.leInduction with
  | base => rw [Icc_self]; exact (subsingleton_singleton).strictMonoOn _
  | succ b hb ih =>
    have hle : (b : ℝ) ≤ (b + 1 : ℤ) := by push_cast; linarith
    rw [← Icc_union_Icc_eq_Icc (Int.cast_le.2 hb) hle]
    refine (ih fun l h₁ h₂ => h l h₁ (by omega)).union ?_ (isGreatest_Icc (Int.cast_le.2 hb))
      (isLeast_Icc hle)
    intro x hx y hy hxy
    have e : ∀ {z : ℝ}, z ∈ Icc (b : ℝ) (b + 1 : ℤ) →
        polyLine W z = W b + (z - b) * (W (b + 1) - W b) := fun {z} hz => by
      have hz₂ := hz.2
      push_cast at hz₂
      have := polyLine_intCast_add W b (t := z - b) ⟨by linarith [hz.1], by linarith⟩
      rw [add_sub_cancel] at this
      rw [this, smul_eq_mul, smul_eq_mul]
      ring
    rw [e hx, e hy]
    nlinarith [h b hb (by omega)]

end PolyLine

namespace Strands.Family

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
  {K : Strands κ Coupon} {F : K.Family} {s : ℝ} {N : ℕ} (L : Layout (K.shape N))

namespace Run

variable (p : F.Run s)

/-- The line of a layout along the curve of a run, one unit of parameter to a piece. -/
def line (x : ℝ) : Point := polyLine (fun l => (K.grid N L p.curve l).1) x

/-- The number of the node of a layout at the start of a run. -/
def first : ℤ := F.turnIndex s L p.curve p.start

/-- The number of the node of a layout at the end of a run. -/
def last : ℤ := F.turnIndex s L p.curve p.stop

/-- The lowest height of the line along a run. -/
def lineLo : ℝ := min (p.line L (p.first L) 1) (p.line L (p.last L) 1)

/-- The highest height of the line along a run. -/
def lineHi : ℝ := max (p.line L (p.first L) 1) (p.line L (p.last L) 1)

/-- The point of the line along a run at a height. -/
def linePlace : ℝ → Point := heightGraph (p.line L) (p.first L) (p.last L)

/-- At whole parameters the line is at the nodes. -/
theorem line_intCast (l : ℤ) : p.line L l = (K.grid N L p.curve l).1 :=
  polyLine_intCast _ l

/-- The height of the line is the line of the heights. -/
theorem line_one (x : ℝ) :
    p.line L x 1 = polyLine (fun l => (K.grid N L p.curve l).1 1) x := by
  simp [line, polyLine]

end Run

/-- The chart of the lines of a layout along the runs. -/
def polygonChart (hfin : {z : K.Curve × ℝ | z.2 ∈ paramSet z.1 ∧ F.IsCut s z.1 z.2}.Finite) :
    Chart κ :=
  (runChart hfin).moved (fun i => ((runEquiv hfin).symm i).lineLo L)
    (fun i => ((runEquiv hfin).symm i).lineHi L) fun i => ((runEquiv hfin).symm i).linePlace L

variable {L} (hlong : ∀ p : F.Run s, 2 ≤ (N + 1 : ℝ) * (p.stop - p.start))
include hlong

/-- Later cuts have later nodes. -/
theorem turnIndex_lt_turnIndex
    (hfin : {z : K.Curve × ℝ | z.2 ∈ paramSet z.1 ∧ F.IsCut s z.1 z.2}.Finite) {e : K.Curve}
    {c c' : ℝ} (hc : F.IsCut s e c) (hc' : F.IsCut s e c') (h : c < c') :
    F.turnIndex s L e c < F.turnIndex s L e c' := by
  obtain ⟨b, hb, hcb, hn⟩ := exists_next_isCut hfin e (t := c) fun he =>
    h.trans_le (hc'.mem_Icc he).2
  obtain ⟨p, m, -, -, e₁, e₂⟩ := exists_run_of_cuts hc hb hcb hn
  have hbc : b ≤ c' := le_of_not_gt fun hlt => hn c' ⟨h, hlt⟩ hc'
  have h2 := hlong p
  rw [e₁, e₂, add_sub_add_right_eq_sub] at h2
  have hge : 2 ≤ (N + 1 : ℝ) * (c' - c) :=
    h2.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
  obtain ⟨-, a₁⟩ := F.turnIndex_mem (s := s) L e c
  obtain ⟨b₀, -⟩ := F.turnIndex_mem (s := s) L e c'
  have : ⌊c * (N + 1 : ℝ)⌋ + 2 ≤ ⌊c' * (N + 1 : ℝ)⌋ := by
    refine Int.le_floor.2 ?_
    push_cast
    nlinarith [Int.floor_le (c * (N + 1 : ℝ))]
  omega

/-- The node at the end of a run is later than that at its start. -/
theorem Run.first_lt_last
    (hfin : {z : K.Curve × ℝ | z.2 ∈ paramSet z.1 ∧ F.IsCut s z.1 z.2}.Finite) (p : F.Run s) :
    p.first L < p.last L :=
  turnIndex_lt_turnIndex hlong hfin p.isCut_start p.isCut_stop p.start_lt_stop

variable (hfin : {z : K.Curve × ℝ | z.2 ∈ paramSet z.1 ∧ F.IsCut s z.1 z.2}.Finite)
  (hs : L.HasSlopes) (hKO : F.KeepsOrder s L fun z => z 1)
include hfin hs hKO

/-- The heights along the line of a run are strictly monotone, in the sense of the run. -/
theorem Run.line_monotone (p : F.Run s) :
    bif p.strandEnd.2 then
      StrictMonoOn (fun x => p.line L x 1) (Icc (p.first L : ℝ) (p.last L))
      else StrictAntiOn (fun x => p.line L x 1) (Icc (p.first L : ℝ) (p.last L)) := by
  have hle := (p.first_lt_last hlong hfin (L := L)).le
  have step := fun l h₁ h₂ => (Run.grid_step hs hKO p (hlong p) (l := l) h₁ h₂).2
  simp only [Run.line_one]
  cases hup : p.strandEnd.2 <;> simp only [hup, cond_false, cond_true] at step ⊢
  · have := strictMonoOn_polyLine (fun l => -(K.grid N L p.curve l).1 1) hle
      fun l h₁ h₂ => neg_lt_neg (step l h₁ h₂)
    intro x hx y hy hxy
    have := this hx hy hxy
    simp only [polyLine, smul_eq_mul] at this ⊢
    linarith
  · exact strictMonoOn_polyLine _ hle step

/-- The line of a run meets every height once. -/
theorem Run.injOn_line (p : F.Run s) :
    InjOn (fun x => p.line L x 1) (Icc (p.first L : ℝ) (p.last L)) := by
  have h := p.line_monotone hlong hfin hs hKO (L := L)
  cases hup : p.strandEnd.2 <;> simp only [hup, cond_false, cond_true] at h
  exacts [h.injOn, h.injOn]

omit hs hKO in
/-- The line of a run is continuous. -/
theorem Run.continuousOn_line (p : F.Run s) :
    ContinuousOn (p.line L) (Icc (p.first L : ℝ) (p.last L)) :=
  continuousOn_polyLine _ (p.first_lt_last hlong hfin).le

/-- The lines along the runs are graphs over intervals of positive length. -/
theorem isGraphs_polygonChart :
    (polygonChart L hfin).IsGraphs ∧
      ∀ i, (polygonChart L hfin).lo i < (polygonChart L hfin).hi i := by
  have key : ∀ p : F.Run s, p.lineLo L < p.lineHi L ∧
      ContinuousOn (p.linePlace L) (Icc (p.lineLo L) (p.lineHi L)) ∧
      ∀ y ∈ Icc (p.lineLo L) (p.lineHi L), p.linePlace L y 1 = y := fun p => by
    have hab : (p.first L : ℝ) < p.last L := Int.cast_lt.2 (p.first_lt_last hlong hfin)
    have hc := p.continuousOn_line hlong hfin (L := L)
    have hi := p.injOn_line hlong hfin hs hKO (L := L)
    refine ⟨min_lt_max.2 fun h => hab.ne (hi (left_mem_Icc.2 hab.le) (right_mem_Icc.2 hab.le) h),
      continuousOn_heightGraph hab hc hi, fun y hy => ?_⟩
    obtain ⟨x, -, e₁, e₂⟩ := exists_heightGraph_eq hab hc hi hy
    rw [Run.linePlace, e₂, e₁]
  exact ⟨fun i => ⟨(key _).1.le, (key _).2⟩, fun i => (key _).1⟩

omit hs hKO in
/-- Windows of runs that share a piece belong to one run. -/
theorem Run.eq_of_mem_window {p q : F.Run s} {l : ℤ} {m : ℤ} (he : p.curve = q.curve)
    (hm : p.curve.isRight → m = 0) (hl : p.first L ≤ l ∧ l < p.last L)
    (hl' : q.first L ≤ l + m * (N + 1) ∧ l + m * (N + 1) < q.last L) : p = q := by
  have key : ∀ c, F.IsCut s p.curve c → F.IsCut s q.curve (c + m) ∧
      F.turnIndex s L q.curve (c + m) = F.turnIndex s L p.curve c + m * (N + 1) := fun c hc => by
    rw [← he]
    rcases hp : p.curve with i | i
    · rw [hp] at hc
      exact ⟨hc.add_intCast m, turnIndex_add_intCast L i c m⟩
    · rw [hp] at hc
      simp [hm (by rw [hp]; rfl), hc]
  obtain ⟨hs₀, et₀⟩ := key _ p.isCut_start
  obtain ⟨hs₁, et₁⟩ := key _ p.isCut_stop
  have h₀ : p.start + m < q.stop := by
    by_contra! h
    rcases h.eq_or_lt with h | h
    · simp only [Run.first, Run.last, h] at *; omega
    · have := turnIndex_lt_turnIndex hlong hfin (L := L) q.isCut_stop hs₀ h
      simp only [Run.first, Run.last] at *; omega
  have h₁ : q.start < p.stop + m := by
    by_contra! h
    rcases h.eq_or_lt with h | h
    · simp only [Run.first, Run.last, ← h] at *; omega
    · have := turnIndex_lt_turnIndex hlong hfin (L := L) hs₁ q.isCut_start h
      simp only [Run.first, Run.last] at *; omega
  obtain ⟨t, ht₁, ht₂⟩ := exists_between (show max (p.start + m) q.start <
      min (p.stop + m) q.stop from max_lt (lt_min (by linarith [p.start_lt_stop]) h₀)
        (lt_min h₁ q.start_lt_stop))
  obtain ⟨a₁, a₂⟩ := max_lt_iff.1 ht₁
  obtain ⟨b₁, b₂⟩ := lt_min_iff.1 ht₂
  exact Run.eq_of_mem (t := t - m) he hm ⟨by linarith, by linarith⟩
    (by simpa using ⟨a₂, b₂⟩)

omit hs hKO hlong in
/-- Every piece lies in the window of a run. -/
theorem exists_window (e : K.Curve) (j : Fin (N + 1)) :
    ∃ (p : F.Run s) (l : ℤ), p.first L ≤ l ∧ l < p.last L ∧ p.curve = e ∧
      K.pieceAt N p.curve l = K.segment N e j := by
  classical
  have hM : (0 : ℝ) < N + 1 := by positivity
  have bound : ∀ c, F.turnIndex s L e c ≤ ((j : ℕ) : ℤ) → c ≤ (((j : ℕ) : ℝ) + 1) / (N + 1) :=
    fun c hc => by
      have h₁ := (abs_le.1 (F.abs_turnIndex_sub_le (s := s) L e c)).1
      have h₂ : (F.turnIndex s L e c : ℝ) ≤ (j : ℕ) := by exact_mod_cast hc
      rw [le_div_iff₀ hM]
      linarith
  obtain ⟨c₀, hc₀, hj₀⟩ : ∃ c, F.IsCut s e c ∧ F.turnIndex s L e c ≤ (j : ℕ) := by
    rcases e with i | i
    · obtain ⟨c, hc⟩ := exists_isCut_loop (F := F) (s := s) i
      refine ⟨c + (⌊((j : ℕ) - 1 : ℝ) / (N + 1) - c⌋ : ℤ), hc.add_intCast _, ?_⟩
      have h₁ := (abs_le.1 (F.abs_turnIndex_sub_le (s := s) L (.inl i)
        (c + (⌊((j : ℕ) - 1 : ℝ) / (N + 1) - c⌋ : ℤ)))).2
      have h₂ := mul_le_mul_of_nonneg_right
        (Int.floor_le (((j : ℕ) - 1 : ℝ) / (N + 1) - c)) hM.le
      rw [sub_mul, div_mul_cancel₀ _ hM.ne'] at h₂
      refine Int.cast_le (R := ℝ).1 ?_
      push_cast
      linarith
    · exact ⟨0, .inl ⟨rfl, .inl rfl⟩, by rw [(F.turnIndex_end (s := s) L i).1]; omega⟩
  obtain ⟨c, ⟨hc, hcj, hc₀c⟩, hmax⟩ := Set.exists_max_image
    {c | F.IsCut s e c ∧ F.turnIndex s L e c ≤ ((j : ℕ) : ℤ) ∧ c₀ ≤ c} id
    ((finite_isCut hfin e c₀ ((((j : ℕ) : ℝ) + 1) / (N + 1))).subset
      fun c hc => ⟨hc.1, hc.2.2, bound c hc.2.1⟩) ⟨c₀, hc₀, hj₀, le_rfl⟩
  obtain ⟨b, hb, hcb, hn⟩ := exists_next_isCut hfin e (t := c) fun he => by
    refine (hc.mem_Icc he).2.lt_of_ne fun h1 => ?_
    obtain ⟨i, rfl⟩ : ∃ i, e = .inr i := by rcases e with i | i <;> simp at he ⊢
    rw [h1, (F.turnIndex_end (s := s) L i).2] at hcj
    omega
  have hbj : ((j : ℕ) : ℤ) < F.turnIndex s L e b := lt_of_not_ge fun h =>
    (hmax b ⟨hb, h, hc₀c.trans hcb.le⟩).not_gt hcb
  obtain ⟨p, m, hm, rfl, e₁, e₂⟩ := exists_run_of_cuts hc hb hcb hn
  refine ⟨p, ((j : ℕ) : ℤ) + m * (N + 1), ?_, ?_, rfl,
    by rw [pieceAt, wrap_add_mul, wrap_natCast]⟩
  all_goals
    simp only [Run.first, Run.last, e₁, e₂]
    rcases hp : p.curve with i | i
    · rw [hp] at hcj hbj
      simp only [turnIndex_add_intCast]
      omega
    · rw [hp] at hcj hbj
      simp only [hm (by rw [hp]; rfl), Int.cast_zero, add_zero, zero_mul]
      omega

omit hs hKO in
/-- Windows with one piece belong to one run. -/
theorem Run.eq_of_pieceAt {p q : F.Run s} {l l' : ℤ} (hr : InRange N p.curve l)
    (hr' : InRange N q.curve l') (hl : p.first L ≤ l ∧ l < p.last L)
    (hl' : q.first L ≤ l' ∧ l' < q.last L)
    (he : K.pieceAt N p.curve l = K.pieceAt N q.curve l') : p = q := by
  obtain ⟨he, hw⟩ := Prod.mk.inj ((K.pieceEquiv N).injective he)
  have hM : (0 : ℤ) < (N : ℤ) + 1 := by omega
  have hmod : l % ((N : ℤ) + 1) = l' % ((N : ℤ) + 1) := by
    have h := congrArg (fun x : Fin (N + 1) => ((x : ℕ) : ℤ)) hw
    simpa [wrap, Int.emod_nonneg _ hM.ne'] using h
  obtain ⟨m, hm⟩ := (Int.modEq_iff_dvd.1 hmod : ((N : ℤ) + 1) ∣ l' - l)
  refine Run.eq_of_mem_window hlong hfin (l := l) (m := m) he (fun hR => ?_) hl
    (by rw [show l + m * (N + 1) = l' by linarith]; exact hl')
  obtain ⟨_, _⟩ := hr hR
  obtain ⟨_, _⟩ := hr' (he ▸ hR)
  rw [Int.emod_eq_of_lt (by omega) (by omega), Int.emod_eq_of_lt (by omega) (by omega)] at hmod
  subst hmod
  rw [sub_self] at hm
  exact (mul_eq_zero.1 hm.symm).resolve_left hM.ne'

/-- The chart of the lines along the runs reads the layout. -/
theorem exists_isRead_polygonChart :
    ∃ strand, L.IsRead (polygonChart L hfin) strand := by
  classical
  have hex : ∀ k, ∃ (p : F.Run s) (l : ℤ), p.first L ≤ l ∧ l < p.last L ∧
      K.pieceAt N p.curve l = k := fun k => by
    obtain ⟨e, j, rfl⟩ := K.exists_segment_eq N k
    obtain ⟨p, l, h₁, h₂, -, h₃⟩ := exists_window hfin (L := L) e j
    exact ⟨p, l, h₁, h₂, h₃⟩
  choose run num hfirst hlast hpiece using hex
  refine ⟨fun k => runEquiv hfin (run k), ?_⟩
  have data : ∀ (p : F.Run s) (l : ℤ), p.first L ≤ l → l < p.last L →
      InRange N p.curve l ∧ Icc (l : ℝ) (l + 1 : ℤ) ⊆ Icc (p.first L : ℝ) (p.last L) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, p.line L (l + t) = L.point (K.pieceAt N p.curve l) t) ∧
      L.segmentEnd (K.pieceAt N p.curve l) = p.strandEnd ∧
      ∀ b, L.pos ((K.shape N).node (K.pieceAt N p.curve l) b) 1 ∈
        Icc (p.lineLo L) (p.lineHi L) := fun p l h₁ h₂ => by
    obtain ⟨hr, hstep⟩ := Run.grid_step hs hKO p (hlong p) h₁ h₂
    have hsub : Icc (l : ℝ) (l + 1 : ℤ) ⊆ Icc (p.first L : ℝ) (p.last L) :=
      Icc_subset_Icc (Int.cast_le.2 h₁) (Int.cast_le.2 (by omega))
    have hline : ∀ t ∈ Icc (0 : ℝ) 1,
        p.line L (l + t) = L.point (K.pieceAt N p.curve l) t := fun t ht => by
      rw [Run.line, polyLine_intCast_add _ _ ht]
      have h0 := grid_pieceAt L hr false
      have h1 := grid_pieceAt L hr true
      simp only [Bool.false_eq_true, if_false, if_true, add_zero] at h0 h1
      rw [h0, h1]
      simp only [Layout.point, Layout.dir]
      module
    refine ⟨hr, hsub, hline, ?_, fun b => ?_⟩
    · refine Prod.ext ?_ ?_
      · simp [Layout.segmentEnd, Strands.shape, segment, pieceAt, Run.strandEnd]
      · have hd : L.dir (K.pieceAt N p.curve l) 1 =
            (K.grid N L p.curve (l + 1)).1 1 - (K.grid N L p.curve l).1 1 := by
          rw [dir_pieceAt L hr, PiLp.sub_apply]
        change decide (0 < L.dir (K.pieceAt N p.curve l) 1) = p.strandEnd.2
        cases hup : p.strandEnd.2 <;> simp only [hup, cond_false, cond_true] at hstep
        · exact decide_eq_false (by linarith)
        · exact decide_eq_true (by linarith)
    · have ht : (if b then (1 : ℝ) else 0) ∈ Icc (0 : ℝ) 1 := by cases b <;> simp
      have h := (height_image (Int.cast_lt.2 (p.first_lt_last hlong hfin (L := L)))
        (p.continuousOn_line hlong hfin) (p.injOn_line hlong hfin hs hKO)).le
        ⟨(l : ℝ) + if b then 1 else 0, hsub ⟨by linarith [ht.1], by
          push_cast; linarith [ht.2]⟩, rfl⟩
      simp only [hline _ ht] at h
      cases b <;> simpa [Run.lineLo, Run.lineHi] using h
  refine ⟨fun k => ?_, fun k => ?_, fun k h hk => ?_, fun k => ?_, fun i h hh => ?_⟩
  all_goals simp only [polygonChart, runChart, Chart.moved, Equiv.symm_apply_apply] at *
  · conv_rhs => rw [Layout.lowNode, ← hpiece k]
    exact ((data _ _ (hfirst k) (hlast k)).2.2.2.2 _).1
  · conv_lhs => rw [Layout.highNode, ← hpiece k]
    exact ((data _ _ (hfirst k) (hlast k)).2.2.2.2 _).2
  · obtain ⟨-, hsub, hline, -, -⟩ := data _ _ (hfirst k) (hlast k)
    have ht := L.paramAt_mem hk
    have e := hline _ ht
    rw [hpiece k] at e
    have hx : ((num k : ℝ) + L.paramAt k h) ∈
        Icc ((run k).first L : ℝ) ((run k).last L) :=
      hsub ⟨by linarith [ht.1], by push_cast; linarith [ht.2]⟩
    have e' := heightGraph_height ((run k).injOn_line hlong hfin hs hKO) hx
    rw [e, L.point_paramAt_one hk.2] at e'
    exact e'.symm
  · conv_rhs => rw [← hpiece k]
    exact (data _ _ (hfirst k) (hlast k)).2.2.2.1.symm
  · set p := (runEquiv hfin).symm i with hp
    obtain ⟨x, hx, hxh, -⟩ := exists_heightGraph_eq
      (Int.cast_lt.2 (p.first_lt_last hlong hfin (L := L))) (p.continuousOn_line hlong hfin)
      (p.injOn_line hlong hfin hs hKO) (Ioo_subset_Icc_self hh)
    obtain ⟨l, h₁, h₂, hxl⟩ : ∃ l : ℤ, p.first L ≤ l ∧ l < p.last L ∧
        x - l ∈ Icc (0 : ℝ) 1 := by
      rcases hx.2.eq_or_lt with rfl | hlt
      · exact ⟨p.last L - 1, by have := p.first_lt_last hlong hfin (L := L); omega, by omega,
          by simp⟩
      · exact ⟨⌊x⌋, Int.le_floor.2 hx.1, Int.floor_lt.2 hlt,
          ⟨by linarith [Int.floor_le x], by linarith [Int.lt_floor_add_one x]⟩⟩
    obtain ⟨hr, -, hline, -, -⟩ := data p l h₁ h₂
    refine ⟨K.pieceAt N p.curve l, ?_, ?_⟩
    · have e := congrArg (fun z : Point => z 1) (hline _ hxl)
      simp only [add_sub_cancel, hxh] at e
      have hd := hs (K.pieceAt N p.curve l)
      refine ⟨?_, hd⟩
      have e' := L.dir_apply_one (K.pieceAt N p.curve l)
      simp only [Layout.point, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at e
      rw [e, show L.pos ((K.shape N).node (K.pieceAt N p.curve l) true) 1 =
        L.pos ((K.shape N).node (K.pieceAt N p.curve l) false) 1 +
          L.dir (K.pieceAt N p.curve l) 1 by linarith]
      nlinarith [mul_nonneg hxl.1 (sub_nonneg.2 hxl.2), sq_nonneg (L.dir (K.pieceAt N p.curve l) 1),
        mul_nonneg (mul_nonneg hxl.1 (sub_nonneg.2 hxl.2))
          (sq_nonneg (L.dir (K.pieceAt N p.curve l) 1))]
    · apply (runEquiv hfin).symm.injective
      rw [Equiv.symm_apply_apply, ← hp]
      exact Run.eq_of_pieceAt hlong hfin (data _ _ (hfirst _) (hlast _)).1 hr
        ⟨hfirst _, hlast _⟩ ⟨h₁, h₂⟩ (hpiece _)

end Strands.Family

end Canon.Skein.RibbonLevel

end
