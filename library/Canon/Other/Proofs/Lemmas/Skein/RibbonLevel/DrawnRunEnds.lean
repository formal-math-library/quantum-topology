import Canon.Other.Proofs.Lemmas.Skein.RibbonLevel.DrawnPolygon
import Canon.Other.Proofs.Lemmas.Skein.RibbonLevel.DrawnSlabLayer
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# The two ends of a run

Where two runs end at one point, one of them leaves it to the left and the other to the right of a
line through it, or they run on in one curve. A layout that orders its nodes by a linear
coordinate as the curves do has, near such an end, its line on the same side.

## Main definitions

* `Canon.Skein.RibbonLevel.Strands.Family.Run.turnParam`: the parameter at an end of a run.
* `Canon.Skein.RibbonLevel.Strands.Family.Run.Descends`: a linear coordinate falls off from an
  end into the run.

## Main statements

* `Canon.Skein.RibbonLevel.Strands.Family.Run.Descends.line_lt`
* `Canon.Skein.RibbonLevel.Strands.Family.IsRibbon.exists_shear`
-/

noncomputable section

open Set Filter Topology

namespace Canon.Skein.RibbonLevel.Strands.Family

universe u v

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
  {K : Strands κ Coupon} {F : K.Family} {s : ℝ} {N : ℕ}

/-- The coordinate `x - r y`, constant along lines of slope `r`. -/
def shear (r : ℝ) : Point →L[ℝ] ℝ :=
  EuclideanSpace.proj (0 : Fin 3) - r • EuclideanSpace.proj (1 : Fin 3)

theorem shear_apply (r : ℝ) (z : Point) : shear r z = z 0 - r * z 1 := by simp [shear]

namespace Run

variable (p : F.Run s)

/-- The parameter at an end of a run, the higher one for `true`. -/
def turnParam (top : Bool) : ℝ := bif p.strandEnd.2 == top then p.stop else p.start

/-- The velocity at an end of a run, pointing into the run. -/
def away (top : Bool) : Point :=
  (bif p.strandEnd.2 == top then -1 else 1 : ℝ) • F.velocity p.curve s (p.turnParam top)

/-- Near an end of a run a coordinate is strictly monotone along the curve, falling off from the
end into the run. -/
def Descends (top : Bool) (φ : Point →L[ℝ] ℝ) (δ : ℝ) : Prop :=
  bif p.strandEnd.2 == top then
    StrictMonoOn (fun u => φ (p.path u))
      ({u | p.curve.isRight → u ∈ Icc (0 : ℝ) 1} ∩ Metric.closedBall (p.turnParam top) δ)
    else StrictAntiOn (fun u => φ (p.path u))
      ({u | p.curve.isRight → u ∈ Icc (0 : ℝ) 1} ∩ Metric.closedBall (p.turnParam top) δ)

/-- The parameter at an end is a cut of the run. -/
theorem isCut_turnParam (top : Bool) :
    F.IsCut s p.curve (p.turnParam top) ∧ p.turnParam top ∈ Icc p.start p.stop := by
  cases hb : p.strandEnd.2 == top <;> simp only [turnParam, hb, cond_false, cond_true]
  exacts [⟨p.isCut_start, left_mem_Icc.2 p.start_lt_stop.le⟩,
    ⟨p.isCut_stop, right_mem_Icc.2 p.start_lt_stop.le⟩]

/-- The extreme heights are those at the ends. -/
theorem lo_hi_eq : p.lo = p.path (p.turnParam false) 1 ∧ p.hi = p.path (p.turnParam true) 1 := by
  rcases height_monotone_cases p.start_lt_stop p.continuousOn_path p.injOn_path with
    ⟨-, h⟩ | ⟨-, h⟩
  · simp [lo, hi, turnParam, strandEnd, h, h.le]
  · simp [lo, hi, turnParam, strandEnd, h.not_gt, h.le]

/-- The place at an extreme height is the point at the end. -/
theorem place_lo_hi :
    p.place p.lo = p.path (p.turnParam false) ∧ p.place p.hi = p.path (p.turnParam true) :=
  ⟨by rw [p.lo_hi_eq.1, (p.place_path (p.isCut_turnParam false).2).2],
    by rw [p.lo_hi_eq.2, (p.place_path (p.isCut_turnParam true).2).2]⟩

/-- Into the run the height does not go beyond that at the end. -/
theorem away_one (top : Bool) : bif top then p.away top 1 ≤ 0 else 0 ≤ p.away top 1 := by
  have hI := (p.isCut_turnParam top).2
  have hd : HasDerivWithinAt (fun w => p.path w 1) (F.velocity p.curve s (p.turnParam top) 1)
      (Icc p.start p.stop) (p.turnParam top) := by
    refine (EuclideanSpace.proj (1 : Fin 3)).hasFDerivAt.comp_hasDerivWithinAt _
      (f := fun w => (F.curve p.curve s w).1) ?_
    rcases hc : p.curve with i | i
    · exact (F.differentiable_loop i s _).hasDerivAt.hasDerivWithinAt
    · have hsub : Icc p.start p.stop ⊆ Icc (0 : ℝ) 1 := p.subset_domain (by rw [hc]; rfl)
      exact (F.hasDerivWithinAt_curve (.inr i) s (hsub hI)).mono hsub
  have e := hd.derivWithin (uniqueDiffOn_Icc p.start_lt_stop _ hI)
  rcases height_monotone_cases p.start_lt_stop p.continuousOn_path p.injOn_path with
    ⟨hm, h⟩ | ⟨hm, h⟩
  · have : 0 ≤ F.velocity p.curve s (p.turnParam top) 1 := e ▸ hm.monotoneOn.derivWithin_nonneg
    cases top <;> simpa [away, strandEnd, h] using this
  · have : F.velocity p.curve s (p.turnParam top) 1 ≤ 0 := e ▸ hm.antitoneOn.derivWithin_nonpos
    cases top <;> simpa [away, strandEnd, h.not_gt] using this

/-- Where a coordinate falls off into the run to first order it does so near the end. -/
theorem eventually_descends {top : Bool} {φ : Point →L[ℝ] ℝ} (h : φ (p.away top) < 0) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), p.Descends top φ δ := by
  set t := p.turnParam top
  set D : Set ℝ := {u | p.curve.isRight → u ∈ Icc (0 : ℝ) 1}
  have htD : t ∈ D := fun he => (p.isCut_turnParam top).1.mem_Icc he
  have hcv : ContinuousOn (fun u => φ (F.velocity p.curve s u)) D := by
    refine φ.continuous.comp_continuousOn ?_
    rcases hc : p.curve with i | i
    · exact ((F.continuous_deriv_loop i).comp
        (continuous_const.prodMk continuous_id)).continuousOn
    · exact (F.continuousOn_velocity (.inr i)).comp
        (continuous_const.prodMk continuous_id).continuousOn
        fun u hu => ⟨trivial, hu (by rw [hc]; rfl)⟩
  have hd : ∀ u ∈ interior D,
      HasDerivAt (fun w => φ (p.path w)) (φ (F.velocity p.curve s u)) u := fun u hu => by
    refine φ.hasFDerivAt.comp_hasDerivAt u (f := fun w => (F.curve p.curve s w).1) ?_
    rcases hc : p.curve with i | i
    · exact (F.differentiable_loop i s u).hasDerivAt
    · have hw : D = K.window (.inr i) := Set.ext fun w => by
        simp [D, hc, window]
      rw [hw] at hu
      exact (F.hasDerivWithinAt_curve (.inr i) s (interior_subset hu)).hasDerivAt
        (mem_interior_iff_mem_nhds.1 hu)
  have hcp : ContinuousOn (fun u => φ (p.path u)) D :=
    φ.continuous.comp_continuousOn (F.continuousOn_curve_time p.curve)
  have hconv : Convex ℝ D := by
    rcases hc : p.curve with i | i
    · rw [show D = univ from Set.ext fun w => by simp [D, hc]]
      exact convex_univ
    · rw [show D = Icc 0 1 from Set.ext fun w => by simp [D, hc]]
      exact convex_Icc _ _
  obtain ⟨ε, hε, hsign⟩ : ∃ ε > 0, ∀ u ∈ D, dist u t < ε →
      bif p.strandEnd.2 == top then 0 < φ (F.velocity p.curve s u)
        else φ (F.velocity p.curve s u) < 0 := by
    cases hb : p.strandEnd.2 == top <;>
      simp only [away, hb, cond_false, cond_true, one_smul, neg_smul, map_neg, neg_lt_zero] at h ⊢
    · obtain ⟨ε, hε, hs⟩ := Metric.mem_nhdsWithin_iff.1 ((hcv t htD).eventually_lt_const h)
      exact ⟨ε, hε, fun u hu hd => hs ⟨hd, hu⟩⟩
    · obtain ⟨ε, hε, hs⟩ := Metric.mem_nhdsWithin_iff.1 ((hcv t htD).eventually_const_lt h)
      exact ⟨ε, hε, fun u hu hd => hs ⟨hd, hu⟩⟩
  filter_upwards [Ioo_mem_nhdsGT hε] with δ hδ
  have hv : ∀ u ∈ interior (D ∩ Metric.closedBall t δ),
      deriv (fun w => φ (p.path w)) u = φ (F.velocity p.curve s u) ∧ u ∈ D ∧ dist u t < ε :=
    fun u hu => ⟨(hd u (interior_mono inter_subset_left hu)).deriv,
      (interior_subset hu).1, (Metric.mem_closedBall.1 (interior_subset hu).2).trans_lt hδ.2⟩
  have hc' := hcp.mono (inter_subset_left (t := Metric.closedBall t δ))
  unfold Descends
  cases hb : p.strandEnd.2 == top <;> simp only [hb, cond_false, cond_true] at hsign ⊢
  · exact strictAntiOn_of_deriv_neg (hconv.inter (convex_closedBall t δ)) hc'
      fun u hu => (hv u hu).1 ▸ hsign u (hv u hu).2.1 (hv u hu).2.2
  · exact strictMonoOn_of_deriv_pos (hconv.inter (convex_closedBall t δ)) hc'
      fun u hu => (hv u hu).1 ▸ hsign u (hv u hu).2.1 (hv u hu).2.2

variable {p}

/-- Where a coordinate falls off, it is less inside the run than at the end. -/
theorem Descends.path_lt {top : Bool} {φ : Point →L[ℝ] ℝ} {δ : ℝ} (h : p.Descends top φ δ)
    {u : ℝ} (hu : u ∈ Icc p.start p.stop) (hd : |u - p.turnParam top| ≤ δ)
    (hne : u ≠ p.turnParam top) : φ (p.path u) < φ (p.path (p.turnParam top)) := by
  have hm : ∀ w ∈ Icc p.start p.stop, |w - p.turnParam top| ≤ δ →
      w ∈ {w | p.curve.isRight → w ∈ Icc (0 : ℝ) 1} ∩ Metric.closedBall (p.turnParam top) δ :=
    fun w hw h' => ⟨fun he => p.subset_domain he hw, by rwa [Metric.mem_closedBall, Real.dist_eq]⟩
  have ht := hm _ (p.isCut_turnParam top).2 (by simpa using (abs_nonneg _).trans hd)
  have hu' := hm u hu hd
  unfold Descends at h
  cases hb : p.strandEnd.2 == top <;>
    simp only [hb, turnParam, cond_false, cond_true] at h hne ht hu' ⊢
  · exact h ht hu' (hu.1.lt_of_ne hne.symm)
  · exact h hu' ht (hu.2.lt_of_ne hne)

variable (L : Layout (K.shape N)) (p)

/-- The node of a layout at an end of a run. -/
def node (top : Bool) : ℤ := F.turnIndex s L p.curve (p.turnParam top)

variable {p} {L}

/-- Near the end the line of a layout that orders its nodes as the curves do is on the same
side. -/
theorem Descends.line_lt {top : Bool} {φ : Point →L[ℝ] ℝ} {δ : ℝ} (h : p.Descends top φ δ)
    (hKO : F.KeepsOrder s L φ) {x : ℝ} (hx : x ∈ Icc (p.first L : ℝ) (p.last L))
    (hne : x ≠ p.node L top) (hfar : |x - p.turnParam top * (N + 1)| + 2 ≤ δ * (N + 1)) :
    φ (p.line L x) < φ (p.line L (p.node L top)) := by
  have hM : (0 : ℝ) < N + 1 := by positivity
  set t := p.turnParam top
  have hτ := abs_le.1 (F.abs_turnIndex_sub_le (s := s) L p.curve t)
  have hx' := abs_le.1 (show |x - t * (N + 1)| ≤ δ * (N + 1) - 2 by linarith)
  have hr : ∀ l, p.first L ≤ l → l ≤ p.last L → p.curve.isRight → l ∈ Icc 0 ((N : ℤ) + 1) :=
    fun l h₁ h₂ he => by
      obtain ⟨a, -⟩ := F.turnIndex_mem_range (s := s) L p.isCut_start he
      obtain ⟨-, b⟩ := F.turnIndex_mem_range (s := s) L p.isCut_stop he
      exact ⟨a.trans h₁, h₂.trans b⟩
  have hmem : ∀ l, p.first L ≤ l → l ≤ p.last L → |(l : ℝ) - t * (N + 1)| ≤ δ * (N + 1) →
      (l : ℝ) / (N + 1 : ℝ) ∈
        {w | p.curve.isRight → w ∈ Icc (0 : ℝ) 1} ∩ Metric.closedBall t δ := fun l h₁ h₂ hd => by
    refine ⟨fun he => ?_, ?_⟩
    · obtain ⟨a, b⟩ := hr l h₁ h₂ he
      exact ⟨div_nonneg (Int.cast_nonneg a) hM.le,
        (div_le_one hM).2 (by exact_mod_cast b)⟩
    · rw [Metric.mem_closedBall, Real.dist_eq,
        show (l : ℝ) / (N + 1) - t = ((l : ℝ) - t * (N + 1)) / (N + 1) by field_simp, abs_div,
        abs_of_pos hM, div_le_iff₀ hM]
      exact hd
  have e : ∀ y, φ (p.line L y) = polyLine (fun l => φ (K.grid N L p.curve l).1) y := fun y => by
    simp [line, polyLine]
  rw [e, e]
  unfold Descends at h
  cases hb : p.strandEnd.2 == top
  · have hn : p.node L top = p.first L := by simp [node, first, turnParam, hb]
    simp only [node] at hn
    simp only [hb, cond_false] at h
    simp only [node, hn] at hne ⊢
    rw [hn] at hτ
    have hlt : (p.first L : ℝ) < x := hx.1.lt_of_ne hne.symm
    have hA : p.first L ≤ ⌈x⌉ := Int.cast_le.1 (hlt.le.trans (Int.le_ceil x))
    have hB : ⌈x⌉ ≤ p.last L := Int.ceil_le.2 hx.2
    have step : ∀ l, p.first L ≤ l → l < ⌈x⌉ →
        -φ (K.grid N L p.curve l).1 < -φ (K.grid N L p.curve (l + 1)).1 := fun l h₁ h₂ => by
      have h₁' : (p.first L : ℝ) ≤ l := Int.cast_le.2 h₁
      have h₂' : ((l + 1 : ℤ) : ℝ) ≤ ⌈x⌉ := Int.cast_le.2 h₂
      have hc := Int.ceil_lt_add_one x
      push_cast at h₂'
      refine neg_lt_neg (hKO p.curve (l + 1) l (fun he => ⟨hr _ (by omega) (by omega) he,
        hr _ h₁ (by omega) he⟩) ?_)
      refine h (hmem l h₁ (by omega) (abs_le.2 ⟨?_, ?_⟩))
        (hmem (l + 1) (by omega) (by omega) (abs_le.2 ⟨?_, ?_⟩))
        ((div_lt_div_iff_of_pos_right hM).2 (by push_cast; linarith))
      all_goals push_cast; linarith
    have := strictMonoOn_polyLine _ hA step ⟨le_rfl, Int.cast_le.2 hA⟩
      ⟨hlt.le, Int.le_ceil x⟩ hlt
    simp only [polyLine, smul_eq_mul] at this ⊢
    linarith
  · have hn : p.node L top = p.last L := by simp [node, last, turnParam, hb]
    simp only [node] at hn
    simp only [hb, cond_true] at h
    simp only [node, hn] at hne ⊢
    rw [hn] at hτ
    have hlt : x < (p.last L : ℝ) := hx.2.lt_of_ne hne
    have hA : ⌊x⌋ ≤ p.last L := Int.cast_le.1 ((Int.floor_le x).trans hlt.le)
    have hB : p.first L ≤ ⌊x⌋ := Int.le_floor.2 hx.1
    have step : ∀ l, ⌊x⌋ ≤ l → l < p.last L →
        φ (K.grid N L p.curve l).1 < φ (K.grid N L p.curve (l + 1)).1 := fun l h₁ h₂ => by
      have h₁' : (⌊x⌋ : ℝ) ≤ l := Int.cast_le.2 h₁
      have h₂' : ((l + 1 : ℤ) : ℝ) ≤ p.last L := Int.cast_le.2 h₂
      have hf := Int.lt_floor_add_one x
      push_cast at h₂'
      refine hKO p.curve l (l + 1) (fun he => ⟨hr _ (by omega) (by omega) he,
        hr _ (by omega) (by omega) he⟩) ?_
      refine h (hmem l (by omega) (by omega) (abs_le.2 ⟨?_, ?_⟩))
        (hmem (l + 1) (by omega) (by omega) (abs_le.2 ⟨?_, ?_⟩))
        ((div_lt_div_iff_of_pos_right hM).2 (by push_cast; linarith))
      all_goals push_cast; linarith
    exact strictMonoOn_polyLine _ hA step ⟨Int.floor_le x, hlt.le⟩
      ⟨Int.cast_le.2 hA, le_rfl⟩ hlt

variable (hR : F.IsRibbon s)
include hR

/-- An end of an arc at a coupon is at a place of it. -/
theorem exists_port {i : Fin K.numEdges} {b : Bool} {c : Fin K.numCoupons}
    (h : (F.curve (.inr i) s (endParam b)).1 = F.coupon c s) :
    ∃ x, K.arcStop i b = .inl ⟨c, x⟩ := by
  have h' : (F.stopData s (K.arcStop i b)).1 = F.coupon c s := by
    cases b
    exacts [(congrArg Prod.fst (hR.edge_zero i)).symm.trans h,
      (congrArg Prod.fst (hR.edge_one i)).symm.trans h]
  have hm := hR.coupon_mem c
  rw [← h'] at hm
  rcases hstop : K.arcStop i b with ⟨c', x⟩ | j | j <;> rw [hstop] at h' hm
  · obtain rfl : c' = c := hR.coupon_injective h'
    exact ⟨x, rfl⟩
  · simp [stopData] at hm
  · simp [stopData] at hm

/-- Runs that end in one point go on in one curve or are arcs at one coupon. -/
theorem turnParam_cases {p q : F.Run s} {top : Bool}
    (he : p.path (p.turnParam top) = q.path (q.turnParam top)) :
    (p.curve = q.curve ∧ ∃ m : ℤ, (p.curve.isRight → m = 0) ∧
      q.turnParam top = p.turnParam top + m) ∨
    ∃ c i b i' b', p.curve = .inr i ∧ q.curve = .inr i' ∧ p.turnParam top = endParam b ∧
      q.turnParam top = endParam b' ∧ (i ≠ i' ∨ b ≠ b') ∧
      (∃ x, K.arcStop i b = .inl ⟨c, x⟩) ∧ ∃ y, K.arcStop i' b' = .inl ⟨c, y⟩ := by
  have hp := fun h => (p.isCut_turnParam top).1.mem_Icc h
  have hq := fun h => (q.isCut_turnParam top).1.mem_Icc h
  by_cases hin : p.curve.isRight → p.turnParam top ∈ Ioo (0 : ℝ) 1
  · exact .inl (hR.eq_of_curve_eq hin hq he)
  by_cases hin' : q.curve.isRight → q.turnParam top ∈ Ioo (0 : ℝ) 1
  · obtain ⟨h₁, m, hm, h₂⟩ := hR.eq_of_curve_eq hin' hp he.symm
    exact .inl ⟨h₁.symm, -m, fun h => by simp [hm (h₁ ▸ h)],
      by push_cast; linarith⟩
  rcases hpc : p.curve with i | i
  · simp [hpc] at hin
  rcases hqc : q.curve with i' | i'
  · simp [hqc] at hin'
  simp only [Run.path, hpc, hqc] at he
  rcases hR.embedded (.inr i) (.inr i') _ (hp (by rw [hpc]; rfl)) _ (hq (by rw [hqc]; rfl)) he
    with ⟨h₁, h₂⟩ | ⟨h₁, h₂, c, hc, -, -⟩
  · exact .inl ⟨h₁, 0, fun _ => rfl, by simpa using h₂.symm⟩
  obtain ⟨b, hb⟩ : ∃ b, p.turnParam top = endParam b := by
    rcases h₁ with h | h
    exacts [⟨false, h⟩, ⟨true, h⟩]
  obtain ⟨b', hb'⟩ : ∃ b, q.turnParam top = endParam b := by
    rcases h₂ with h | h
    exacts [⟨false, h⟩, ⟨true, h⟩]
  by_cases hs' : i = i' ∧ b = b'
  · obtain ⟨rfl, rfl⟩ := hs'
    exact .inl ⟨rfl, 0, fun _ => rfl, by rw [hb, hb']; simp⟩
  exact .inr ⟨c, i, b, i', b', rfl, rfl, hb, hb', not_and_or.1 hs', exists_port hR (hb ▸ hc),
    exists_port hR (hb' ▸ (he.symm.trans hc))⟩

omit hR in
/-- At an end of an arc the line is at the stop there. -/
theorem line_node_stop (p : F.Run s) {top : Bool} {i : Fin K.numEdges} {b : Bool}
    (hc : p.curve = .inr i) (ht : p.turnParam top = endParam b) :
    p.line L (p.node L top) = L.pos ((K.shape N).stopNode (K.arcStop i b)) := by
  rw [line_intCast, node, hc, ht]
  cases b
  · rw [endParam, cond_false, (F.turnIndex_end (s := s) L i).1]
    simp [grid, arcStop]
  · rw [endParam, cond_true, (F.turnIndex_end (s := s) L i).2]
    simp [grid, arcStop, show ¬((N : ℤ) + 1 ≤ 0) by omega]

/-- Lines whose runs end in one point have one node there. -/
theorem line_node_eq {p q : F.Run s} {top : Bool}
    (he : p.path (p.turnParam top) = q.path (q.turnParam top)) :
    p.line L (p.node L top) = q.line L (q.node L top) := by
  rcases turnParam_cases hR he with
    ⟨hc, m, hm, ht⟩ | ⟨c, i, b, i', b', h₁, h₂, h₃, h₄, -, ⟨x, hx⟩, y, hy⟩
  · simp only [line_intCast, node, ht, ← hc]
    rcases hp : p.curve with i | i
    · rw [turnIndex_add_intCast, grid_add_mul]
    · simp [hm (by rw [hp]; rfl)]
  · rw [line_node_stop p h₁ h₃, line_node_stop q h₂ h₄, hx, hy]
    rfl

/-- A run ends at a coupon or at the bottom or the top only at an end of an arc, and there the
line is exactly at them. -/
theorem line_node_eq_coupon {p : F.Run s} {top : Bool} :
    (∀ c, p.path (p.turnParam top) = F.coupon c s → p.line L (p.node L top) = L.coupon c) ∧
      ∀ y, (y = -1 ∨ y = 1) → p.path (p.turnParam top) 1 = y →
        p.line L (p.node L top) 1 = y := by
  have ends : (∃ i b, p.curve = .inr i ∧ p.turnParam top = endParam b) ∨
      (∀ c, p.path (p.turnParam top) ≠ F.coupon c s) ∧
        p.path (p.turnParam top) 1 ∈ Ioo (-1 : ℝ) 1 := by
    rcases hc : p.curve with i | i
    · simp only [Run.path, hc]
      exact .inr ⟨hR.loop_ne_coupon i _, hR.loop_mem i _⟩
    have hI := p.subset_domain (by rw [hc]; rfl) (p.isCut_turnParam top).2
    rcases hI.1.eq_or_lt with h0 | h0
    · exact .inl ⟨i, false, rfl, h0.symm⟩
    rcases hI.2.eq_or_lt with h1 | h1
    · exact .inl ⟨i, true, rfl, h1⟩
    simp only [Run.path, hc]
    exact .inr ⟨hR.edge_ne_coupon i _ ⟨h0, h1⟩, hR.edge_mem i _ ⟨h0, h1⟩⟩
  rcases ends with ⟨i, b, hc, ht⟩ | ⟨h₁, h₂⟩
  · rw [line_node_stop p hc ht]
    simp only [Run.path, hc, ht]
    refine ⟨fun c h => ?_, fun y hy h => ?_⟩
    · obtain ⟨x, hx⟩ := exists_port hR h
      rw [hx]
      rfl
    · have h' : (F.stopData s (K.arcStop i b)).1 1 = y := by
        cases b
        exacts [(congrArg (fun z => z.1 1) (hR.edge_zero i)).symm.trans h,
          (congrArg (fun z => z.1 1) (hR.edge_one i)).symm.trans h]
      rcases hstop : K.arcStop i b with ⟨c', x⟩ | j | j <;> rw [hstop] at h'
      · have := hR.coupon_mem c'
        rw [show F.coupon c' s 1 = y from h'] at this
        rcases hy with rfl | rfl <;> simp at this
      · exact (show (-1 : ℝ) = y by simpa [stopData] using h')
      · exact (show (1 : ℝ) = y by simpa [stopData] using h')
  · exact ⟨fun c h => absurd h (h₁ c),
      fun y hy h => by rw [h] at h₂; rcases hy with rfl | rfl <;> simp at h₂⟩

/-- Two runs that end in one point leave it on either side of a line. -/
theorem _root_.Canon.Skein.RibbonLevel.Strands.Family.IsRibbon.exists_shear
    (hleft : ∀ e, ∀ t ∈ Icc (0 : ℝ) 1,
      0 < F.velocity e s t 0 * (F.curve e s t).2 1 - F.velocity e s t 1 * (F.curve e s t).2 0)
    {p q : F.Run s} {top : Bool} (hne : p ≠ q)
    (he : p.path (p.turnParam top) = q.path (q.turnParam top)) :
    ∃ r, shear r (p.away top) * shear r (q.away top) < 0 := by
  rcases turnParam_cases hR he with
    ⟨hc, m, hm, ht⟩ | ⟨c, i, b, i', b', h₁, h₂, h₃, h₄, hd, ⟨x, hx⟩, y, hy⟩
  · have hside : (q.strandEnd.2 == top) = !(p.strandEnd.2 == top) := by
      by_contra hs'
      have hm' : p.curve.isRight → m = 0 := hm
      cases hbp : p.strandEnd.2 == top <;> cases hbq : q.strandEnd.2 == top <;>
        simp only [hbp, hbq, Bool.not_true, Bool.not_false, not_true_eq_false,
          turnParam, cond_false, cond_true] at hs' ht
      · obtain ⟨u, hu₁, hu₂⟩ := exists_between
          (lt_min p.start_lt_stop (show p.start < q.stop - m by linarith [q.start_lt_stop]))
        exact hne (Run.eq_of_mem hc hm' ⟨hu₁, hu₂.trans_le (min_le_left _ _)⟩
          ⟨by linarith, by linarith [min_le_right p.stop (q.stop - m)]⟩)
      · obtain ⟨u, hu₁, hu₂⟩ := exists_between
          (max_lt p.start_lt_stop (show q.start - m < p.stop by linarith [q.start_lt_stop]))
        exact hne (Run.eq_of_mem hc hm' ⟨(le_max_left _ _).trans_lt hu₁, hu₂⟩
          ⟨by linarith [le_max_right p.start (q.start - m)], by linarith⟩)
    set t := p.turnParam top with htdef
    have hI : ∀ h : p.curve.isRight, t ∈ Ioo (0 : ℝ) 1 := fun h => by
      have h0 := p.subset_domain h (p.isCut_turnParam top).2
      have hq' := fun w (hw : w ∈ Icc q.start q.stop) => q.subset_domain (hc ▸ h) hw
      have e₁ := (hq' q.start (left_mem_Icc.2 q.start_lt_stop.le)).1
      have e₂ := (hq' q.stop (right_mem_Icc.2 q.start_lt_stop.le)).2
      have e₃ := (p.subset_domain h (left_mem_Icc.2 p.start_lt_stop.le)).1
      have e₄ := (p.subset_domain h (right_mem_Icc.2 p.start_lt_stop.le)).2
      rw [hm h, Int.cast_zero, add_zero] at ht
      refine ⟨h0.1.lt_of_ne fun hz => ?_, h0.2.lt_of_ne fun hz => ?_⟩ <;>
        cases hbp : p.strandEnd.2 == top <;>
        simp only [htdef, turnParam, hbp, hside, Bool.not_true, Bool.not_false, cond_false,
          cond_true] at hz ht <;>
        linarith [p.start_lt_stop, q.start_lt_stop]
    have hv1 : F.velocity p.curve s t 1 = 0 :=
      (p.isCut_turnParam top).1.velocity_eq_zero fun h => ⟨(hI h).1.ne', (hI h).2.ne⟩
    have hv : F.velocity p.curve s t 0 ≠ 0 := fun h0 => by
      obtain ⟨k, hk, hk'⟩ : ∃ k : ℤ, (p.curve.isRight → k = 0) ∧ t + k ∈ Icc (0 : ℝ) 1 := by
        rcases hp : p.curve with j | j
        · exact ⟨-⌊t⌋, by simp, by simp [← sub_eq_add_neg, Int.self_sub_floor, Int.fract_nonneg,
            (Int.fract_lt_one t).le]⟩
        · exact ⟨0, fun _ => rfl, by simpa using Ioo_subset_Icc_self (hI (by rw [hp]; rfl))⟩
      have := hleft p.curve _ hk'
      rw [F.velocity_add_intCast hk, h0, hv1] at this
      simp at this
    refine ⟨0, ?_⟩
    have hvq : F.velocity q.curve s (q.turnParam top) = F.velocity p.curve s t := by
      rw [← hc, ht, F.velocity_add_intCast hm]
    have := mul_self_pos.2 hv
    cases hbp : p.strandEnd.2 == top <;>
      simp [shear_apply, away, hbp, hside, hvq] <;> linarith
  · have aw : ∀ (p : F.Run s) i b, p.curve = .inr i → p.turnParam top = endParam b →
        p.away top = F.outward s (K.arcStop i b) := fun p i b h h' => by
      rw [outward_arcStop, away, h, h']
      congr 2
      have h0 := p.subset_domain (by rw [h]; rfl) (left_mem_Icc.2 p.start_lt_stop.le)
      have h1 := p.subset_domain (by rw [h]; rfl) (right_mem_Icc.2 p.start_lt_stop.le)
      cases hbp : p.strandEnd.2 == top <;> cases b <;>
        simp only [turnParam, hbp, endParam, cond_false, cond_true] at h' ⊢ <;>
        linarith [p.start_lt_stop, h0.1, h1.2]
    have sa := p.away_one top
    have sb := q.away_one top
    rw [aw p i b h₁ h₃, hx] at sa ⊢
    rw [aw q i' b' h₂ h₄, hy] at sb ⊢
    have hxy : x ≠ y := by
      rintro rfl
      obtain ⟨rfl, rfl⟩ := arcStop_inj (hx.trans hy.symm)
      simp at hd
    have key : ∀ v w : Point, 0 < v 1 * w 1 → v 0 / v 1 ≠ w 0 / w 1 →
        ∃ r, shear r v * shear r w < 0 := fun v w h hvw => by
      have hv : v 1 ≠ 0 := left_ne_zero_of_mul h.ne'
      have hw : w 1 ≠ 0 := right_ne_zero_of_mul h.ne'
      refine ⟨(v 0 / v 1 + w 0 / w 1) / 2, ?_⟩
      rw [shear_apply, shear_apply]
      have e : (v 0 - (v 0 / v 1 + w 0 / w 1) / 2 * v 1) *
          (w 0 - (v 0 / v 1 + w 0 / w 1) / 2 * w 1) =
          -(v 1 * w 1 * ((v 0 / v 1 - w 0 / w 1) / 2) ^ 2) := by
        field_simp
        ring
      rw [e]
      nlinarith [mul_pos h (pow_pos (abs_pos.2 (div_ne_zero (sub_ne_zero.2 hvw) two_ne_zero)) 2),
        sq_abs ((v 0 / v 1 - w 0 / w 1) / 2)]
    rcases x with x | x <;> rcases y with y | y
    · have hxl := hR.outward_bottom c x
      have hyl := hR.outward_bottom c y
      refine key _ _ (mul_pos_of_neg_of_neg hxl hyl) fun h => hxy ?_
      exact congrArg _ ((hR.order_bottom c).injective (by simp only [div_neg, h]))
    · have hxl := hR.outward_bottom c x
      have hyl := hR.outward_top c y
      cases top <;> simp only [cond_false, cond_true] at sa sb <;> linarith
    · have hxl := hR.outward_top c x
      have hyl := hR.outward_bottom c y
      cases top <;> simp only [cond_false, cond_true] at sa sb <;> linarith
    · refine key _ _ (mul_pos (hR.outward_top c x) (hR.outward_top c y)) fun h => hxy ?_
      exact congrArg _ ((hR.order_top c).injective h)

end Run

end Canon.Skein.RibbonLevel.Strands.Family

end
