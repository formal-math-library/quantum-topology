/-
The profile by which the open ball is spread over the levels of a trace.
-/
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.DehnFilling
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# The profile of the ball in a trace

A point `r • y` of the open ball is put at the time `exitTime r (k y)` over `y`, where `k` is the
weight of the tubes: `2 / (1 + ‖z‖ ^ 2)` at the point with coordinate `z` of a tube, zero off the
tubes.  So the ball fills the levels below the time `-log k`, all times where `k` is zero, and it
is the linear ball near the origin.

## Main definitions

* `ConjectureProofs.FramingDefect.coreWeight`, `tubeWeight T`
* `ConjectureProofs.FramingDefect.exitGap`, `exitTime`
-/

noncomputable section

open scoped Topology
open Set Filter Function Metric
open Canon Canon.Link Canon.Link.IsOpenTubeFamily

namespace ConjectureProofs.FramingDefect

/-- The weight at a distance from the core of a tube. -/
def coreWeight (t : ℝ) : ℝ := 2 / (1 + t ^ 2)

theorem coreWeight_pos (t : ℝ) : 0 < coreWeight t := by
  unfold coreWeight
  positivity

theorem coreWeight_le_two (t : ℝ) : coreWeight t ≤ 2 := by
  unfold coreWeight
  rw [div_le_iff₀ (by positivity)]
  nlinarith

theorem continuous_coreWeight : Continuous coreWeight := by
  unfold coreWeight
  exact continuous_const.div (by fun_prop) fun t => by positivity

theorem coreWeight_anti {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) : coreWeight t ≤ coreWeight s := by
  unfold coreWeight
  gcongr

/-- The gap of a point at a radius in the ball with a weight. -/
def exitGap (r k : ℝ) : ℝ := max ((1 - r) / r) (k + (1 - r))

/-- The time of a point at a radius in the ball with a weight. -/
def exitTime (r k : ℝ) : ℝ := -Real.log (exitGap r k)

theorem exitGap_pos {r k : ℝ} (hr : r ≤ 1) (hk : 0 ≤ k) (h : r < 1 ∨ 0 < k) :
    0 < exitGap r k := by
  refine lt_max_of_lt_right ?_
  rcases h with h | h <;> linarith

theorem exitTime_one {k : ℝ} (hk : 0 ≤ k) : exitTime 1 k = -Real.log k := by
  rw [exitTime, exitGap]
  norm_num [max_eq_right hk]

theorem exitTime_le {r k : ℝ} (hr : r ≤ 1) (hk : 0 < k) : exitTime r k ≤ -Real.log k :=
  neg_le_neg (Real.log_le_log hk (le_max_of_le_right (by linarith)))

theorem exitTime_neg {r k : ℝ} (hr : r ≤ 1) (hk : 1 < k) : exitTime r k < 0 :=
  (exitTime_le hr (zero_lt_one.trans hk)).trans_lt (neg_lt_zero.2 (Real.log_pos hk))

/-- Near the origin the ball is linear. -/
theorem exitGap_of_le {r k : ℝ} (hr : 0 < r) (hr' : r ≤ 1 / 4) (hk : k ≤ 2) :
    exitGap r k = (1 - r) / r := by
  refine max_eq_left ?_
  rw [le_div_iff₀ hr]
  nlinarith

theorem exitTime_le_neg_one {r k : ℝ} (hr : 0 < r) (hr' : r ≤ 1 / 4) (hk : k ≤ 2) :
    exitTime r k ≤ -1 := by
  rw [exitTime, exitGap_of_le hr hr' hk, neg_le_neg_iff]
  refine ((Real.le_log_iff_exp_le (div_pos (by linarith) hr)).2 ?_)
  rw [le_div_iff₀ hr]
  nlinarith [Real.exp_one_lt_d9, Real.exp_pos 1]

theorem exp_exitTime_of_le {r k : ℝ} (hr : 0 < r) (hr' : r ≤ 1 / 4) (hk : k ≤ 2) :
    Real.exp (exitTime r k) = r / (1 - r) := by
  rw [exitTime, exitGap_of_le hr hr' hk, Real.exp_neg,
    Real.exp_log (div_pos (by linarith) hr), inv_div]

/-- The gap strictly decreases with the radius. -/
theorem exitTime_injOn {k : ℝ} (hk : 0 ≤ k) {r r' : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1)
    (hr' : r' ∈ Ioo (0 : ℝ) 1) (h : exitTime r k = exitTime r' k) : r = r' := by
  have hp := fun {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) => exitGap_pos hs.2.le hk (.inl hs.2)
  have key : ∀ {s s' : ℝ}, 0 < s → s' < 1 → s < s' → exitGap s' k < exitGap s k :=
    fun {s s'} hs hs' hss => max_lt
      (lt_max_of_lt_left (by
        rw [div_lt_div_iff₀ (hs.trans hss) hs]
        nlinarith))
      (lt_max_of_lt_right (by linarith))
  have he : exitGap r k = exitGap r' k := Real.log_injOn_pos (hp hr) (hp hr') (neg_inj.1 h)
  rcases lt_trichotomy r r' with hl | hl | hl
  · exact absurd he.symm (key hr.1 hr'.2 hl).ne
  · exact hl
  · exact absurd he (key hr'.1 hr.2 hl).ne

/-- Every time below the bound is taken. -/
theorem exists_exitTime_eq {u k : ℝ} (hk : 0 ≤ k) (hu : k < Real.exp (-u)) :
    ∃ r ∈ Ioo (0 : ℝ) 1, exitTime r k = u := by
  set v := Real.exp (-u)
  set r₀ := min (1 / 4 : ℝ) (1 / (v + 2))
  have hv : 0 < v := Real.exp_pos _
  have hr₀ : 0 < r₀ := lt_min (by norm_num) (by positivity)
  have hr₁ : r₀ ≤ 1 := (min_le_left _ _).trans (by norm_num)
  have hcont : ContinuousOn (fun r => exitGap r k) (Icc r₀ 1) :=
    ((continuousOn_const.sub continuousOn_id).div continuousOn_id fun r hr =>
      (hr₀.trans_le hr.1).ne').sup (by fun_prop)
  have hlo : v ≤ exitGap r₀ k := le_max_of_le_left (by
    have h2 := min_le_right (1 / 4 : ℝ) (1 / (v + 2))
    rw [le_div_iff₀ (by positivity)] at h2
    rw [le_div_iff₀ hr₀]
    nlinarith)
  have hhi : exitGap 1 k ≤ v := by
    rw [exitGap]
    norm_num [max_eq_right hk]
    exact hu.le
  obtain ⟨r, hr, he⟩ := intermediate_value_Icc' hr₁ hcont ⟨hhi, hlo⟩
  have hr1 : r ≠ 1 := fun h => by
    subst h
    norm_num [exitGap, max_eq_right hk] at he
    linarith
  refine ⟨r, ⟨hr₀.trans_le hr.1, lt_of_le_of_ne hr.2 hr1⟩, ?_⟩
  rw [exitTime, show exitGap r k = v from he, Real.log_exp, neg_neg]

/-- The time is continuous in the radius and the weight. -/
theorem continuousAt_exitTime {r k : ℝ} (hr : 0 < r) (hr' : r ≤ 1) (hk : 0 ≤ k)
    (h : r < 1 ∨ 0 < k) : ContinuousAt (fun p : ℝ × ℝ => exitTime p.1 p.2) (r, k) := by
  have hg : ContinuousAt (fun p : ℝ × ℝ => exitGap p.1 p.2) (r, k) :=
    ((continuousAt_const.sub continuousAt_fst).div continuousAt_fst hr.ne').max
      (continuousAt_snd.add (continuousAt_const.sub continuousAt_fst))
  exact (hg.log (exitGap_pos hr' hk h).ne').neg

/-- A function with compact level sets, extended by zero along an open embedding. -/
theorem continuous_extend_zero {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y]
    {f : X → Y} (hf : Topology.IsOpenEmbedding f) {w : X → ℝ} (hw : Continuous w)
    (hc : ∀ ε > 0, IsCompact {x | ε ≤ |w x|}) : Continuous (Function.extend f w 0) := by
  refine continuous_iff_continuousAt.2 fun y => ?_
  by_cases hy : y ∈ range f
  · obtain ⟨x, rfl⟩ := hy
    refine hf.continuousAt_iff.1 ?_
    rw [show Function.extend f w 0 ∘ f = w from funext fun x => hf.injective.extend_apply w 0 x]
    exact hw.continuousAt
  · rw [ContinuousAt, Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [((hc ε hε).image hf.continuous).isClosed.isOpen_compl.mem_nhds
      fun ⟨x, _, hx⟩ => hy ⟨x, hx⟩] with z hz
    rw [Function.extend_apply' (f := f) w 0 y (fun ⟨x, hx⟩ => hy ⟨x, hx⟩), Pi.zero_apply,
      dist_zero_right, Real.norm_eq_abs]
    by_cases hzf : z ∈ range f
    · obtain ⟨x, rfl⟩ := hzf
      rw [hf.injective.extend_apply]
      exact not_le.1 fun h => hz ⟨x, h, rfl⟩
    · rw [Function.extend_apply' (f := f) w 0 z (fun ⟨x, hx⟩ => hzf ⟨x, hx⟩)]
      simpa using hε

variable {L : Canon.Link} (T : Fin L.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3))

/-- The weight of the tubes on the sphere. -/
def tubeWeight (y : SphereThree) : ℝ :=
  ∑ i, Function.extend (sphereTube T i) (fun p => coreWeight ‖p.2‖) 0 y

variable {T}

/-- The weight at a point of a tube. -/
theorem tubeWeight_sphereTube (h : L.IsOpenTubeFamily T) (i : Fin L.numComponents)
    (p : Circle × ℂ) : tubeWeight T (sphereTube T i p) = coreWeight ‖p.2‖ := by
  rw [tubeWeight, Finset.sum_eq_single i]
  · exact (isOpenEmbedding_sphereTube h i).injective.extend_apply _ _ _
  · intro j _ hj
    exact Function.extend_apply' _ _ _ fun ⟨q, hq⟩ => hj (sphereTube_eq h hq).1
  · simp

/-- Off the tubes the weight is zero. -/
theorem tubeWeight_eq_zero {y : SphereThree} (hy : ∀ i p, sphereTube T i p ≠ y) :
    tubeWeight T y = 0 :=
  Finset.sum_eq_zero fun i _ => Function.extend_apply' _ _ _ fun ⟨p, hp⟩ => hy i p hp

theorem tubeWeight_cases (h : L.IsOpenTubeFamily T) (y : SphereThree) :
    tubeWeight T y = 0 ∨ ∃ i p, sphereTube T i p = y ∧ tubeWeight T y = coreWeight ‖p.2‖ := by
  by_cases hy : ∃ i p, sphereTube T i p = y
  · obtain ⟨i, p, rfl⟩ := hy
    exact .inr ⟨i, p, rfl, tubeWeight_sphereTube h i p⟩
  · exact .inl (tubeWeight_eq_zero fun i p hp => hy ⟨i, p, hp⟩)

theorem tubeWeight_mem (h : L.IsOpenTubeFamily T) (y : SphereThree) :
    tubeWeight T y ∈ Icc (0 : ℝ) 2 := by
  rcases tubeWeight_cases h y with hy | ⟨i, p, -, hy⟩ <;> rw [hy]
  exacts [⟨le_rfl, zero_le_two⟩, ⟨(coreWeight_pos _).le, coreWeight_le_two _⟩]

/-- The weight is continuous. -/
theorem continuous_tubeWeight (h : L.IsOpenTubeFamily T) : Continuous (tubeWeight T) := by
  refine continuous_finsetSum _ fun i _ => continuous_extend_zero (isOpenEmbedding_sphereTube h i)
    (continuous_coreWeight.comp continuous_snd.norm) fun ε hε => ?_
  refine (isCompact_univ.prod (isCompact_closedBall (0 : ℂ) (2 / ε + 1))).of_isClosed_subset
    (isClosed_le continuous_const (continuous_coreWeight.comp continuous_snd.norm).abs)
    fun p (hp : ε ≤ |coreWeight ‖p.2‖|) => ⟨mem_univ _, mem_closedBall_zero_iff.2 ?_⟩
  rw [abs_of_pos (coreWeight_pos _), coreWeight, le_div_iff₀ (by positivity)] at hp
  by_contra hlt
  have h1 : 2 / ε + 1 < ‖p.2‖ := not_le.1 hlt
  have h2 : 0 < 2 / ε := by positivity
  have h3 : 2 / ε * ε = 2 := div_mul_cancel₀ 2 hε.ne'
  nlinarith

end ConjectureProofs.FramingDefect

end
