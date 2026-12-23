import Canon.Other.Proofs.Lemmas.Skein.RibbonLevel.Follows
import Canon.Other.Proofs.Lemmas.Skein.RibbonLevel.DrawnChartStable
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.LocalExtr
import Mathlib.Topology.Order.Rolle

/-!
# The runs of a family of curves

Between two parameters at which the height has a local extremum or an arc stops, a curve is a
graph over an interval of heights. These runs are the strands of a chart.

## Main definitions

* `Canon.Skein.RibbonLevel.heightGraph`: a path as a graph over its heights.
* `Canon.Skein.RibbonLevel.Strands.Family.Run`: a run of a curve at a time.
* `Canon.Skein.RibbonLevel.Strands.Family.runChart`: the chart of the runs.

## Main statements

* `Canon.Skein.RibbonLevel.Strands.Family.isGraphs_runChart`
-/

noncomputable section

open Set Filter Topology Function

namespace Canon.Skein.RibbonLevel

universe u v

/-- The point at a height of a path on which the height is injective. -/
def heightGraph (f : ℝ → Point) (a b y : ℝ) : Point := f (invFunOn (fun t => f t 1) (Icc a b) y)

section Graph

variable {f : ℝ → Point} {a b : ℝ} (hab : a < b) (hc : ContinuousOn f (Icc a b))
  (hi : InjOn (fun t => f t 1) (Icc a b))
include hab hc hi

/-- An injective continuous height is strictly monotone, in one of two ways. -/
theorem height_monotone_cases :
    StrictMonoOn (fun t => f t 1) (Icc a b) ∧ f a 1 < f b 1 ∨
      StrictAntiOn (fun t => f t 1) (Icc a b) ∧ f b 1 < f a 1 :=
  (ContinuousOn.strictMonoOn_of_injOn_Icc' hab.le
      ((PiLp.continuous_apply 2 _ 1).comp_continuousOn hc) hi).imp
    (fun h => ⟨h, h (left_mem_Icc.2 hab.le) (right_mem_Icc.2 hab.le) hab⟩)
    fun h => ⟨h, h (left_mem_Icc.2 hab.le) (right_mem_Icc.2 hab.le) hab⟩

/-- The heights fill the interval between those of the ends. -/
theorem height_image :
    (fun t => f t 1) '' Icc a b = Icc (min (f a 1) (f b 1)) (max (f a 1) (f b 1)) := by
  have hcy := (PiLp.continuous_apply 2 _ 1).comp_continuousOn hc
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨t, ht, rfl⟩
    rcases height_monotone_cases hab hc hi with ⟨h, hlt⟩ | ⟨h, hlt⟩
    · rw [min_eq_left hlt.le, max_eq_right hlt.le]
      exact ⟨h.monotoneOn (left_mem_Icc.2 hab.le) ht ht.1,
        h.monotoneOn ht (right_mem_Icc.2 hab.le) ht.2⟩
    · rw [min_eq_right hlt.le, max_eq_left hlt.le]
      exact ⟨h.antitoneOn ht (right_mem_Icc.2 hab.le) ht.2,
        h.antitoneOn (left_mem_Icc.2 hab.le) ht ht.1⟩
  · have h := intermediate_value_uIcc (a := a) (b := b) (f := fun t => f t 1)
      (by rw [uIcc_of_le hab.le]; exact hcy)
    rwa [uIcc_of_le hab.le] at h

omit hab hc in
/-- At the height of a point the graph is at that point. -/
theorem heightGraph_height {t : ℝ} (ht : t ∈ Icc a b) : heightGraph f a b (f t 1) = f t := by
  rw [heightGraph, hi.leftInvOn_invFunOn ht]

/-- A point of the graph is a point of the path with that height. -/
theorem exists_heightGraph_eq {y : ℝ} (hy : y ∈ Icc (min (f a 1) (f b 1)) (max (f a 1) (f b 1))) :
    ∃ t ∈ Icc a b, f t 1 = y ∧ heightGraph f a b y = f t := by
  rw [← height_image hab hc hi] at hy
  obtain ⟨t, ht, rfl⟩ := hy
  exact ⟨t, ht, rfl, heightGraph_height hi ht⟩

/-- Inner parameters and inner heights correspond. -/
theorem height_mem_Ioo {t : ℝ} (ht : t ∈ Icc a b) :
    f t 1 ∈ Ioo (min (f a 1) (f b 1)) (max (f a 1) (f b 1)) ↔ t ∈ Ioo a b := by
  have ha := left_mem_Icc.2 hab.le
  have hb := right_mem_Icc.2 hab.le
  rcases height_monotone_cases hab hc hi with ⟨h, hlt⟩ | ⟨h, hlt⟩
  · simp only [min_eq_left hlt.le, max_eq_right hlt.le, mem_Ioo, h.lt_iff_lt ha ht,
      h.lt_iff_lt ht hb]
  · simp only [min_eq_right hlt.le, max_eq_left hlt.le, mem_Ioo, h.lt_iff_gt hb ht,
      h.lt_iff_gt ht ha]
    exact and_comm

/-- The graph is continuous. -/
theorem continuousOn_heightGraph :
    ContinuousOn (heightGraph f a b) (Icc (min (f a 1) (f b 1)) (max (f a 1) (f b 1))) := by
  have hI : ∀ y ∈ Icc (min (f a 1) (f b 1)) (max (f a 1) (f b 1)),
      invFunOn (fun t => f t 1) (Icc a b) y ∈ Icc a b ∧
        f (invFunOn (fun t => f t 1) (Icc a b) y) 1 = y := fun y hy =>
    invFunOn_pos ((height_image hab hc hi).ge hy)
  refine hc.comp (continuousOn_iff_isClosed.2 fun C hC =>
    ⟨(fun t => f t 1) '' (Icc a b ∩ C), ((isCompact_Icc.inter_right hC).image_of_continuousOn
      (((PiLp.continuous_apply 2 _ 1).comp_continuousOn hc).mono inter_subset_left)).isClosed,
      ?_⟩) fun y hy => (hI y hy).1
  ext y
  constructor
  · rintro ⟨hy, hy'⟩
    exact ⟨⟨_, ⟨(hI y hy').1, hy⟩, (hI y hy').2⟩, hy'⟩
  · rintro ⟨⟨t, ⟨ht, htC⟩, rfl⟩, hy'⟩
    exact ⟨by rw [mem_preimage, hi.leftInvOn_invFunOn ht]; exact htC, hy'⟩

end Graph

namespace Strands.Family

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
  {K : Strands κ Coupon} (F : K.Family) (s : ℝ)

/-- The parameters at which a run may end: local extrema of the height and the ends of arcs. -/
def IsCut (e : K.Curve) (t : ℝ) : Prop :=
  e.isRight ∧ (t = 0 ∨ t = 1) ∨
    (e.isRight → t ∈ Ioo (0 : ℝ) 1) ∧ IsLocalExtr (fun w => (F.curve e s w).1 1) t

/-- A run: two cuts without a cut between them, the first at a parameter of the curve run through
once. -/
structure Run where
  /-- The curve. -/
  curve : K.Curve
  /-- The first parameter. -/
  start : ℝ
  /-- The last parameter. -/
  stop : ℝ
  start_mem : start ∈ paramSet curve
  start_lt_stop : start < stop
  isCut_start : F.IsCut s curve start
  isCut_stop : F.IsCut s curve stop
  not_isCut : ∀ t ∈ Ioo start stop, ¬F.IsCut s curve t

variable {F s}

/-- The cuts of a circle repeat with each period. -/
theorem IsCut.add_intCast {i : Fin K.numLoops} {t : ℝ} (h : F.IsCut s (.inl i) t) (m : ℤ) :
    F.IsCut s (.inl i) (t + m) := by
  refine .inr ⟨by simp, ?_⟩
  have hf : (fun w => (F.curve (.inl i) s w).1 1) ∘ (fun w => w - (m : ℝ)) =
      fun w => (F.curve (.inl i) s w).1 1 := funext fun w => by
    simp only [comp_apply]
    rw [show w - (m : ℝ) = w + ((-m : ℤ) : ℝ) by push_cast; ring,
      F.curve_add_intCast (e := .inl i) (by simp)]
  rw [← hf]
  refine IsExtrFilter.comp_tendsto ?_
    ((by fun_prop : Continuous fun w : ℝ => w - m).tendsto' _ _ rfl)
  simp only [add_sub_cancel_right]
  exact (h.resolve_left fun h' => by simp at h').2

/-- A cut is a parameter of its curve. -/
theorem IsCut.mem_Icc {e : K.Curve} {t : ℝ} (h : F.IsCut s e t) :
    e.isRight → t ∈ Icc (0 : ℝ) 1 := fun he => by
  rcases h with ⟨-, rfl | rfl⟩ | ⟨h', -⟩
  exacts [left_mem_Icc.2 zero_le_one, right_mem_Icc.2 zero_le_one, Ioo_subset_Icc_self (h' he)]

/-- At a cut inside a curve the height is stationary. -/
theorem IsCut.velocity_eq_zero {e : K.Curve} {t : ℝ} (h : F.IsCut s e t)
    (hne : e.isRight → t ≠ 0 ∧ t ≠ 1) : F.velocity e s t 1 = 0 := by
  obtain ⟨hm, hx⟩ := h.resolve_left fun ⟨he, ht⟩ => ht.elim (hne he).1 (hne he).2
  refine hx.hasDerivAt_eq_zero ?_
  have hd : HasDerivAt (fun w => (F.curve e s w).1) (F.velocity e s t) t := by
    rcases e with i | i
    · exact (F.differentiable_loop i s t).hasDerivAt
    · exact (F.hasDerivWithinAt_curve (.inr i) s (Ioo_subset_Icc_self (hm rfl))).hasDerivAt
        (Icc_mem_nhds (hm rfl).1 (hm rfl).2)
  exact (EuclideanSpace.proj (1 : Fin 3)).hasFDerivAt.comp_hasDerivAt t hd

/-- A curve is continuous. -/
theorem continuousOn_curve_time (e : K.Curve) :
    ContinuousOn (fun t => (F.curve e s t).1) {t | e.isRight → t ∈ Icc (0 : ℝ) 1} := by
  rcases e with i | i
  · exact ((F.continuous_loop i).comp (continuous_const.prodMk continuous_id)).fst.continuousOn
  · exact ((F.continuous_edge i).comp (continuous_const.prodMk continuous_id).continuousOn
      fun t (ht : (Sum.inr i : K.Curve).isRight → t ∈ Icc (0 : ℝ) 1) => ⟨trivial, ht rfl⟩).fst

/-- Where no inner parameter is a cut the height is injective. -/
theorem injOn_height {e : K.Curve} {a b : ℝ} (hm : e.isRight → Icc a b ⊆ Icc 0 1)
    (hfree : ∀ t ∈ Ioo a b, ¬F.IsCut s e t) :
    InjOn (fun t => (F.curve e s t).1 1) (Icc a b) := by
  intro x hx y hy hxy
  by_contra hne
  wlog hlt : x < y generalizing x y
  · exact this hy hx hxy.symm (Ne.symm hne) ((Ne.symm hne).lt_of_le (not_lt.1 hlt))
  obtain ⟨c, hc, he⟩ := exists_isLocalExtr_Ioo hlt (((PiLp.continuous_apply 2 _ 1).comp_continuousOn
    (F.continuousOn_curve_time e)).mono fun t ht he => hm he ⟨hx.1.trans ht.1, ht.2.trans hy.2⟩) hxy
  refine hfree c ⟨hx.1.trans_lt hc.1, hc.2.trans_le hy.2⟩ (.inr ⟨fun hR => ?_, he⟩)
  exact ⟨(hm hR hx).1.trans_lt hc.1, hc.2.trans_le (hm hR hy).2⟩

namespace Run

variable (p : F.Run s)

/-- The point at a parameter of the curve of a run. -/
def path (t : ℝ) : Point := (F.curve p.curve s t).1

theorem subset_domain (he : p.curve.isRight) : Icc p.start p.stop ⊆ Icc (0 : ℝ) 1 :=
  Icc_subset_Icc (p.isCut_start.mem_Icc he).1 (p.isCut_stop.mem_Icc he).2

theorem continuousOn_path : ContinuousOn p.path (Icc p.start p.stop) :=
  (F.continuousOn_curve_time p.curve).mono fun _ ht he => p.subset_domain he ht

theorem injOn_path : InjOn (fun t => p.path t 1) (Icc p.start p.stop) :=
  injOn_height p.subset_domain p.not_isCut

/-- The lowest height. -/
def lo : ℝ := min (p.path p.start 1) (p.path p.stop 1)

/-- The highest height. -/
def hi : ℝ := max (p.path p.start 1) (p.path p.stop 1)

/-- The point at a height. -/
def place : ℝ → Point := heightGraph p.path p.start p.stop

/-- The colour and direction. -/
def strandEnd : TangleEnd κ :=
  (Sum.elim K.loopColour K.edgeColour p.curve, decide (p.path p.start 1 < p.path p.stop 1))

theorem lo_lt_hi : p.lo < p.hi :=
  min_lt_max.2 fun h => p.start_lt_stop.ne (p.injOn_path (left_mem_Icc.2 p.start_lt_stop.le)
    (right_mem_Icc.2 p.start_lt_stop.le) h)

theorem continuousOn_place : ContinuousOn p.place (Icc p.lo p.hi) :=
  continuousOn_heightGraph p.start_lt_stop p.continuousOn_path p.injOn_path

theorem exists_param {y : ℝ} (hy : y ∈ Icc p.lo p.hi) :
    ∃ t ∈ Icc p.start p.stop, p.path t 1 = y ∧ p.place y = p.path t :=
  exists_heightGraph_eq p.start_lt_stop p.continuousOn_path p.injOn_path hy

theorem place_one {y : ℝ} (hy : y ∈ Icc p.lo p.hi) : p.place y 1 = y := by
  obtain ⟨t, -, e₁, e₂⟩ := p.exists_param hy
  rw [e₂, e₁]

/-- At the heights of a run's parameters its place is the point of the curve. -/
theorem place_path {t : ℝ} (ht : t ∈ Icc p.start p.stop) :
    p.path t 1 ∈ Icc p.lo p.hi ∧ p.place (p.path t 1) = p.path t :=
  ⟨(height_image p.start_lt_stop p.continuousOn_path p.injOn_path).le ⟨t, ht, rfl⟩,
    heightGraph_height p.injOn_path ht⟩

/-- Inner parameters have the inner heights. -/
theorem path_mem_Ioo {t : ℝ} (ht : t ∈ Icc p.start p.stop) :
    p.path t 1 ∈ Ioo p.lo p.hi ↔ t ∈ Ioo p.start p.stop :=
  height_mem_Ioo p.start_lt_stop p.continuousOn_path p.injOn_path ht

end Run

variable (hfin : {z : K.Curve × ℝ | z.2 ∈ paramSet z.1 ∧ F.IsCut s z.1 z.2}.Finite)
include hfin

/-- The runs are finitely many. -/
theorem finite_run : Finite (F.Run s) := by
  have := hfin.to_subtype
  refine Finite.of_injective
    (β := ↥{z : K.Curve × ℝ | z.2 ∈ paramSet z.1 ∧ F.IsCut s z.1 z.2})
    (fun p => ⟨(p.curve, p.start), p.start_mem, p.isCut_start⟩) ?_
  rintro ⟨e, a, b, ha, hab, hca, hcb, hn⟩ ⟨e', a', b', ha', hab', hca', hcb', hn'⟩ h
  obtain ⟨rfl, rfl⟩ : e = e' ∧ a = a' := by simpa using h
  obtain rfl : b = b' := le_antisymm (le_of_not_gt fun hlt => hn b' ⟨hab', hlt⟩ hcb')
    (le_of_not_gt fun hlt => hn' b ⟨hab, hlt⟩ hcb)
  rfl

/-- The numbers of the runs. -/
def runEquiv : F.Run s ≃ Fin (Nat.card (F.Run s)) :=
  @Finite.equivFin _ (finite_run hfin)

/-- The chart whose strands are the runs. -/
def runChart : Chart κ where
  size := Nat.card (F.Run s)
  lo i := ((runEquiv hfin).symm i).lo
  hi i := ((runEquiv hfin).symm i).hi
  place i := ((runEquiv hfin).symm i).place
  strandEnd i := ((runEquiv hfin).symm i).strandEnd

/-- The runs are graphs over intervals of positive length. -/
theorem isGraphs_runChart :
    (runChart hfin).IsGraphs ∧ ∀ i, (runChart hfin).lo i < (runChart hfin).hi i :=
  ⟨fun i => ⟨((runEquiv hfin).symm i).lo_lt_hi.le, ((runEquiv hfin).symm i).continuousOn_place,
    fun _ hy => ((runEquiv hfin).symm i).place_one hy⟩, fun i => ((runEquiv hfin).symm i).lo_lt_hi⟩

omit hfin in
/-- Two runs that share an inner parameter, up to periods, are one. -/
theorem Run.eq_of_mem {p q : F.Run s} {t : ℝ} {m : ℤ} (he : p.curve = q.curve)
    (hm : p.curve.isRight → m = 0) (ht : t ∈ Ioo p.start p.stop)
    (ht' : t + m ∈ Ioo q.start q.stop) : p = q := by
  obtain ⟨e, a, b, ha, hab, hca, hcb, hn⟩ := p
  obtain ⟨e', a', b', ha', hab', hca', hcb', hn'⟩ := q
  dsimp only at he hm ht ht'
  subst he
  have shift : ∀ {w : ℝ} {l : ℤ}, (e.isRight → l = 0) → F.IsCut s e w → F.IsCut s e (w + l) :=
    fun {w l} hl h => by
      rcases e with i | i
      exacts [h.add_intCast l, by simpa [hl rfl] using h]
  have hm' : e.isRight → -m = 0 := fun he => by simp [hm he]
  have ea : a + m = a' := by
    rcases lt_trichotomy (a + (m : ℝ)) a' with h | h | h
    · exact absurd (by simpa [sub_eq_add_neg] using shift hm' hca')
        (hn (a' - m) ⟨by linarith, by linarith [ht.2, ht'.1]⟩)
    · exact h
    · exact absurd (shift hm hca) (hn' _ ⟨h, by linarith [ht.1, ht'.2]⟩)
  have eb : b + m = b' := by
    rcases lt_trichotomy (b + (m : ℝ)) b' with h | h | h
    · exact absurd (shift hm hcb) (hn' _ ⟨by linarith [ht.2, ht'.1], h⟩)
    · exact h
    · exact absurd (by simpa [sub_eq_add_neg] using shift hm' hcb')
        (hn (b' - m) ⟨by linarith [ht.1, ht'.2], by linarith⟩)
  obtain rfl : m = 0 := by
    rcases e with i | i
    · have h₁ : ((-1 : ℤ) : ℝ) < m := by push_cast; linarith [ha.2, ha'.1]
      have h₂ : (m : ℝ) < ((1 : ℤ) : ℝ) := by push_cast; linarith [ha.1, ha'.2]
      have := Int.cast_lt.1 h₁
      have := Int.cast_lt.1 h₂
      omega
    · exact hm rfl
  simp only [Int.cast_zero, add_zero] at ea eb
  subst ea eb
  rfl

omit hfin in
/-- Two cuts without a cut between them give a run, up to periods. -/
theorem exists_run_of_cuts {e : K.Curve} {a b : ℝ} (ha : F.IsCut s e a) (hb : F.IsCut s e b)
    (hab : a < b) (hn : ∀ t ∈ Ioo a b, ¬F.IsCut s e t) :
    ∃ (p : F.Run s) (m : ℤ), (e.isRight → m = 0) ∧ p.curve = e ∧ p.start = a + m ∧
      p.stop = b + m := by
  rcases e with i | i
  · refine ⟨⟨.inl i, a + (-⌊a⌋ : ℤ), b + (-⌊a⌋ : ℤ), ⟨?_, ?_⟩, by linarith, ha.add_intCast _,
      hb.add_intCast _, fun t ht h => hn (t + (⌊a⌋ : ℤ)) ?_ (h.add_intCast _)⟩, -⌊a⌋, by simp, rfl,
      rfl, rfl⟩
    · push_cast; linarith [Int.floor_le a]
    · push_cast; linarith [Int.lt_floor_add_one a]
    · push_cast at ht ⊢; constructor <;> linarith [ht.1, ht.2]
  · exact ⟨⟨.inr i, a, b, ha.mem_Icc rfl, hab, ha, hb, hn⟩, 0, fun _ => rfl, rfl, by simp, by simp⟩

omit hfin in
/-- A circle has a cut. -/
theorem exists_isCut_loop (i : Fin K.numLoops) : ∃ t, F.IsCut s (.inl i) t := by
  set f : ℝ → ℝ := fun w => (F.curve (.inl i) s w).1 1
  have hc : Continuous f :=
    (PiLp.continuous_apply 2 _ 1).comp
      ((F.continuous_loop i).comp (continuous_const.prodMk continuous_id)).fst
  obtain ⟨t, -, ht⟩ :=
    isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 (zero_le_one (α := ℝ))) hc.continuousOn
  refine ⟨t, .inr ⟨by simp, .inr (Eventually.of_forall fun w => ?_)⟩⟩
  have h : f (Int.fract w) ≤ f t := ht ⟨Int.fract_nonneg w, (Int.fract_lt_one w).le⟩
  have e := F.curve_add_intCast (e := .inl i) (m := -⌊w⌋) (by simp) s w
  rw [Int.cast_neg, ← sub_eq_add_neg] at e
  simp only [f, Int.fract, e] at h
  exact h

/-- A bounded set of parameters holds finitely many cuts. -/
theorem finite_isCut (e : K.Curve) (a b : ℝ) : {t | F.IsCut s e t ∧ t ∈ Icc a b}.Finite := by
  have h₀ : {t | t ∈ paramSet e ∧ F.IsCut s e t}.Finite :=
    hfin.preimage (f := fun t => (e, t)) fun x _ y _ h => congrArg Prod.snd h
  rcases e with i | i
  · refine ((h₀.prod (finite_Icc ⌊a⌋ ⌊b⌋)).image fun q : ℝ × ℤ => q.1 + q.2).subset ?_
    rintro t ⟨ht, hta, htb⟩
    refine ⟨(Int.fract t, ⌊t⌋), ⟨⟨⟨Int.fract_nonneg t, Int.fract_lt_one t⟩, ?_⟩,
      Int.floor_mono hta, Int.floor_mono htb⟩, Int.fract_add_floor t⟩
    simpa [Int.fract, sub_eq_add_neg] using ht.add_intCast (-⌊t⌋)
  · exact h₀.subset fun t ht => ⟨ht.1.mem_Icc rfl, ht.1⟩

/-- The next cut. -/
theorem exists_next_isCut (e : K.Curve) {t : ℝ} (ht : e.isRight → t < 1) :
    ∃ b, F.IsCut s e b ∧ t < b ∧ ∀ w ∈ Ioo t b, ¬F.IsCut s e w := by
  obtain ⟨b₀, hb₀, htb⟩ : ∃ b, F.IsCut s e b ∧ t < b := by
    rcases e with i | i
    · obtain ⟨c, hc⟩ := exists_isCut_loop (F := F) (s := s) i
      refine ⟨c + (⌊t - c⌋ + 1 : ℤ), hc.add_intCast _, ?_⟩
      have := Int.lt_floor_add_one (t - c)
      push_cast
      linarith
    · exact ⟨1, .inl ⟨rfl, .inr rfl⟩, ht rfl⟩
  obtain ⟨b, ⟨hbc, hb⟩, hmin⟩ := Set.exists_min_image {w | F.IsCut s e w ∧ w ∈ Ioc t b₀} id
    ((finite_isCut hfin e t b₀).subset fun w hw => ⟨hw.1, hw.2.1.le, hw.2.2⟩)
    ⟨b₀, hb₀, htb, le_rfl⟩
  exact ⟨b, hbc, hb.1, fun w hw hc => (hmin w ⟨hc, hw.1, hw.2.le.trans hb.2⟩).not_gt hw.2⟩

/-- The cut before. -/
theorem exists_prev_isCut (e : K.Curve) {t : ℝ} (ht : e.isRight → 0 < t) :
    ∃ a, F.IsCut s e a ∧ a < t ∧ ∀ w ∈ Ioo a t, ¬F.IsCut s e w := by
  obtain ⟨a₀, ha₀, hat⟩ : ∃ a, F.IsCut s e a ∧ a < t := by
    rcases e with i | i
    · obtain ⟨c, hc⟩ := exists_isCut_loop (F := F) (s := s) i
      refine ⟨c + (⌊t - c⌋ - 1 : ℤ), hc.add_intCast _, ?_⟩
      have := Int.floor_le (t - c)
      push_cast
      linarith
    · exact ⟨0, .inl ⟨rfl, .inl rfl⟩, ht rfl⟩
  obtain ⟨a, ⟨hac, ha⟩, hmax⟩ := Set.exists_max_image {w | F.IsCut s e w ∧ w ∈ Ico a₀ t} id
    ((finite_isCut hfin e a₀ t).subset fun w hw => ⟨hw.1, hw.2.1, hw.2.2.le⟩)
    ⟨a₀, ha₀, le_rfl, hat⟩
  exact ⟨a, hac, ha.2, fun w hw hc => (hmax w ⟨hc, ha.1.trans hw.1.le, hw.2⟩).not_gt hw.1⟩

/-- A parameter that is no cut lies inside a run. -/
theorem exists_run {e : K.Curve} {t : ℝ} (ht : e.isRight → t ∈ Icc (0 : ℝ) 1)
    (hc : ¬F.IsCut s e t) :
    ∃ (p : F.Run s) (m : ℤ), (e.isRight → m = 0) ∧ p.curve = e ∧
      t + m ∈ Ioo p.start p.stop := by
  obtain ⟨b, hb, htb, hn⟩ := exists_next_isCut hfin e (t := t) fun he =>
    (ht he).2.lt_of_ne fun e' => hc (.inl ⟨he, .inr e'⟩)
  obtain ⟨a, ha, hat, hn'⟩ := exists_prev_isCut hfin e (t := t) fun he =>
    (ht he).1.lt_of_ne fun e' => hc (.inl ⟨he, .inl e'.symm⟩)
  obtain ⟨p, m, hm, he, e₁, e₂⟩ := exists_run_of_cuts ha hb (hat.trans htb) fun w hw => by
    rcases lt_trichotomy w t with h | rfl | h
    exacts [hn' w ⟨hw.1, h⟩, hc, hn w ⟨h, hw.2⟩]
  exact ⟨p, m, hm, he, by rw [e₁]; linarith, by rw [e₂]; linarith⟩

/-- At a turn of the height two runs come together from below or from above. -/
theorem Run.exists_adjacent (p : F.Run s) {t : ℝ} (ht : t = p.start ∨ t = p.stop)
    (hne : p.curve.isRight → t ≠ 0 ∧ t ≠ 1) :
    ∃ q, q ≠ p ∧ (p.path t 1 = p.hi → q.hi = p.hi ∧ q.place q.hi = p.place p.hi) ∧
      (p.path t 1 = p.lo → q.lo = p.lo ∧ q.place q.lo = p.place p.lo) := by
  set g : ℝ → ℝ := fun w => (F.curve p.curve s w).1 1
  have hcut : F.IsCut s p.curve t := by
    rcases ht with rfl | rfl
    exacts [p.isCut_start, p.isCut_stop]
  obtain ⟨-, hx⟩ := hcut.resolve_left fun ⟨he, h⟩ => h.elim (hne he).1 (hne he).2
  have htI : t ∈ Icc p.start p.stop := by
    rcases ht with rfl | rfl <;> constructor <;> linarith [p.start_lt_stop]
  obtain ⟨q, m, hm, he, hend, hside⟩ : ∃ (q : F.Run s) (m : ℤ), (p.curve.isRight → m = 0) ∧
      q.curve = p.curve ∧ (t = p.stop ∧ q.start = t + m ∨ t = p.start ∧ q.stop = t + m) ∧
      t + m ∈ Icc q.start q.stop := by
    rcases ht with rfl | rfl
    · obtain ⟨a, ha, hat, hn⟩ := exists_prev_isCut hfin p.curve (t := p.start) fun he =>
        (p.isCut_start.mem_Icc he).1.lt_of_ne (hne he).1.symm
      obtain ⟨q, m, hm, he, e₁, e₂⟩ := exists_run_of_cuts ha hcut hat hn
      exact ⟨q, m, hm, he, .inr ⟨rfl, e₂⟩, by rw [e₁]; linarith, e₂.ge⟩
    · obtain ⟨b, hb, htb, hn⟩ := exists_next_isCut hfin p.curve (t := p.stop) fun he =>
        (p.isCut_stop.mem_Icc he).2.lt_of_ne (hne he).2
      obtain ⟨q, m, hm, he, e₁, e₂⟩ := exists_run_of_cuts hcut hb htb hn
      exact ⟨q, m, hm, he, .inl ⟨rfl, e₁⟩, e₁.le, by rw [e₂]; linarith⟩
  have hpath : ∀ w, q.path (w + m) = p.path w := fun w => by
    rw [Run.path, Run.path, he, F.curve_add_intCast (m := m) hm]
  obtain ⟨-, hpl⟩ := p.place_path htI
  obtain ⟨-, hql⟩ := q.place_path hside
  rw [hpath] at hql
  have hpI : ∀ w ∈ Ioo p.start p.stop, p.path w 1 ∈ Ioo p.lo p.hi := fun w hw =>
    (p.path_mem_Ioo (Ioo_subset_Icc_self hw)).2 hw
  have hqI : ∀ w : ℝ, w + m ∈ Ioo q.start q.stop → p.path w 1 ∈ Ioo q.lo q.hi := fun w hw =>
    hpath w ▸ (q.path_mem_Ioo (Ioo_subset_Icc_self hw)).2 hw
  have hends : p.path t 1 = p.lo ∨ p.path t 1 = p.hi := by
    rcases ht with rfl | rfl
    · rcases min_choice (p.path p.start 1) (p.path p.stop 1) with h | h
      · exact .inl h.symm
      · exact .inr (max_eq_left (h ▸ min_le_left _ _)).symm
    · rcases min_choice (p.path p.start 1) (p.path p.stop 1) with h | h
      · exact .inr (max_eq_right (h ▸ min_le_right _ _)).symm
      · exact .inl h.symm
  have hqe : p.path t 1 = q.lo ∨ p.path t 1 = q.hi := by
    have h := (q.place_path hside).1
    rw [hpath] at h
    rcases h.1.eq_or_lt with h₁ | h₁
    · exact .inl h₁.symm
    · rcases h.2.eq_or_lt with h₂ | h₂
      · exact .inr h₂
      · have := (q.path_mem_Ioo hside).1 (by rw [hpath]; exact ⟨h₁, h₂⟩)
        rcases hend with ⟨-, e⟩ | ⟨-, e⟩ <;> linarith [this.1, this.2]
  refine ⟨q, fun e => ?_, fun hh => ?_, fun hh => ?_⟩
  · subst e
    have h0 : q.path q.start 1 = q.path q.stop 1 := by
      rcases hend with ⟨rfl, e⟩ | ⟨rfl, e⟩
      · rw [e, hpath]
      · rw [e, hpath]
    exact q.start_lt_stop.ne (q.injOn_path (left_mem_Icc.2 q.start_lt_stop.le)
      (right_mem_Icc.2 q.start_lt_stop.le) h0)
  all_goals
    have hq' : ∃ᶠ w : ℝ in 𝓝 t, w + m ∈ Ioo q.start q.stop := by
      rcases hend with ⟨rfl, e⟩ | ⟨rfl, e⟩
      · refine Frequently.filter_mono (f := 𝓝[>] p.stop) (Eventually.frequently ?_)
          nhdsWithin_le_nhds
        filter_upwards [Ioo_mem_nhdsGT (show p.stop < q.stop - m by linarith [q.start_lt_stop])]
          with w hw using ⟨by linarith [hw.1], by linarith [hw.2]⟩
      · refine Frequently.filter_mono (f := 𝓝[<] p.start) (Eventually.frequently ?_)
          nhdsWithin_le_nhds
        filter_upwards [Ioo_mem_nhdsLT (show q.start - m < p.start by linarith [q.start_lt_stop])]
          with w hw using ⟨by linarith [hw.1], by linarith [hw.2]⟩
    have hp' : ∃ᶠ w in 𝓝 t, w ∈ Ioo p.start p.stop := by
      rcases ht with rfl | rfl
      · exact Frequently.filter_mono (f := 𝓝[>] p.start)
          (Eventually.frequently (Ioo_mem_nhdsGT p.start_lt_stop)) nhdsWithin_le_nhds
      · exact Frequently.filter_mono (f := 𝓝[<] p.stop)
          (Eventually.frequently (Ioo_mem_nhdsLT p.start_lt_stop)) nhdsWithin_le_nhds
    rcases hx with hx | hx <;>
      obtain ⟨w, hw, hle⟩ := (hp'.and_eventually hx).exists <;>
      obtain ⟨w', hw', hle'⟩ := (hq'.and_eventually hx).exists <;>
      have h₁ := hpI w hw <;> have h₂ := hqI w' hw'
  · exact absurd (hh ▸ hle : p.hi ≤ p.path w 1) h₁.2.not_ge
  · have e : q.hi = p.path t 1 := (hqe.resolve_left fun e =>
      (h₂.1.trans_le (show p.path w' 1 ≤ p.path t 1 from hle')).ne e.symm).symm
    exact ⟨e.trans hh, by rw [e, hql, ← hh, hpl]⟩
  · have e : q.lo = p.path t 1 := (hqe.resolve_right fun e =>
      ((show p.path t 1 ≤ p.path w' 1 from hle').trans_lt h₂.2).ne e).symm
    exact ⟨e.trans hh, by rw [e, hql, ← hh, hpl]⟩
  · exact absurd (hh ▸ hle : p.path w 1 ≤ p.lo) h₁.1.not_ge

omit hfin in
/-- Where the velocity is not level it points in the direction of the run. -/
theorem Run.velocity_sign (p : F.Run s) {t : ℝ} (ht : t ∈ Ioo p.start p.stop)
    (h : F.velocity p.curve s t 1 ≠ 0) :
    bif p.strandEnd.2 then 0 < F.velocity p.curve s t 1 else F.velocity p.curve s t 1 < 0 := by
  have hI := Ioo_subset_Icc_self ht
  have hw : Icc p.start p.stop ⊆ {t | p.curve.isRight → t ∈ Icc (0 : ℝ) 1} := fun w hw he =>
    p.subset_domain he hw
  have hd : HasDerivAt (fun w => p.path w 1) (F.velocity p.curve s t 1) t := by
    refine (EuclideanSpace.proj (1 : Fin 3)).hasFDerivAt.comp_hasDerivAt t
      (f := fun w => (F.curve p.curve s w).1) ?_
    rcases hc : p.curve with i | i
    · exact (F.differentiable_loop i s t).hasDerivAt
    · rw [hc] at hw
      exact (F.hasDerivWithinAt_curve (.inr i) s (hw hI rfl)).hasDerivAt
        (Icc_mem_nhds ((hw (left_mem_Icc.2 p.start_lt_stop.le) rfl).1.trans_lt ht.1)
          (ht.2.trans_le (hw (right_mem_Icc.2 p.start_lt_stop.le) rfl).2))
  have e := hd.hasDerivWithinAt.derivWithin
    (uniqueDiffOn_Icc p.start_lt_stop t hI)
  rcases height_monotone_cases p.start_lt_stop p.continuousOn_path p.injOn_path with
    ⟨hm, hlt⟩ | ⟨hm, hlt⟩
  · simp only [Run.strandEnd, decide_eq_true hlt, cond_true]
    exact (e ▸ hm.monotoneOn.derivWithin_nonneg).lt_of_ne h.symm
  · simp only [Run.strandEnd, decide_eq_false hlt.not_gt, cond_false]
    exact (e ▸ hm.antitoneOn.derivWithin_nonpos).lt_of_ne h

end Strands.Family

end Canon.Skein.RibbonLevel

end
