import Canon.Published3.Geometry.MetricGluing
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.MetricSpace.Gluing

/-!
# Tests of the gluing of metric spaces

* Mathlib's gluing of two metric spaces along isometric subsets is a gluing;
* the line is the gluing of two half-lines at their end points, but not of one or of three of them,
  and a half-line is not the gluing of two half-lines;
* two of the spaces meet exactly in the common subspace;
* a gluing is unique up to an isometry that respects the maps of the spaces;
* the gluing of one space is this space.
-/

namespace Published3.MetricGluingSanity

open Set Filter Topology

/-- Mathlib's gluing of two copies of a space along isometric subsets. -/
theorem isMetricGluing_glueSpace {X Z : Type*} [Nonempty Z] [MetricSpace Z] [MetricSpace X]
    {Φ Ψ : Z → X} (hΦ : Isometry Φ) (hΨ : Isometry Ψ) (cΦ : IsClosed (range Φ))
    (cΨ : IsClosed (range Ψ)) :
    IsMetricGluing (fun b : Bool => cond b Φ Ψ)
      (fun b => cond b (Metric.toGlueL hΦ hΨ) (Metric.toGlueR hΦ hΨ)) where
  nonempty := inferInstance
  isometry_inclusion b := by cases b <;> assumption
  isClosed_range b := by cases b <;> assumption
  isometry b := by
    cases b
    · exact Metric.toGlueR_isometry hΦ hΨ
    · exact Metric.toGlueL_isometry hΦ hΨ
  exists_eq c := by
    obtain ⟨x | y, rfl⟩ := Quotient.exists_rep c
    · exact ⟨true, x, rfl⟩
    · exact ⟨false, y, rfl⟩
  apply_inclusion b c a := by
    have h := congrFun (Metric.toGlue_commute hΦ hΨ) a
    cases b <;> cases c <;> first | rfl | exact h | exact h.symm
  dist_eq {b c} h x y := by
    have key (x y : X) : dist (Metric.toGlueL hΦ hΨ x) (Metric.toGlueR hΦ hΨ y) =
        ⨅ a, (dist x (Φ a) + dist y (Ψ a)) :=
      add_zero _
    cases b <;> cases c <;> simp only [ne_eq, not_true_eq_false] at h
    · change dist (Metric.toGlueR hΦ hΨ x) (Metric.toGlueL hΦ hΨ y) =
        ⨅ a, (dist x (Ψ a) + dist (Φ a) y)
      rw [dist_comm, key]
      exact iInf_congr fun a => by rw [add_comm, dist_comm y]
    · change dist (Metric.toGlueL hΦ hΨ x) (Metric.toGlueR hΦ hΨ y) =
        ⨅ a, (dist x (Φ a) + dist (Ψ a) y)
      rw [key]
      exact iInf_congr fun a => by rw [dist_comm y]

/-- The half-line. -/
abbrev HalfLine : Type := Ici (0 : ℝ)

/-- The end point of the half-line. -/
def endPoint (_ : Unit) : HalfLine := ⟨0, self_mem_Ici⟩

/-- The point of the half-line at distance one from the end point. -/
def unitPoint : HalfLine := ⟨1, mem_Ici.2 zero_le_one⟩

theorem endPoint_ne_unitPoint (a : Unit) : endPoint a ≠ unitPoint := fun h =>
  zero_ne_one (congrArg Subtype.val h)

theorem isometry_endPoint : Isometry endPoint := Isometry.of_dist_eq fun _ _ => by simp

theorem isClosed_range_endPoint : IsClosed (range endPoint) := (finite_range _).isClosed

/-- The line is the gluing of two half-lines. -/
theorem isMetricGluing_line :
    IsMetricGluing (fun _ : Bool => endPoint) fun b x => cond b x.1 (-x.1) where
  nonempty := inferInstance
  isometry_inclusion _ := isometry_endPoint
  isClosed_range _ := isClosed_range_endPoint
  isometry b := by
    cases b
    · refine Isometry.of_dist_eq fun x y => ?_
      rw [Subtype.dist_eq, Real.dist_eq, Real.dist_eq, ← abs_neg (x.1 - y.1), neg_sub]
      exact congrArg _ (by simp; ring)
    · exact isometry_subtype_coe
  exists_eq c := (le_total 0 c).elim (fun h => ⟨true, ⟨c, h⟩, rfl⟩)
    fun h => ⟨false, ⟨-c, neg_nonneg.2 h⟩, neg_neg c⟩
  apply_inclusion b c a := by cases b <;> cases c <;> simp [endPoint]
  dist_eq {b c} h x y := by
    have hx : 0 ≤ x.1 := x.2
    have hy : 0 ≤ y.1 := y.2
    cases b <;> cases c <;> simp only [ne_eq, not_true_eq_false] at h
    · simp [endPoint, Subtype.dist_eq, Real.dist_eq, abs_of_nonneg hx, abs_of_nonneg hy]
      rw [abs_of_nonpos (by linarith)]
      ring
    · simp [endPoint, Subtype.dist_eq, Real.dist_eq, abs_of_nonneg hx, abs_of_nonneg hy]
      linarith

section General

variable {L A C : Type*} {X : L → Type*} [MetricSpace A] [∀ l, MetricSpace (X l)] [MetricSpace C]
  {i : ∀ l, A → X l} {f : ∀ l, X l → C}

/-- Two of the spaces meet exactly in the common subspace. -/
theorem apply_eq_apply_iff (h : IsMetricGluing i f) {l m : L} (hlm : l ≠ m) (x : X l) (y : X m) :
    f l x = f m y ↔ ∃ a, i l a = x ∧ i m a = y := by
  refine ⟨fun e => ?_, ?_⟩
  · have := h.nonempty
    have h0 : ⨅ a, (dist x (i l a) + dist (i m a) y) = 0 := by
      rw [← h.dist_eq hlm, e, dist_self]
    have hs (n : ℕ) : ∃ a, dist x (i l a) + dist (i m a) y < 1 / (n + 1 : ℝ) :=
      exists_lt_of_ciInf_lt (h0.trans_lt (by positivity))
    choose a ha using hs
    have ht : Tendsto (fun n : ℕ => 1 / (n + 1 : ℝ)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have hx : Tendsto (fun n => i l (a n)) atTop (𝓝 x) := by
      rw [tendsto_iff_dist_tendsto_zero]
      refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) ht
      rw [dist_comm]
      linarith [ha n, dist_nonneg (x := i m (a n)) (y := y)]
    have hy : Tendsto (fun n => i m (a n)) atTop (𝓝 y) := by
      rw [tendsto_iff_dist_tendsto_zero]
      refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) ht
      linarith [ha n, dist_nonneg (x := x) (y := i l (a n))]
    obtain ⟨b, rfl⟩ := (h.isClosed_range l).mem_of_tendsto hx (Eventually.of_forall fun n =>
      mem_range_self _)
    refine ⟨b, rfl, tendsto_nhds_unique ?_ hy⟩
    exact ((h.isometry_inclusion m).continuous.tendsto b).comp
      ((h.isometry_inclusion l).isEmbedding.tendsto_nhds_iff.2 hx)
  · rintro ⟨a, rfl, rfl⟩
    exact h.apply_inclusion l m a

/-- The distances of a gluing depend on the spaces and their common subspace alone. -/
theorem dist_eq_dist {C' : Type*} [MetricSpace C'] {f' : ∀ l, X l → C'} (h : IsMetricGluing i f)
    (h' : IsMetricGluing i f') (l m : L) (x : X l) (y : X m) :
    dist (f l x) (f m y) = dist (f' l x) (f' m y) := by
  by_cases e : l = m
  · subst e
    rw [(h.isometry l).dist_eq, (h'.isometry l).dist_eq]
  · rw [h.dist_eq e, h'.dist_eq e]

/-- A gluing is unique up to a unique isometry that respects the maps. -/
theorem existsUnique_isometryEquiv {C' : Type*} [MetricSpace C'] {f' : ∀ l, X l → C'}
    (h : IsMetricGluing i f) (h' : IsMetricGluing i f') :
    ∃! e : C ≃ᵢ C', ∀ l x, e (f l x) = f' l x := by
  choose l x hx using h.exists_eq
  choose l' x' hx' using h'.exists_eq
  have key (m : L) (y : X m) : f' (l (f m y)) (x (f m y)) = f' m y := by
    rw [← dist_eq_zero, ← dist_eq_dist h h', hx, dist_self]
  refine ⟨IsometryEquiv.mk' (fun c => f' (l c) (x c)) (fun c => f (l' c) (x' c)) (fun c => ?_)
    (Isometry.of_dist_eq fun c d => ?_), key, fun e he => IsometryEquiv.ext fun c => ?_⟩
  · rw [key, hx']
  · rw [← dist_eq_dist h h', hx, hx]
  · obtain ⟨m, y, rfl⟩ := h.exists_eq c
    exact (he m y).trans (key m y).symm

/-- The gluing of one space is this space. -/
theorem bijective_of_unique [Unique L] (h : IsMetricGluing i f) :
    Function.Bijective (f default) :=
  ⟨(h.isometry default).injective, fun c => by
    obtain ⟨l, x, rfl⟩ := h.exists_eq c
    obtain rfl := Unique.eq_default l
    exact ⟨x, rfl⟩⟩

end General

/-- A half-line is not the gluing of two half-lines that lie on each other. -/
theorem not_isMetricGluing_fold :
    ¬ IsMetricGluing (fun _ : Bool => endPoint) fun _ x => x := fun h => by
  obtain ⟨a, ha, -⟩ := (apply_eq_apply_iff h Bool.false_ne_true unitPoint unitPoint).1 rfl
  exact endPoint_ne_unitPoint a ha

/-- The line is not the gluing of one half-line. -/
theorem not_isMetricGluing_single :
    ¬ IsMetricGluing (fun _ : Unit => endPoint) fun _ x => x.1 := fun h => by
  obtain ⟨x, hx⟩ := (bijective_of_unique h).2 (-1)
  have h0 : (0 : ℝ) ≤ x.1 := x.2
  change x.1 = -1 at hx
  linarith

/-- Without a common point there is no gluing. -/
theorem not_isMetricGluing_empty :
    ¬ IsMetricGluing (fun (_ : Unit) (a : Empty) => (a.elim : HalfLine)) fun _ x => x := fun h =>
  h.nonempty.elim Empty.elim

/-- The line is not the gluing of three half-lines. -/
theorem not_isMetricGluing_three (f : Fin 3 → HalfLine → ℝ) :
    ¬ IsMetricGluing (fun _ : Fin 3 => endPoint) f := fun h => by
  have h1 (l m : Fin 3) (hlm : l ≠ m) : f l unitPoint ≠ f m unitPoint := fun e => by
    obtain ⟨a, ha, -⟩ := (apply_eq_apply_iff h hlm _ _).1 e
    exact endPoint_ne_unitPoint a ha
  have h2 (l : Fin 3) : |f l unitPoint - f 0 (endPoint ())| = 1 := by
    rw [h.apply_inclusion 0 l, ← Real.dist_eq, (h.isometry l).dist_eq]
    simp [endPoint, unitPoint, Subtype.dist_eq, Real.dist_eq]
  have h01 := h1 0 1 (by decide)
  have h02 := h1 0 2 (by decide)
  have h12 := h1 1 2 (by decide)
  have e (l : Fin 3) := (abs_eq zero_le_one).1 (h2 l)
  rcases e 0 with e0 | e0 <;> rcases e 1 with e1 | e1 <;> rcases e 2 with e2 | e2 <;>
    first
    | exact h01 (by linarith)
    | exact h02 (by linarith)
    | exact h12 (by linarith)

end Published3.MetricGluingSanity
