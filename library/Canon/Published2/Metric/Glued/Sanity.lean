/-
Tests for the distance of a space that is glued from metric pieces.
-/
import Canon.Lemmas.Links2.Metric.Glued
import Canon.Published2.Metric.Glued
import Mathlib.Analysis.Normed.Group.AddCircle

/-!
# Tests for the distance of a space that is glued from metric pieces
-/

namespace Published2.Metric.GluedSanity

open Set
open scoped ENNReal

variable {ι Z : Type*} {X : ι → Type*} [∀ i, PseudoEMetricSpace (X i)]

/-- With `gluedEDist` as its distance the glued space is an extended pseudometric space. -/
theorem exists_pseudoEMetricSpace (φ : ∀ i, X i → Z) :
    ∃ d : PseudoEMetricSpace Z, d.edist = gluedEDist φ :=
  ⟨{ edist := gluedEDist φ
     edist_self := gluedEDist_self
     edist_comm := gluedEDist_comm
     edist_triangle := gluedEDist_triangle }, rfl⟩

/-- The distance `gluedEDist` is the greatest one for which the maps of the pieces into the glued
space do not increase distances. -/
theorem forall_edist_le_gluedEDist_iff [PseudoEMetricSpace Z] (φ : ∀ i, X i → Z) :
    (∀ z w, edist z w ≤ gluedEDist φ z w) ↔ ∀ i, LipschitzWith 1 (φ i) := by
  constructor
  · intro h i x y
    rw [ENNReal.coe_one, one_mul]
    exact (h _ _).trans (gluedEDist_map_le i x y)
  · refine fun h z w => le_iInf₂ fun L hL => ?_
    induction hL with
    | nil z => rw [edist_self]
    | cons i x y _ ih =>
      refine (edist_triangle _ _ _).trans (add_le_add ?_ ih)
      simpa using h i x y

/-- When nothing is glued, `gluedEDist` is the distance of the only piece. -/
theorem gluedEDist_id (Z : Type*) [PseudoEMetricSpace Z] (z w : Z) :
    gluedEDist (fun _ : Unit => @id Z) z w = edist z w :=
  le_antisymm (gluedEDist_map_le (φ := fun _ : Unit => id) () z w)
    ((forall_edist_le_gluedEDist_iff _).2 (fun _ => LipschitzWith.id) z w)

/-- Points of two pieces that are not connected by any gluing are at infinite distance. -/
theorem gluedEDist_sigma {i j : ι} (h : i ≠ j) (x : X i) (y : X j) :
    gluedEDist (fun i (x : X i) => (⟨i, x⟩ : Σ i, X i)) ⟨i, x⟩ ⟨j, y⟩ = ⊤ := by
  refine iInf₂_eq_top.2 fun L hL => absurd ?_ h
  have key {L : ℝ≥0∞} {z w : Σ i, X i} (hL : IsChain (fun i (x : X i) => ⟨i, x⟩) L z w) :
      z.1 = w.1 := by
    induction hL with
    | nil z => rfl
    | cons i x y _ ih => exact ih
  exact key hL

section Quotient

variable {X : Type*} [PseudoEMetricSpace X] (r : Setoid X)

theorem isChain_sum {n : ℕ} (p q : Fin (n + 1) → X) (h : ∀ i : Fin n, r (q i.castSucc) (p i.succ)) :
    IsChain (fun _ : Unit => Quotient.mk r) (∑ i, edist (p i) (q i)) (Quotient.mk r (p 0))
      (Quotient.mk r (q (Fin.last n))) := by
  induction n with
  | zero =>
    rw [Fin.sum_univ_one]
    exact .single (φ := fun _ : Unit => Quotient.mk r) () _ _
  | succ n ih =>
    rw [Fin.sum_univ_succ]
    have h0 : Quotient.mk r (q 0) = Quotient.mk r (p 1) := Quotient.sound (h 0)
    refine .cons (φ := fun _ : Unit => Quotient.mk r) () (p 0) (q 0) ?_
    rw [h0]
    exact ih (fun i => p i.succ) (fun i => q i.succ) fun i => h i.succ

theorem exists_sum_eq {L : ℝ≥0∞} {z w : Quotient r}
    (h : IsChain (fun _ : Unit => Quotient.mk r) L z w) {x y : X} (hx : Quotient.mk r x = z)
    (hy : Quotient.mk r y = w) :
    ∃ (n : ℕ) (p q : Fin (n + 1) → X), p 0 = x ∧ q (Fin.last n) = y ∧
      (∀ i : Fin n, r (q i.castSucc) (p i.succ)) ∧ ∑ i, edist (p i) (q i) = L := by
  induction h generalizing x with
  | nil z =>
    refine ⟨1, ![x, y], ![x, y], rfl, rfl, fun i => ?_, by simp⟩
    obtain rfl := Subsingleton.elim i 0
    exact Quotient.exact (hx.trans hy.symm)
  | cons i a b _ ih =>
    obtain ⟨n, p, q, hp, hq, h, rfl⟩ := ih rfl hy
    refine ⟨n + 2, Fin.cons x (Fin.cons a p), Fin.cons x (Fin.cons b q), rfl, hq, ?_, ?_⟩
    · refine Fin.cases (Quotient.exact hx) (Fin.cases ?_ h)
      show r b (p 0)
      rw [hp]
    · rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
      simp

/-- For the quotient of a metric space by an equivalence relation `gluedEDist` is the quotient
semi-metric: the infimum of `d(p₀, q₀) + ⋯ + d(pₙ, qₙ)` over all sequences in which `p₀` and `qₙ`
are the given points and each `qᵢ` is equivalent to the next `pᵢ₊₁`. -/
theorem gluedEDist_quotient (x y : X) :
    gluedEDist (fun _ : Unit => Quotient.mk r) (Quotient.mk r x) (Quotient.mk r y) =
      ⨅ (n : ℕ) (p : Fin (n + 1) → X) (q : Fin (n + 1) → X) (_ : p 0 = x ∧ q (Fin.last n) = y ∧
        ∀ i : Fin n, r (q i.castSucc) (p i.succ)), ∑ i, edist (p i) (q i) := by
  refine le_antisymm ?_ (le_iInf₂ fun L hL => ?_)
  · refine le_iInf fun n => le_iInf₂ fun p q => le_iInf ?_
    rintro ⟨rfl, rfl, h⟩
    exact (isChain_sum r p q h).gluedEDist_le
  · obtain ⟨n, p, q, hp, hq, h, rfl⟩ := exists_sum_eq r hL rfl rfl
    exact iInf_le_of_le n (iInf₂_le_of_le p q (iInf_le _ ⟨hp, hq, h⟩))

end Quotient

/-- When the ends of the interval `[0, 1]` are glued together, `gluedEDist` is the distance of the
circle of length `1`. -/
theorem gluedEDist_circle (z w : UnitAddCircle) :
    gluedEDist (fun _ : Unit => fun t : unitInterval => ((t : ℝ) : UnitAddCircle)) z w =
      edist z w := by
  refine le_antisymm ?_ ((forall_edist_le_gluedEDist_iff _).2 (fun _ => ?_) z w)
  · have hrep (z : UnitAddCircle) : ∃ s : unitInterval, ((s : ℝ) : UnitAddCircle) = z := by
      have := AddCircle.coe_image_Icc_eq (1 : ℝ) 0
      rw [zero_add] at this
      obtain ⟨s, hs, rfl⟩ := this.ge (mem_univ z)
      exact ⟨⟨s, hs⟩, rfl⟩
    obtain ⟨s, rfl⟩ := hrep z
    obtain ⟨t, rfl⟩ := hrep w
    wlog hst : s ≤ t generalizing s t
    · rw [gluedEDist_comm, edist_comm]
      exact this t s (le_of_not_ge hst)
    have hst : (s : ℝ) ≤ t := hst
    obtain h | h := le_total (t - s : ℝ) (1 / 2)
    · refine (gluedEDist_map_le (φ := fun _ : Unit => fun t : unitInterval =>
        ((t : ℝ) : UnitAddCircle)) () s t).trans_eq ?_
      rw [edist_dist, edist_dist, dist_comm, dist_comm (s : UnitAddCircle), Subtype.dist_eq,
        Real.dist_eq, dist_eq_norm, ← AddCircle.coe_sub,
        (AddCircle.norm_coe_eq_abs_iff _ one_ne_zero).2]
      rwa [abs_of_nonneg (sub_nonneg.2 hst), abs_one]
    · have h01 : (((0 : unitInterval) : ℝ) : UnitAddCircle) = ((1 : unitInterval) : ℝ) := by
        rw [Icc.coe_zero, Icc.coe_one, AddCircle.coe_zero, AddCircle.coe_period]
      have hs := gluedEDist_map_le (φ := fun _ : Unit => fun t : unitInterval =>
        ((t : ℝ) : UnitAddCircle)) () s 0
      have ht := gluedEDist_map_le (φ := fun _ : Unit => fun t : unitInterval =>
        ((t : ℝ) : UnitAddCircle)) () 1 t
      refine (gluedEDist_triangle _ _ _).trans ((add_le_add hs (h01 ▸ ht)).trans_eq ?_)
      have habs : |(s : ℝ) - t + 1| = (s - 0) + (1 - t) := by
        rw [abs_of_nonneg (by linarith [s.2.1, t.2.2])]
        ring
      rw [edist_dist, edist_dist, edist_dist, dist_eq_norm (s : UnitAddCircle), ← AddCircle.coe_sub,
        ← add_zero ((s - t : ℝ) : UnitAddCircle), ← AddCircle.coe_period, ← AddCircle.coe_add,
        (AddCircle.norm_coe_eq_abs_iff _ one_ne_zero).2, habs, Subtype.dist_eq, Subtype.dist_eq,
        Real.dist_eq, Real.dist_eq, Icc.coe_zero, Icc.coe_one,
        abs_of_nonneg (sub_nonneg.2 s.2.1), abs_of_nonneg (sub_nonneg.2 t.2.2),
        ENNReal.ofReal_add (sub_nonneg.2 s.2.1) (sub_nonneg.2 t.2.2)]
      rw [habs, abs_one]
      linarith
  · refine .of_dist_le_mul fun s t => ?_
    rw [dist_eq_norm, ← AddCircle.coe_sub, NNReal.coe_one, one_mul, Subtype.dist_eq, Real.dist_eq]
    exact QuotientAddGroup.norm_mk_le_norm

end Published2.Metric.GluedSanity
