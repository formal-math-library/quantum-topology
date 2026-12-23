/-
Tests of the open boundary intervals and of the free boundary.
-/
import Canon.Bordism.OpenClosed.Collared.Sanity
import Canon.Published3.OpenClosed.BoundaryIntervals
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Tests of open boundary intervals

* Example: the upper half of the unit circle is such an interval, and the closed lower half is its
  free boundary.
* Count: `n` intervals have `2 n` different end points, and these are free.
* Comparison: if an open-closed cobordism ends in an interval and begins with the empty curve, the
  free part left by this interval is the free boundary of the cobordism.
-/

namespace Published3.BoundaryIntervals

open Set Real

noncomputable section

section General

variable {B I : Type*} [TopologicalSpace B] (S : BoundaryIntervals B I)

/-- The intervals have twice as many end points as there are intervals. -/
theorem ncard_ends :
    {x | ∃ i, x = S.interval i 0 ∨ x = S.interval i 1}.ncard = 2 * Nat.card I := by
  let f : I × Bool → B := fun p => S.interval p.1 (if p.2 then 1 else 0)
  have hf : Function.Injective f := by
    rintro ⟨i, b⟩ ⟨j, c⟩ h
    obtain rfl := S.eq_of_interval_eq _ _ _ _ h
    have h' := (S.isEmbedding i).injective h
    cases b <;> cases c <;> simp_all
  have hs : {x | ∃ i, x = S.interval i 0 ∨ x = S.interval i 1} = range f := by
    ext x
    constructor
    · rintro ⟨i, rfl | rfl⟩
      · exact ⟨(i, false), rfl⟩
      · exact ⟨(i, true), rfl⟩
    · rintro ⟨⟨i, _ | _⟩, rfl⟩
      · exact ⟨i, Or.inl rfl⟩
      · exact ⟨i, Or.inr rfl⟩
  rw [hs, ← Nat.card_coe_set_eq, ← Nat.card_congr (Equiv.ofInjective f hf), Nat.card_prod,
    Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool, mul_comm]

/-- There are only finitely many end points. -/
theorem finite_ends : {x | ∃ i, x = S.interval i 0 ∨ x = S.interval i 1}.Finite := by
  have := S.finite
  refine ((finite_range fun i => S.interval i 0).union
    (finite_range fun i => S.interval i 1)).subset ?_
  rintro x ⟨i, rfl | rfl⟩
  · exact Or.inl ⟨i, rfl⟩
  · exact Or.inr ⟨i, rfl⟩

/-- A point of an interval is free exactly if it is an end point. -/
theorem interval_mem_free_iff (i : I) (t : unitInterval) :
    S.interval i t ∈ S.free ↔ t = 0 ∨ t = 1 := by
  constructor
  · intro h
    by_contra! ht
    refine h (mem_iUnion.2 ⟨i, t, ⟨?_, ?_⟩, rfl⟩)
    · exact lt_of_le_of_ne unitInterval.nonneg' ht.1.symm
    · exact lt_of_le_of_ne unitInterval.le_one' ht.2
  · intro ht h
    obtain ⟨j, s, hs, h⟩ := mem_iUnion.1 h
    obtain rfl := S.eq_of_interval_eq _ _ _ _ h
    rw [(S.isEmbedding j).injective h] at hs
    rcases ht with rfl | rfl
    · exact hs.1.false
    · exact hs.2.false

end General

section HalfCircle

/-- The upper half of the unit circle, as a boundary interval. -/
def halfCircle : BoundaryIntervals Circle Unit where
  finite := inferInstance
  interval _ t := Circle.exp (π * t)
  isEmbedding _ := by
    refine (Continuous.isClosedEmbedding (by fun_prop) fun s t h => ?_).isEmbedding
    have hs := Circle.arg_exp (x := π * s) (by nlinarith [pi_pos, s.2.1])
      (by nlinarith [pi_pos, s.2.2])
    have ht := Circle.arg_exp (x := π * t) (by nlinarith [pi_pos, t.2.1])
      (by nlinarith [pi_pos, t.2.2])
    rw [show Circle.exp (π * s) = Circle.exp (π * t) from h, ht] at hs
    exact Subtype.ext (mul_left_cancel₀ pi_ne_zero hs.symm)
  eq_of_interval_eq _ _ _ _ _ := rfl

/-- The free boundary left by the upper half circle is the closed lower half circle. -/
theorem free_halfCircle : halfCircle.free = {z : Circle | (z : ℂ).im ≤ 0} := by
  ext z
  rw [← compl_compl {z : Circle | (z : ℂ).im ≤ 0}, free, mem_compl_iff, mem_compl_iff]
  refine not_congr ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨_, t, ht, rfl⟩ := mem_iUnion.1 h
    have ht0 : (0 : ℝ) < t := ht.1
    have ht1 : (t : ℝ) < 1 := ht.2
    have := sin_pos_of_pos_of_lt_pi (mul_pos pi_pos ht0) (by nlinarith [pi_pos])
    change ¬ ((Circle.exp (π * t) : Circle) : ℂ).im ≤ 0
    rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im]
    exact this.not_ge
  · have h' : 0 < (z : ℂ).im := not_le.1 h
    have h0 : 0 < Complex.arg z := by
      refine lt_of_le_of_ne (Complex.arg_nonneg_iff.2 h'.le) fun h0 => ?_
      exact h'.ne (Complex.arg_eq_zero_iff.1 h0.symm).2.symm
    have h1 : Complex.arg z < π := by
      refine lt_of_le_of_ne (Complex.arg_le_pi _) fun h1 => ?_
      exact h'.ne (Complex.arg_eq_pi_iff.1 h1).2.symm
    refine mem_iUnion.2 ⟨(), ⟨Complex.arg z / π, by positivity, (div_le_one pi_pos).2 h1.le⟩,
      ⟨Subtype.mk_lt_mk.2 (by positivity), Subtype.mk_lt_mk.2 ((div_lt_one pi_pos).2 h1)⟩, ?_⟩
    change Circle.exp (π * (Complex.arg z / π)) = z
    rw [mul_div_cancel₀ _ pi_ne_zero, Circle.exp_arg]

end HalfCircle

section Cobordism

open Manifold OpenClosedBordism OpenClosedBordism.CollaredSanity
open scoped Manifold

variable (W : OpenClosedBordism CompactOrientedCurve.empty CompactOrientedCurve.interval)

/-- The embedding of the outgoing end is continuous. -/
theorem continuous_outEnd : Continuous W.outEnd := by
  have h : W.outEnd = fun y => W.outCollar (halfLineMk 0, y) :=
    funext fun y => (W.outCollar_zero y).symm
  rw [h]
  exact W.isLocalDiffeomorph_outCollar.contMDiff.continuous.comp (by fun_prop)

/-- The outgoing interval of a cobordism from the empty curve to the interval, as an interval in
the boundary. -/
def ofCobordism : BoundaryIntervals (quarterPlane.boundary W.carrier) Unit where
  finite := inferInstance
  interval _ t := ⟨W.outEnd t, outEnd_mem_boundary W t⟩
  isEmbedding _ :=
    have h : Continuous fun t : unitInterval => W.outEnd t := continuous_outEnd W
    ((h.subtype_mk fun t => outEnd_mem_boundary W t).isClosedEmbedding fun _ _ h =>
      injective_outEnd W (Subtype.ext_iff.1 h)).isEmbedding
  eq_of_interval_eq _ _ _ _ _ := rfl

/-- The free part left by the outgoing interval is the free boundary of the cobordism. -/
theorem mem_free_ofCobordism_iff (w : quarterPlane.boundary W.carrier) :
    w ∈ (ofCobordism W).free ↔ (w : W.carrier) ∈ W.freeBoundary := by
  by_cases h : ∃ t : unitInterval, W.outEnd t = w
  · obtain ⟨t, ht⟩ := h
    obtain rfl : (ofCobordism W).interval () t = w := Subtype.ext ht
    rw [interval_mem_free_iff]
    have hb : (t = 0 ∨ t = 1) ↔ t ∈ (𝓡∂ 1).boundary (Icc (0 : ℝ) 1) := by
      rw [boundary_Icc]
      rfl
    rw [hb]
    refine ⟨fun h => outEnd_mem_freeBoundary W h, fun h => ?_⟩
    by_contra ht'
    rw [← mem_compl_iff, ModelWithCorners.compl_boundary] at ht'
    exact outEnd_notMem_freeBoundary W ht' h
  · refine iff_of_true (fun hw => ?_) ⟨w.2, ?_⟩
    · obtain ⟨_, t, _, ht⟩ := mem_iUnion.1 hw
      exact h ⟨t, congrArg Subtype.val ht⟩
    · rintro (⟨x, -, -⟩ | ⟨t, -, ht⟩)
      · exact isEmptyElim x
      · exact h ⟨t, ht⟩

end Cobordism

end

end Published3.BoundaryIntervals
