import Canon.Subfactor.Witnesses.PartialTranslation

/-!
# The factor of type II₁ of the partial translations of the unit interval

The von Neumann algebra generated, in the Gelfand–Naimark–Segal representation of the integral of
the diagonal, by the partial translations of `[0, 1)` is a factor of type II₁: a tracial
functional on the algebra that is bounded by the two-norm vanishes on the nontrivial
translations and is proportional to the length on the projections of intervals.

## Main results

* `PartialTranslation.elt`: the admissible partial translations as elements of the algebra.
* `PartialTranslation.isFactor_interval`, `PartialTranslation.isIIOneFactor_interval`.
-/

open scoped InnerProductSpace ComplexConjugate ComplexOrder
open GroupVonNeumann MeasureTheory

universe u

namespace PartialTranslation

/-- The admissible partial translation by `s` onto `[a, b)` as an element of the algebra of the
unit interval; it is zero when the triple `(a, b, s)` is not admissible. -/
noncomputable def elt (a b s : ℝ) : intervalData.{u}.alg := by
  classical exact if h : Adm 1 a b s then ⟨pt a b s, pt_mem_intervalAlg h⟩ else 0

/-- The operator of an admissible element. -/
theorem coe_elt {a b s : ℝ} (h : Adm 1 a b s) :
    ((elt.{u} a b s : intervalData.{u}.alg) : GroupL2 Line.{u} →L[ℂ] GroupL2 Line.{u})
      = pt a b s := by
  unfold elt
  rw [dif_pos h]

/-- The tracial functional of the unit interval is the integral of the diagonal. -/
theorem tr_apply (x : intervalData.{u}.alg) :
    intervalData.{u}.tr x = trOp (x : GroupL2 Line.{u} →L[ℂ] GroupL2 Line.{u}) := rfl

/-- The admissible partial translations of the unit interval form an interval system. -/
theorem isIntervalSystem_elt : IsIntervalSystem 1 elt.{u} where
  eq_zero a b s h hba := by
    refine Subtype.ext ?_
    rw [coe_elt h, pt_eq_zero hba]
    rfl
  add a b c s h hab hbc := by
    refine Subtype.ext ?_
    show (elt a b s : GroupL2 Line.{u} →L[ℂ] GroupL2 Line.{u}) + elt b c s = elt a c s
    rw [coe_elt (h.sub le_rfl hbc), coe_elt (h.sub hab le_rfl), coe_elt h, pt_add hab hbc]
  mul a b s a' b' s' h h' := by
    refine Subtype.ext ?_
    show (elt a b s : GroupL2 Line.{u} →L[ℂ] GroupL2 Line.{u}) * elt a' b' s' = _
    rw [coe_elt h, coe_elt h', coe_elt (h.mul h'), pt_mul]

/-- The product of two admissible elements. -/
theorem elt_mul {a b s a' b' s' : ℝ} (h : Adm 1 a b s) (h' : Adm 1 a' b' s') :
    elt.{u} a b s * elt a' b' s' = elt (max a (a' + s)) (min b (b' + s)) (s + s') :=
  isIntervalSystem_elt.mul a b s a' b' s' h h'

/-- The adjoint of an admissible element. -/
theorem star_elt {a b s : ℝ} (h : Adm 1 a b s) :
    star (elt.{u} a b s) = elt (a - s) (b - s) (-s) := by
  refine Subtype.ext ?_
  show star (elt a b s : GroupL2 Line.{u} →L[ℂ] GroupL2 Line.{u}) = _
  rw [coe_elt h, coe_elt h.star, star_pt]

/-- The trace of an admissible element. -/
theorem tr_elt {a b s : ℝ} (h : Adm 1 a b s) :
    intervalData.{u}.tr (elt a b s) = if s = 0 then ((max (b - a) 0 : ℝ) : ℂ) else 0 := by
  rw [tr_apply, coe_elt h, trOp_pt h]

/-- The whole unit interval is admissible. -/
theorem adm_unit : Adm 1 0 1 0 := ⟨le_rfl, le_rfl, le_rfl, by norm_num⟩

/-- The projection of the unit interval is a left unit for the admissible elements. -/
theorem unit_mul_elt {a b s : ℝ} (h : Adm 1 a b s) : elt.{u} 0 1 0 * elt a b s = elt a b s := by
  rw [elt_mul adm_unit h, add_zero, add_zero, zero_add, max_eq_right h.1, min_eq_right h.2.1]

/-- The projection of the unit interval is a right unit for the admissible elements. -/
theorem elt_mul_unit {a b s : ℝ} (h : Adm 1 a b s) : elt.{u} a b s * elt 0 1 0 = elt a b s := by
  rw [elt_mul h adm_unit, add_zero, zero_add, max_eq_left h.2.2.1, min_eq_left h.2.2.2]

/-- Induction on the elements of the algebra of the unit interval. -/
theorem alg_induction {p : intervalData.{u}.alg → Prop} (h1 : p 1)
    (hpt : ∀ a b s, Adm 1 a b s → p (elt a b s))
    (hadd : ∀ x y, p x → p y → p (x + y)) (hsmul : ∀ (c : ℂ) x, p x → p (c • x))
    (x : intervalData.{u}.alg) : p x := by
  obtain ⟨A, hA⟩ := x
  have key : ∀ (B : GroupL2 Line.{u} →L[ℂ] GroupL2 Line.{u})
      (hB : B ∈ Submodule.span ℂ (gens : Set (GroupL2 Line.{u} →L[ℂ] GroupL2 Line.{u}))),
      p ⟨B, mem_intervalAlg_iff.mpr hB⟩ := by
    intro B hB
    induction hB using Submodule.span_induction with
    | mem B hB =>
      rcases hB with rfl | ⟨a, b, s, h, rfl⟩
      · exact h1
      · have h2 := hpt a b s h
        have e : elt.{u} a b s = ⟨pt a b s, pt_mem_intervalAlg h⟩ := Subtype.ext (coe_elt h)
        rwa [e] at h2
    | zero =>
      have h2 := hsmul 0 1 h1
      rwa [zero_smul] at h2
    | add B C hB hC ihB ihC => exact hadd _ _ ihB ihC
    | smul c B hB ih => exact hsmul c _ ih
  exact key A (mem_intervalAlg_iff.mp hA)

/-- The complement of the unit interval is invisible to the tracial functional. -/
theorem tr_star_one_sub_unit :
    intervalData.{u}.tr (star (1 - elt 0 1 0) * (1 - elt 0 1 0)) = 0 := by
  have h1 : star (elt.{u} 0 1 0) = elt 0 1 0 := by
    rw [star_elt adm_unit, sub_zero, sub_zero, neg_zero]
  have h2 : elt.{u} 0 1 0 * elt 0 1 0 = elt 0 1 0 := unit_mul_elt adm_unit
  have h3 : star (1 - elt.{u} 0 1 0) * (1 - elt 0 1 0) = 1 - elt 0 1 0 := by
    rw [star_sub, star_one, h1, mul_sub, mul_one, sub_mul, one_mul, h2, sub_self, sub_zero]
  rw [h3, map_sub, intervalData.tr_one, tr_elt adm_unit, if_pos rfl]
  norm_num

/-- An element attached to an interval, with no translation, is a projection. -/
theorem star_elt_mul_self {a b : ℝ} (h : Adm 1 a b 0) :
    star (elt.{u} a b 0) * elt a b 0 = elt a b 0 := by
  rw [star_elt h, sub_zero, sub_zero, neg_zero]
  exact isIntervalSystem_elt.mul_self h

/-- **The partial translations of the unit interval generate a factor.** -/
theorem isFactor_interval : (intervalData.{u}.subAlg ⊤).IsFactorB := by
  refine TracialData.isFactor_subAlg_of_forall_functional ⊤ (fun ψ hψ hC => ?_)
  obtain ⟨C, hC⟩ := hC
  have hE : ψ (elt 0 1 0) = ψ 1 := by
    have h1 := hC (1 - elt 0 1 0) trivial
    rw [tr_star_one_sub_unit, Complex.zero_re, mul_zero] at h1
    have h2 : ψ (1 - elt 0 1 0) = 0 := by
      have h3 : ‖ψ (1 - elt 0 1 0)‖ ^ 2 = 0 := le_antisymm h1 (sq_nonneg _)
      exact norm_eq_zero.mp ((pow_eq_zero_iff two_ne_zero).mp h3)
    rw [map_sub, sub_eq_zero] at h2
    exact h2.symm
  have hfun : ∀ a b s, Adm 1 a b s → ψ (elt a b s)
      = if s = 0 then ((max (b - a) 0 / 1 : ℝ) : ℂ) * ψ (elt 0 1 0) else 0 := by
    intro a b s h
    refine isIntervalSystem_elt.functional_eq one_pos ψ
      (fun a b s a' b' s' _ _ => hψ _ trivial _ trivial) (C := C) (fun a b h hab => ?_) h
    have h1 := hC (elt a b 0) trivial
    rw [star_elt_mul_self h, tr_elt h, if_pos rfl, Complex.ofReal_re,
      max_eq_left (by linarith)] at h1
    exact h1
  intro b hb
  clear hb
  induction b using alg_induction with
  | h1 => rw [intervalData.tr_one, mul_one]
  | hpt a b s h =>
    rw [hfun a b s h, tr_elt h, hE]
    by_cases hs : s = 0
    · rw [if_pos hs, if_pos hs, div_one, mul_comm]
    · rw [if_neg hs, if_neg hs, mul_zero]
  | hadd x y hx hy => rw [map_add, map_add, hx, hy, mul_add]
  | hsmul c x hx => rw [map_smul, map_smul, hx, smul_eq_mul, smul_eq_mul, mul_left_comm]

/-- **The partial translations of the unit interval generate a factor of type II₁.** -/
theorem isIIOneFactor_interval : (intervalData.{u}.subAlg ⊤).IsIIOneFactor := by
  refine ⟨isFactor_interval, ?_, _, TracialData.isTrace_subAlg ⊤⟩
  refine TracialData.not_finiteDimensional_subAlg_of_orthogonal ⊤
    (fun n : ℕ => elt (1 / ((n : ℝ) + 2)) (1 / ((n : ℝ) + 1)) 0) (fun _ => trivial)
    (fun m n hmn => isIntervalSystem_elt.mul_eq_zero_of_ne one_pos hmn) (fun n => ?_)
  have h := adm_div one_pos n
  rw [isIntervalSystem_elt.mul_self h, tr_elt h, if_pos rfl]
  have h1 : (0 : ℝ) < 1 / ((n : ℝ) + 1) - 1 / ((n : ℝ) + 2) := by
    have h2 : 1 / ((n : ℝ) + 2) < 1 / ((n : ℝ) + 1) :=
      one_div_lt_one_div_of_lt (by positivity) (by linarith)
    linarith
  rw [max_eq_left h1.le]
  exact_mod_cast h1.ne'

end PartialTranslation
