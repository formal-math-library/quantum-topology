import Canon.Subfactor.Witnesses.IntervalFactor
import Canon.Subfactor.Witnesses.InfiniteIndex

/-!
# Subfactors of every real index at least `4`

For `0 < t < 1`, the partial translations of `[0, t)`, each added to its copy in `[t, 1)`
under the affine map of `[0, t)` onto `[t, 1)`, generate a subfactor of the factor of the partial
translations of `[0, 1)` with index `1 / t + 1 / (1 - t)`: a quasi-basis is given by the
translations of the pieces `[j w, (j + 1) w)` of the unit interval to the beginning of `[0, t)`
and of `[t, 1)`, where `w` is the length of the shorter of these two intervals. These indices
exhaust the real numbers `r ≥ 4`.

## Main results

* `PartialTranslation.subalgN`: the subalgebra; `PartialTranslation.isIIOneFactor_subalgN`.
* `PartialTranslation.jonesIndex_subalgN`: the index `1 / t + 1 / (1 - t)`;
  `PartialTranslation.jonesIndex_subalgN_one_third`: the value `9 / 2` at `t = 1 / 3`.
* `PartialTranslation.exists_isIIOneFactor_jonesIndex_eq_ofReal`: an inclusion of factors of
  type II₁ of index `r`, for every real `r ≥ 4`, in every universe.
* `PartialTranslation.exists_isIIOneFactor_jonesIndex_eq`: the same for every `r` in `[4, ∞]`,
  the infinite index coming from `GroupVonNeumann.exists_isIIOneFactor_jonesIndex_eq_top`.
-/

open scoped InnerProductSpace ComplexConjugate ComplexOrder
open GroupVonNeumann MeasureTheory

universe u

namespace PartialTranslation

/-- The ratio `(1 - t) / t` of the lengths of `[t, 1)` and `[0, t)`. -/
noncomputable def ratio (t : ℝ) : ℝ := (1 - t) / t

/-- The ratio is positive for `0 < t < 1`. -/
theorem ratio_pos {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) : 0 < ratio t :=
  div_pos (by linarith) ht0

/-- The interval `[0, t)` is carried onto `[t, 1)` by `x ↦ t + ratio t * x`. -/
theorem ratio_mul_self {t : ℝ} (ht0 : 0 < t) : ratio t * t = 1 - t := by
  unfold ratio
  field_simp

/-- The copy in `[t, 1)` of a triple admissible for `[0, t)` is admissible for `[0, 1)`. -/
theorem Adm.up {t a b s : ℝ} (ht0 : 0 < t) (ht1 : t < 1) (h : Adm t a b s) :
    Adm 1 (t + ratio t * a) (t + ratio t * b) (ratio t * s) := by
  have hc := (ratio_pos ht0 ht1).le
  have hct := ratio_mul_self ht0
  obtain ⟨h1, h2, h3, h4⟩ := h
  have e1 := mul_nonneg hc h1
  have e2 := mul_le_mul_of_nonneg_left h2 hc
  have e3 := mul_le_mul_of_nonneg_left h3 hc
  have e4 := mul_le_mul_of_nonneg_left h4 hc
  rw [mul_add] at e4
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- The copy in `[t, 1)` of the partial translation by `s` onto `[a, b)` in `[0, t)`. -/
noncomputable def eltUp (t a b s : ℝ) : intervalData.{u}.alg :=
  elt (t + ratio t * a) (t + ratio t * b) (ratio t * s)

/-- The partial translation by `s` onto `[a, b)` in `[0, t)` together with its copy in
`[t, 1)`. -/
noncomputable def eltN (t a b s : ℝ) : intervalData.{u}.alg :=
  elt a b s + eltUp t a b s

section Sub

variable {t : ℝ}

/-- The product of two copies in `[t, 1)`. -/
theorem eltUp_mul_eltUp (ht0 : 0 < t) (ht1 : t < 1) {a b s a' b' s' : ℝ} (h : Adm t a b s)
    (h' : Adm t a' b' s') :
    eltUp.{u} t a b s * eltUp t a' b' s' = eltUp t (max a (a' + s)) (min b (b' + s)) (s + s') := by
  have hc := (ratio_pos ht0 ht1).le
  unfold eltUp
  rw [elt_mul (h.up ht0 ht1) (h'.up ht0 ht1)]
  have e1 : max (t + ratio t * a) (t + ratio t * a' + ratio t * s)
      = t + ratio t * max a (a' + s) := by
    rw [mul_max_of_nonneg _ _ hc, ← max_add_add_left, mul_add, ← add_assoc]
  have e2 : min (t + ratio t * b) (t + ratio t * b' + ratio t * s)
      = t + ratio t * min b (b' + s) := by
    rw [mul_min_of_nonneg _ _ hc, ← min_add_add_left, mul_add, ← add_assoc]
  rw [e1, e2, ← mul_add]

/-- An element of `[0, t)` times a copy in `[t, 1)` vanishes. -/
theorem elt_mul_eltUp (ht0 : 0 < t) (ht1 : t < 1) {a b s a' b' s' : ℝ} (h : Adm t a b s)
    (h' : Adm t a' b' s') : elt.{u} a b s * eltUp t a' b' s' = 0 := by
  have hc := (ratio_pos ht0 ht1).le
  unfold eltUp
  rw [elt_mul (h.of_le ht1.le) (h'.up ht0 ht1)]
  refine isIntervalSystem_elt.eq_zero _ _ _ ((h.of_le ht1.le).mul (h'.up ht0 ht1)) ?_
  have e1 := mul_nonneg hc h'.1
  exact (min_le_left _ _).trans (le_trans (by linarith [h.2.2.2]) (le_max_right _ _))

/-- A copy in `[t, 1)` times an element of `[0, t)` vanishes. -/
theorem eltUp_mul_elt (ht0 : 0 < t) (ht1 : t < 1) {a b s a' b' s' : ℝ} (h : Adm t a b s)
    (h' : Adm t a' b' s') : eltUp.{u} t a b s * elt a' b' s' = 0 := by
  have hc := (ratio_pos ht0 ht1).le
  unfold eltUp
  rw [elt_mul (h.up ht0 ht1) (h'.of_le ht1.le)]
  refine isIntervalSystem_elt.eq_zero _ _ _ ((h.up ht0 ht1).mul (h'.of_le ht1.le)) ?_
  have e1 := mul_le_mul_of_nonneg_left h.2.2.1 hc
  exact (min_le_right _ _).trans (le_trans (by linarith [h'.2.1]) (le_max_left _ _))

/-- The partial translations of `[0, t)` with their copies in `[t, 1)` form an interval
system. -/
theorem isIntervalSystem_eltN (ht0 : 0 < t) (ht1 : t < 1) : IsIntervalSystem t (eltN.{u} t) where
  eq_zero a b s h hba := by
    have hc := (ratio_pos ht0 ht1).le
    unfold eltN eltUp
    rw [isIntervalSystem_elt.eq_zero _ _ _ (h.of_le ht1.le) hba,
      isIntervalSystem_elt.eq_zero _ _ _ (h.up ht0 ht1)
        (by linarith [mul_le_mul_of_nonneg_left hba hc]), add_zero]
  add a b c s h hab hbc := by
    have hc := (ratio_pos ht0 ht1).le
    unfold eltN eltUp
    rw [← isIntervalSystem_elt.add a b c s (h.of_le ht1.le) hab hbc,
      ← isIntervalSystem_elt.add (t + ratio t * a) (t + ratio t * b) (t + ratio t * c)
        (ratio t * s) (h.up ht0 ht1) (by linarith [mul_le_mul_of_nonneg_left hab hc])
        (by linarith [mul_le_mul_of_nonneg_left hbc hc])]
    abel
  mul a b s a' b' s' h h' := by
    unfold eltN
    rw [add_mul, mul_add, mul_add, elt_mul (h.of_le ht1.le) (h'.of_le ht1.le),
      elt_mul_eltUp ht0 ht1 h h', eltUp_mul_elt ht0 ht1 h h', eltUp_mul_eltUp ht0 ht1 h h',
      add_zero, zero_add]

/-- The trace of a copy in `[t, 1)`. -/
theorem tr_eltUp (ht0 : 0 < t) (ht1 : t < 1) {a b s : ℝ} (h : Adm t a b s) :
    intervalData.{u}.tr (eltUp t a b s) = (ratio t : ℂ) * intervalData.{u}.tr (elt a b s) := by
  have hc := ratio_pos ht0 ht1
  unfold eltUp
  rw [tr_elt (h.up ht0 ht1), tr_elt (h.of_le ht1.le)]
  by_cases hs : s = 0
  · rw [if_pos hs, if_pos (by rw [hs, mul_zero])]
    have e1 : t + ratio t * b - (t + ratio t * a) = ratio t * (b - a) := by ring
    rw [e1, ← Complex.ofReal_mul, mul_max_of_nonneg _ _ hc.le, mul_zero]
  · rw [if_neg hs, if_neg (mul_ne_zero hc.ne' hs), mul_zero]

/-- The trace of an element of the subalgebra. -/
theorem tr_eltN (ht0 : 0 < t) (ht1 : t < 1) {a b s : ℝ} (h : Adm t a b s) :
    intervalData.{u}.tr (eltN t a b s) = ((t⁻¹ : ℝ) : ℂ) * intervalData.{u}.tr (elt a b s) := by
  unfold eltN
  rw [map_add, tr_eltUp ht0 ht1 h]
  have e1 : ((t⁻¹ : ℝ) : ℂ) = 1 + (ratio t : ℂ) := by
    have e2 : t⁻¹ = 1 + ratio t := by
      unfold ratio
      field_simp
      ring
    rw [e2]
    push_cast
    ring
  rw [e1]
  ring

/-- The adjoint of an element of the subalgebra. -/
theorem star_eltN (ht0 : 0 < t) (ht1 : t < 1) {a b s : ℝ} (h : Adm t a b s) :
    star (eltN.{u} t a b s) = eltN t (a - s) (b - s) (-s) := by
  unfold eltN eltUp
  rw [star_add, star_elt (h.of_le ht1.le), star_elt (h.up ht0 ht1)]
  have e1 : t + ratio t * a - ratio t * s = t + ratio t * (a - s) := by ring
  have e2 : t + ratio t * b - ratio t * s = t + ratio t * (b - s) := by ring
  have e3 : -(ratio t * s) = ratio t * -s := by ring
  rw [e1, e2, e3]

/-- The element of the subalgebra attached to the whole interval `[0, t)` is the projection of
the unit interval. -/
theorem eltN_whole (ht0 : 0 < t) (ht1 : t < 1) : eltN.{u} t 0 t 0 = elt 0 1 0 := by
  unfold eltN eltUp
  rw [mul_zero, add_zero, ratio_mul_self ht0, add_sub_cancel]
  exact isIntervalSystem_elt.add 0 t 1 0 adm_unit ht0.le ht1.le

/-- The monoid of the partial translations of `[0, t)` with their copies in `[t, 1)`, together
with the identity. -/
def gensN (t : ℝ) (ht0 : 0 < t) (ht1 : t < 1) : Submonoid intervalData.{u}.alg where
  carrier := {x | x = 1 ∨ ∃ a b s, Adm t a b s ∧ x = eltN t a b s}
  one_mem' := Or.inl rfl
  mul_mem' := by
    rintro x y (rfl | ⟨a, b, s, h, rfl⟩) (rfl | ⟨a', b', s', h', rfl⟩)
    · exact Or.inl (one_mul 1)
    · exact Or.inr ⟨a', b', s', h', one_mul _⟩
    · exact Or.inr ⟨a, b, s, h, mul_one _⟩
    · exact Or.inr ⟨_, _, _, h.mul h', (isIntervalSystem_eltN ht0 ht1).mul _ _ _ _ _ _ h h'⟩

/-- The subalgebra of the partial translations of `[0, t)` with their copies in `[t, 1)`. -/
noncomputable def subalgN (t : ℝ) (ht0 : 0 < t) (ht1 : t < 1) :
    StarSubalgebra ℂ intervalData.{u}.alg :=
  StarAlgebra.adjoin ℂ (gensN.{u} t ht0 ht1 : Set intervalData.{u}.alg)

/-- The subalgebra is the linear span of its generators. -/
theorem mem_subalgN_iff (ht0 : 0 < t) (ht1 : t < 1) {x : intervalData.{u}.alg} :
    x ∈ subalgN t ht0 ht1 ↔
      x ∈ Submodule.span ℂ (gensN.{u} t ht0 ht1 : Set intervalData.{u}.alg) := by
  refine mem_adjoin_iff_mem_span (gensN t ht0 ht1) (fun y hy => ?_) x
  rcases hy with rfl | ⟨a, b, s, h, rfl⟩
  · exact Or.inl (star_one _)
  · exact Or.inr ⟨_, _, _, h.star, star_eltN ht0 ht1 h⟩

/-- The generators lie in the subalgebra. -/
theorem eltN_mem_subalgN (ht0 : 0 < t) (ht1 : t < 1) {a b s : ℝ} (h : Adm t a b s) :
    eltN.{u} t a b s ∈ subalgN t ht0 ht1 :=
  StarAlgebra.subset_adjoin ℂ _ (Or.inr ⟨a, b, s, h, rfl⟩)

/-- Induction on the elements of the subalgebra. -/
theorem subalgN_induction (ht0 : 0 < t) (ht1 : t < 1) {p : intervalData.{u}.alg → Prop}
    (h1 : p 1) (hn : ∀ a b s, Adm t a b s → p (eltN t a b s))
    (hadd : ∀ x y, p x → p y → p (x + y)) (hsmul : ∀ (c : ℂ) x, p x → p (c • x))
    {x : intervalData.{u}.alg} (hx : x ∈ subalgN t ht0 ht1) : p x := by
  rw [mem_subalgN_iff] at hx
  induction hx using Submodule.span_induction with
  | mem y hy =>
    rcases hy with rfl | ⟨a, b, s, h, rfl⟩
    · exact h1
    · exact hn a b s h
  | zero =>
    have h2 := hsmul 0 1 h1
    rwa [zero_smul] at h2
  | add y z _ _ ihy ihz => exact hadd _ _ ihy ihz
  | smul c y _ ih => exact hsmul c _ ih

/-- An element of the subalgebra attached to an interval, with no translation, is a
projection. -/
theorem star_eltN_mul_self (ht0 : 0 < t) (ht1 : t < 1) {a b : ℝ} (h : Adm t a b 0) :
    star (eltN.{u} t a b 0) * eltN t a b 0 = eltN t a b 0 := by
  rw [star_eltN ht0 ht1 h, sub_zero, sub_zero, neg_zero]
  exact (isIntervalSystem_eltN ht0 ht1).mul_self h

/-- **The subalgebra generates a factor.** -/
theorem isFactor_subalgN (ht0 : 0 < t) (ht1 : t < 1) :
    (intervalData.{u}.subAlg (subalgN t ht0 ht1)).IsFactorB := by
  refine TracialData.isFactor_subAlg_of_forall_functional _ (fun ψ hψ hC => ?_)
  obtain ⟨C, hC⟩ := hC
  have hunit : elt.{u} 0 1 0 ∈ subalgN t ht0 ht1 := by
    rw [← eltN_whole ht0 ht1]
    exact eltN_mem_subalgN ht0 ht1 (adm_whole t)
  have hE : ψ (elt 0 1 0) = ψ 1 := by
    have h1 := hC (1 - elt 0 1 0) (sub_mem (one_mem _) hunit)
    rw [tr_star_one_sub_unit, Complex.zero_re, mul_zero] at h1
    have h2 : ψ (1 - elt 0 1 0) = 0 := by
      have h3 : ‖ψ (1 - elt 0 1 0)‖ ^ 2 = 0 := le_antisymm h1 (sq_nonneg _)
      exact norm_eq_zero.mp ((pow_eq_zero_iff two_ne_zero).mp h3)
    rw [map_sub, sub_eq_zero] at h2
    exact h2.symm
  have hfun : ∀ a b s, Adm t a b s → ψ (eltN t a b s)
      = if s = 0 then ((max (b - a) 0 / t : ℝ) : ℂ) * ψ (eltN t 0 t 0) else 0 := by
    intro a b s h
    refine (isIntervalSystem_eltN ht0 ht1).functional_eq ht0 ψ
      (fun a b s a' b' s' h h' => hψ _ (eltN_mem_subalgN ht0 ht1 h) _
        (eltN_mem_subalgN ht0 ht1 h')) (C := C * t⁻¹) (fun a b h hab => ?_) h
    have h1 := hC (eltN t a b 0) (eltN_mem_subalgN ht0 ht1 h)
    rw [star_eltN_mul_self ht0 ht1 h, tr_eltN ht0 ht1 h, tr_elt (h.of_le ht1.le), if_pos rfl,
      ← Complex.ofReal_mul, Complex.ofReal_re, max_eq_left (by linarith)] at h1
    rw [mul_assoc]
    exact h1
  intro b hb
  refine subalgN_induction ht0 ht1 (p := fun b => ψ b = ψ 1 * intervalData.tr b)
    ?_ ?_ ?_ ?_ hb
  · rw [intervalData.tr_one, mul_one]
  · intro a b s h
    rw [hfun a b s h, tr_eltN ht0 ht1 h, tr_elt (h.of_le ht1.le), eltN_whole ht0 ht1, hE]
    by_cases hs : s = 0
    · rw [if_pos hs, if_pos hs, ← Complex.ofReal_mul, mul_comm (ψ 1), div_eq_inv_mul]
    · rw [if_neg hs, if_neg hs, mul_zero, mul_zero]
  · intro x y hx hy
    rw [map_add, map_add, hx, hy, mul_add]
  · intro c x hx
    rw [map_smul, map_smul, hx, smul_eq_mul, smul_eq_mul, mul_left_comm]

/-- The trace of an element of the subalgebra, in terms of its copy in `[t, 1)`. -/
theorem tr_eltN_up (ht0 : 0 < t) (ht1 : t < 1) {a b s : ℝ} (h : Adm t a b s) :
    intervalData.{u}.tr (eltN t a b s)
      = (((1 - t)⁻¹ : ℝ) : ℂ) * intervalData.{u}.tr (eltUp t a b s) := by
  unfold eltN
  rw [map_add, tr_eltUp ht0 ht1 h, ← mul_assoc, ← Complex.ofReal_mul]
  have e1 : (1 - t)⁻¹ * ratio t = 1 + ratio t := by
    have h1 : (1 - t) ≠ 0 := by linarith
    unfold ratio
    field_simp
    ring
  rw [e1]
  push_cast
  ring

/-- The projection of `[t, 1)` is the copy of the whole interval `[0, t)`. -/
theorem eltUp_whole (ht0 : 0 < t) : eltUp.{u} t 0 t 0 = elt t 1 0 := by
  unfold eltUp
  rw [mul_zero, add_zero, ratio_mul_self ht0, add_sub_cancel]

/-- The projection of `[t, 1)` is admissible. -/
theorem adm_upper (ht0 : 0 < t) : Adm 1 t 1 0 := ⟨ht0.le, le_rfl, ht0.le, by linarith⟩

/-- The compression to `[0, t)` of a product of two admissible elements, the second with its
domain in `[0, t)`, is an admissible element of `[0, t)`. -/
theorem exists_adm_lower (ht1 : t < 1) {α β σ a' b' s' : ℝ} (ha : Adm 1 α β σ)
    (hw : Adm 1 a' b' s') (hdom : b' ≤ t + s') :
    ∃ A B S, Adm t A B S ∧ elt.{u} 0 t 0 * elt α β σ * elt a' b' s' = elt A B S := by
  have hP : Adm 1 0 t 0 := (adm_whole t).of_le ht1.le
  refine ⟨_, _, _, ?_, by rw [elt_mul hP ha, elt_mul (hP.mul ha) hw]⟩
  exact ⟨le_max_of_le_left (le_max_left _ _), min_le_of_left_le (min_le_left _ _),
    le_max_of_le_right (by linarith [hw.2.2.1]), min_le_of_right_le (by linarith)⟩

/-- The compression to `[t, 1)` of a product of two admissible elements, the second with its
domain in `[t, 1)`, is the copy of an admissible element of `[0, t)`. -/
theorem exists_adm_upper (ht0 : 0 < t) (ht1 : t < 1) {α β σ a' b' s' : ℝ} (ha : Adm 1 α β σ)
    (hw : Adm 1 a' b' s') (hdom : t + s' ≤ a') :
    ∃ A B S, Adm t A B S ∧ elt.{u} t 1 0 * elt α β σ * elt a' b' s' = eltUp t A B S := by
  have hc := ratio_pos ht0 ht1
  have hct := ratio_mul_self ht0
  have hQ := adm_upper ht0
  have h1 : elt.{u} t 1 0 * elt α β σ * elt a' b' s'
      = elt (max (max t (α + 0)) (a' + (0 + σ))) (min (min 1 (β + 0)) (b' + (0 + σ)))
        (0 + σ + s') := by
    rw [elt_mul hQ ha, elt_mul (hQ.mul ha) hw]
  obtain ⟨A, hA⟩ : ∃ A, A = max (max t (α + 0)) (a' + (0 + σ)) := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = min (min 1 (β + 0)) (b' + (0 + σ)) := ⟨_, rfl⟩
  obtain ⟨S, hS⟩ : ∃ S, S = 0 + σ + s' := ⟨_, rfl⟩
  rw [← hA, ← hB, ← hS] at h1
  have hA1 : t ≤ A := by rw [hA]; exact le_max_of_le_left (le_max_left _ _)
  have hA2 : a' + (0 + σ) ≤ A := by rw [hA]; exact le_max_right _ _
  have hB1 : B ≤ 1 := by rw [hB]; exact min_le_of_left_le (min_le_left _ _)
  have hB2 : B ≤ b' + (0 + σ) := by rw [hB]; exact min_le_right _ _
  refine ⟨(A - t) / ratio t, (B - t) / ratio t, S / ratio t, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · exact div_nonneg (by linarith) hc.le
  · rw [div_le_iff₀ hc, mul_comm, hct]
    linarith
  · exact div_le_div_of_nonneg_right (by rw [hS]; linarith) hc.le
  · rw [div_le_iff₀ hc, add_mul, mul_comm t, hct, div_mul_cancel₀ _ hc.ne']
    rw [hS]
    linarith [hw.2.2.2]
  · unfold eltUp
    rw [h1, mul_div_cancel₀ _ hc.ne', mul_div_cancel₀ _ hc.ne', mul_div_cancel₀ _ hc.ne',
      add_sub_cancel, add_sub_cancel]

/-- **Coefficients in the subalgebra, lower part.** For admissible elements `x` and `w`, the
second with its domain in `[0, t)`, there is an element of the subalgebra with the traces of
`t⁻¹ x w` against the subalgebra, acting on the elements supported in `[0, t)` as the compression
of `x w` to `[0, t)`. -/
theorem exists_lower (ht0 : 0 < t) (ht1 : t < 1) {α β σ a' b' s' : ℝ} (ha : Adm 1 α β σ)
    (hw : Adm 1 a' b' s') (hdom : b' ≤ t + s') :
    ∃ x ∈ subalgN.{u} t ht0 ht1,
      (∀ b ∈ subalgN.{u} t ht0 ht1, intervalData.{u}.tr (x * b)
        = ((t⁻¹ : ℝ) : ℂ) * intervalData.{u}.tr (elt α β σ * elt a' b' s' * b)) ∧
      ∀ v : intervalData.{u}.alg, elt 0 t 0 * v = v →
        x * v = elt 0 t 0 * elt α β σ * elt a' b' s' * v := by
  have hP : Adm 1 0 t 0 := (adm_whole t).of_le ht1.le
  obtain ⟨A, B, S, hX, hX1⟩ := exists_adm_lower.{u} ht1 ha hw hdom
  have hwP : elt.{u} a' b' s' * elt 0 t 0 = elt a' b' s' := by
    rw [elt_mul hw hP, zero_add, add_zero, max_eq_left hw.2.2.1, min_eq_left hdom]
  refine ⟨eltN t A B S, eltN_mem_subalgN ht0 ht1 hX, ?_, ?_⟩
  · intro b hb
    refine subalgN_induction ht0 ht1 (p := fun b => intervalData.{u}.tr (eltN t A B S * b)
      = ((t⁻¹ : ℝ) : ℂ) * intervalData.{u}.tr (elt α β σ * elt a' b' s' * b)) ?_ ?_ ?_ ?_ hb
    · rw [mul_one, mul_one, tr_eltN ht0 ht1 hX, ← hX1, mul_assoc, intervalData.tr_mul_comm,
        mul_assoc, hwP]
    · intro a'' b'' s'' hY
      have hYP : elt.{u} a'' b'' s'' * elt 0 t 0 = elt a'' b'' s'' := by
        rw [elt_mul (hY.of_le ht1.le) hP, zero_add, add_zero, max_eq_left hY.2.2.1,
          min_eq_left hY.2.2.2]
      have hwUp : elt.{u} a' b' s' * eltUp t a'' b'' s'' = 0 := by
        rw [← hwP, mul_assoc, elt_mul_eltUp ht0 ht1 (adm_whole t) hY, mul_zero]
      rw [(isIntervalSystem_eltN ht0 ht1).mul _ _ _ _ _ _ hX hY, tr_eltN ht0 ht1 (hX.mul hY),
        ← elt_mul (hX.of_le ht1.le) (hY.of_le ht1.le), ← hX1]
      congr 1
      have e1 : elt.{u} 0 t 0 * elt α β σ * elt a' b' s' * elt a'' b'' s''
          = elt 0 t 0 * (elt α β σ * elt a' b' s' * elt a'' b'' s'') := by
        simp only [mul_assoc]
      rw [e1, intervalData.tr_mul_comm, mul_assoc, mul_assoc, hYP]
      unfold eltN
      rw [mul_add, mul_assoc (elt α β σ) (elt a' b' s') (eltUp t a'' b'' s''), hwUp, mul_zero,
        add_zero, mul_assoc]
    · intro x y hx hy
      rw [mul_add, mul_add, map_add, map_add, hx, hy, mul_add]
    · intro c x hx
      rw [mul_smul_comm, mul_smul_comm, map_smul, map_smul, hx, smul_eq_mul, smul_eq_mul,
        mul_left_comm]
  · intro v hv
    have h1 : eltUp.{u} t A B S * v = 0 := by
      rw [← hv, ← mul_assoc, eltUp_mul_elt ht0 ht1 hX (adm_whole t), zero_mul]
    unfold eltN
    rw [add_mul, h1, add_zero, hX1]

/-- **Coefficients in the subalgebra, upper part.** For admissible elements `x` and `w`, the
second with its domain in `[t, 1)`, there is an element of the subalgebra with the traces of
`(1 - t)⁻¹ x w` against the subalgebra, acting on the elements supported in `[t, 1)` as the
compression of `x w` to `[t, 1)`. -/
theorem exists_upper (ht0 : 0 < t) (ht1 : t < 1) {α β σ a' b' s' : ℝ} (ha : Adm 1 α β σ)
    (hw : Adm 1 a' b' s') (hdom : t + s' ≤ a') :
    ∃ x ∈ subalgN.{u} t ht0 ht1,
      (∀ b ∈ subalgN.{u} t ht0 ht1, intervalData.{u}.tr (x * b)
        = (((1 - t)⁻¹ : ℝ) : ℂ) * intervalData.{u}.tr (elt α β σ * elt a' b' s' * b)) ∧
      ∀ v : intervalData.{u}.alg, elt t 1 0 * v = v →
        x * v = elt t 1 0 * elt α β σ * elt a' b' s' * v := by
  have hQ := adm_upper ht0
  obtain ⟨A, B, S, hX, hX1⟩ := exists_adm_upper.{u} ht0 ht1 ha hw hdom
  have hwQ : elt.{u} a' b' s' * elt t 1 0 = elt a' b' s' := by
    rw [elt_mul hw hQ, add_zero, max_eq_left hdom, min_eq_left hw.2.2.2]
  refine ⟨eltN t A B S, eltN_mem_subalgN ht0 ht1 hX, ?_, ?_⟩
  · intro b hb
    refine subalgN_induction ht0 ht1 (p := fun b => intervalData.{u}.tr (eltN t A B S * b)
      = (((1 - t)⁻¹ : ℝ) : ℂ) * intervalData.{u}.tr (elt α β σ * elt a' b' s' * b))
      ?_ ?_ ?_ ?_ hb
    · rw [mul_one, mul_one, tr_eltN_up ht0 ht1 hX, ← hX1, mul_assoc, intervalData.tr_mul_comm,
        mul_assoc, hwQ]
    · intro a'' b'' s'' hY
      have hYQ : eltUp.{u} t a'' b'' s'' * elt t 1 0 = eltUp t a'' b'' s'' := by
        rw [← eltUp_whole ht0, eltUp_mul_eltUp ht0 ht1 hY (adm_whole t), zero_add, add_zero,
          max_eq_left hY.2.2.1, min_eq_left hY.2.2.2]
      have hwLo : elt.{u} a' b' s' * elt a'' b'' s'' = 0 := by
        rw [← hwQ, mul_assoc, ← eltUp_whole ht0, eltUp_mul_elt ht0 ht1 (adm_whole t) hY,
          mul_zero]
      rw [(isIntervalSystem_eltN ht0 ht1).mul _ _ _ _ _ _ hX hY,
        tr_eltN_up ht0 ht1 (hX.mul hY), ← eltUp_mul_eltUp ht0 ht1 hX hY, ← hX1]
      congr 1
      have e1 : elt.{u} t 1 0 * elt α β σ * elt a' b' s' * eltUp t a'' b'' s''
          = elt t 1 0 * (elt α β σ * elt a' b' s' * eltUp t a'' b'' s'') := by
        simp only [mul_assoc]
      rw [e1, intervalData.tr_mul_comm, mul_assoc, mul_assoc, hYQ]
      unfold eltN
      rw [mul_add, mul_assoc (elt α β σ) (elt a' b' s') (elt a'' b'' s''), hwLo, mul_zero,
        zero_add, mul_assoc]
    · intro x y hx hy
      rw [mul_add, mul_add, map_add, map_add, hx, hy, mul_add]
    · intro c x hx
      rw [mul_smul_comm, mul_smul_comm, map_smul, map_smul, hx, smul_eq_mul, smul_eq_mul,
        mul_left_comm]
  · intro v hv
    have h1 : elt.{u} A B S * v = 0 := by
      rw [← hv, ← mul_assoc, ← eltUp_whole ht0, elt_mul_eltUp ht0 ht1 hX (adm_whole t), zero_mul]
    unfold eltN
    rw [add_mul, h1, zero_add, hX1]

/-- The break points `min (j t) 1` of the unit interval. -/
noncomputable def bp (t : ℝ) (j : ℕ) : ℝ := min (j * t) 1

/-- The first break point is `0`. -/
theorem bp_zero (t : ℝ) : bp t 0 = 0 := by
  unfold bp
  rw [Nat.cast_zero, zero_mul]
  exact min_eq_left zero_le_one

/-- The break points are nonnegative. -/
theorem bp_nonneg (ht0 : 0 ≤ t) (j : ℕ) : 0 ≤ bp t j :=
  le_min (mul_nonneg (Nat.cast_nonneg j) ht0) zero_le_one

/-- The break points are at most `1`. -/
theorem bp_le_one (t : ℝ) (j : ℕ) : bp t j ≤ 1 := min_le_right _ _

/-- The break points increase. -/
theorem bp_mono (ht0 : 0 ≤ t) (j : ℕ) : bp t j ≤ bp t (j + 1) := by
  refine min_le_min ?_ le_rfl
  push_cast
  nlinarith

/-- The break points before `1`. -/
theorem bp_eq {j : ℕ} (h : (j : ℝ) * t ≤ 1) : bp t j = j * t := min_eq_left h

/-- Consecutive break points differ by at most `t`. -/
theorem bp_succ_le (t : ℝ) (j : ℕ) : bp t (j + 1) ≤ j * t + t := by
  have h : bp t (j + 1) ≤ ((j + 1 : ℕ) : ℝ) * t := min_le_left _ _
  push_cast at h
  linarith

/-- The number of intervals of length `t` needed to cover the unit interval. -/
noncomputable def count (t : ℝ) : ℕ := ⌈1 / t⌉₊

/-- The break points before the last are below `1`. -/
theorem lt_count (ht0 : 0 < t) {j : ℕ} (hj : j < count t) : (j : ℝ) * t < 1 := by
  have h := Nat.lt_ceil.mp hj
  rwa [lt_div_iff₀ ht0] at h

/-- The last break point is `1`. -/
theorem bp_count (ht0 : 0 < t) : bp t (count t) = 1 := by
  refine min_eq_right ?_
  have h : 1 / t ≤ (count t : ℝ) := Nat.le_ceil _
  rwa [div_le_iff₀ ht0] at h

/-- The partial translation by `s` onto the `j`-th piece of the unit interval. -/
noncomputable def piece (t : ℝ) (j : ℕ) (s : ℝ) : intervalData.{u}.alg :=
  elt (bp t j) (bp t (j + 1)) s

/-- The partial translation by `-s` from the `j`-th piece of the unit interval. -/
noncomputable def pieceInv (t : ℝ) (j : ℕ) (s : ℝ) : intervalData.{u}.alg :=
  elt (bp t j - s) (bp t (j + 1) - s) (-s)

/-- The translation of the `j`-th piece to the beginning of the unit interval is admissible. -/
theorem adm_piece_lower (ht0 : 0 < t) {j : ℕ} (hj : j < count t) :
    Adm 1 (bp t j) (bp t (j + 1)) (j * t) :=
  ⟨bp_nonneg ht0.le j, bp_le_one t _, (bp_eq (lt_count ht0 hj).le).ge,
    by nlinarith [bp_le_one t (j + 1), Nat.cast_nonneg (α := ℝ) j]⟩

/-- The length of the pieces: that of the shorter of the intervals `[0, t)` and `[t, 1)`. -/
noncomputable def width (t : ℝ) : ℝ := min t (1 - t)

/-- The pieces are not empty. -/
theorem width_pos (ht0 : 0 < t) (ht1 : t < 1) : 0 < width t := lt_min ht0 (sub_pos.2 ht1)

/-- The pieces fit into `[0, t)`. -/
theorem width_le (t : ℝ) : width t ≤ t := min_le_left _ _

/-- The pieces fit into `[t, 1)`. -/
theorem width_le_one_sub (t : ℝ) : width t ≤ 1 - t := min_le_right _ _

/-- The translation of the `j`-th piece to the beginning of `[t, 1)` is admissible. -/
theorem adm_piece_upper (ht0 : 0 < t) (ht1 : t < 1) {j : ℕ} (hj : j < count (width t)) :
    Adm 1 (bp (width t) j) (bp (width t) (j + 1)) (j * width t - t) := by
  have hw := width_pos ht0 ht1
  refine ⟨bp_nonneg hw.le j, bp_le_one _ _, ?_, ?_⟩
  · rw [bp_eq (lt_count hw hj).le]
    linarith
  · linarith [bp_succ_le (width t) j, width_le_one_sub t]

/-- The two translations of a piece compose to the projection of the piece. -/
theorem piece_mul_pieceInv {j : ℕ} {s : ℝ} (h : Adm 1 (bp t j) (bp t (j + 1)) s) :
    piece.{u} t j s * pieceInv t j s = elt (bp t j) (bp t (j + 1)) 0 := by
  unfold piece pieceInv
  rw [elt_mul h h.star, sub_add_cancel, sub_add_cancel, max_self, min_self, add_neg_cancel]

/-- The trace of the other composition of the two translations of a piece. -/
theorem tr_pieceInv_mul_piece (ht0 : 0 ≤ t) {j : ℕ} {s : ℝ}
    (h : Adm 1 (bp t j) (bp t (j + 1)) s) :
    intervalData.{u}.tr (pieceInv t j s * piece t j s) = ((bp t (j + 1) - bp t j : ℝ) : ℂ) := by
  unfold piece pieceInv
  have h1 : Adm 1 (bp t j - s) (bp t (j + 1) - s) 0 :=
    ⟨by linarith [h.2.2.1], by linarith [h.2.2.2], by linarith [h.2.2.1], by linarith [h.2.2.2]⟩
  rw [elt_mul h.star h, ← sub_eq_add_neg, ← sub_eq_add_neg, max_self, min_self, neg_add_cancel,
    tr_elt h1, if_pos rfl, sub_sub_sub_cancel_right, max_eq_left (by linarith [bp_mono ht0 j])]

/-- The projections of the pieces add up to the projection of an initial interval. -/
theorem sum_elt_bp (ht0 : 0 ≤ t) (k : ℕ) :
    ∑ j ∈ Finset.range k, elt.{u} (bp t j) (bp t (j + 1)) 0 = elt 0 (bp t k) 0 := by
  induction k with
  | zero =>
    rw [Finset.sum_range_zero, bp_zero]
    exact (isIntervalSystem_elt.eq_zero 0 0 0 ⟨le_rfl, zero_le_one, le_rfl, by norm_num⟩
      le_rfl).symm
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    exact isIntervalSystem_elt.add 0 (bp t k) (bp t (k + 1)) 0
      ⟨le_rfl, bp_le_one t _, le_rfl, by linarith [bp_le_one t (k + 1)]⟩ (bp_nonneg ht0 k)
      (bp_mono ht0 k)

/-- The first family of the quasi-basis of the unit interval over the subalgebra. -/
noncomputable def quasiU (t : ℝ) :
    Fin (count (width t) + count (width t)) → intervalData.{u}.alg :=
  Fin.append (fun j : Fin (count (width t)) => ((t⁻¹ : ℝ) : ℂ) • piece (width t) j (j * width t))
    (fun j : Fin (count (width t)) =>
      (((1 - t)⁻¹ : ℝ) : ℂ) • piece (width t) j (j * width t - t))

/-- The second family of the quasi-basis of the unit interval over the subalgebra. -/
noncomputable def quasiV (t : ℝ) :
    Fin (count (width t) + count (width t)) → intervalData.{u}.alg :=
  Fin.append (fun j : Fin (count (width t)) => pieceInv (width t) j (j * width t))
    (fun j : Fin (count (width t)) => pieceInv (width t) j (j * width t - t))

/-- **Coefficients of an admissible element** in the quasi-basis. -/
theorem exists_coeff_elt (ht0 : 0 < t) (ht1 : t < 1) {α β σ : ℝ} (ha : Adm 1 α β σ) :
    ∃ c : Fin (count (width t) + count (width t)) → intervalData.{u}.alg,
      (∀ j, c j ∈ subalgN.{u} t ht0 ht1) ∧
      (∀ j, ∀ b ∈ subalgN.{u} t ht0 ht1,
        intervalData.{u}.tr (c j * b) = intervalData.{u}.tr (elt α β σ * quasiU t j * b)) ∧
      ∑ j, c j * quasiV t j = elt α β σ := by
  have hP : Adm 1 0 t 0 := (adm_whole t).of_le ht1.le
  have hQ := adm_upper ht0
  have hw := width_pos ht0 ht1
  have hw' := width_le t
  set w := width t with hwt
  have hU : ∀ j : Fin (count w), Adm 1 (bp w j) (bp w (j + 1)) (j * w - t) := fun j =>
    adm_piece_upper ht0 ht1 j.2
  have hL : ∀ j : Fin (count w), ∃ x ∈ subalgN.{u} t ht0 ht1,
      (∀ b ∈ subalgN.{u} t ht0 ht1, intervalData.{u}.tr (x * b)
        = ((t⁻¹ : ℝ) : ℂ) * intervalData.{u}.tr (elt α β σ * piece w j (j * w) * b)) ∧
      ∀ v : intervalData.{u}.alg, elt 0 t 0 * v = v →
        x * v = elt 0 t 0 * elt α β σ * piece w j (j * w) * v :=
    fun j => exists_lower ht0 ht1 ha (adm_piece_lower hw j.2)
      (by linarith [bp_succ_le w j])
  have hH : ∀ j : Fin (count w), ∃ x ∈ subalgN.{u} t ht0 ht1,
      (∀ b ∈ subalgN.{u} t ht0 ht1, intervalData.{u}.tr (x * b)
        = (((1 - t)⁻¹ : ℝ) : ℂ) * intervalData.{u}.tr (elt α β σ * piece w j (j * w - t) * b)) ∧
      ∀ v : intervalData.{u}.alg, elt t 1 0 * v = v →
        x * v = elt t 1 0 * elt α β σ * piece w j (j * w - t) * v :=
    fun j => exists_upper ht0 ht1 ha (hU j)
      (by rw [bp_eq (lt_count hw j.2).le]; linarith)
  choose cL hcL1 hcL2 hcL3 using hL
  choose cH hcH1 hcH2 hcH3 using hH
  refine ⟨Fin.append cL cH, fun j => ?_, fun j => ?_, ?_⟩
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · rw [Fin.append_left]
      exact hcL1 i
    · rw [Fin.append_right]
      exact hcH1 i
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · intro b hb
      unfold quasiU
      rw [Fin.append_left, Fin.append_left, hcL2 i b hb, mul_smul_comm, smul_mul_assoc, map_smul,
        smul_eq_mul]
    · intro b hb
      unfold quasiU
      rw [Fin.append_right, Fin.append_right, hcH2 i b hb, mul_smul_comm, smul_mul_assoc,
        map_smul, smul_eq_mul]
  · have hPv : ∀ i : Fin (count w),
        elt.{u} 0 t 0 * pieceInv w i (i * w) = pieceInv w i (i * w) := by
      intro i
      have h1 := adm_piece_lower hw i.2
      have h2 := bp_succ_le w i
      have h3 := bp_eq (lt_count hw i.2).le
      unfold pieceInv
      rw [elt_mul hP h1.star, add_zero, add_zero, zero_add, max_eq_right (by linarith),
        min_eq_right (by linarith)]
    have hQv : ∀ i : Fin (count w),
        elt.{u} t 1 0 * pieceInv w i (i * w - t) = pieceInv w i (i * w - t) := by
      intro i
      have h1 := hU i
      have h3 := bp_eq (lt_count hw i.2).le
      unfold pieceInv
      rw [elt_mul hQ h1.star, add_zero, add_zero, zero_add, max_eq_right (by linarith),
        min_eq_right (by linarith [h1.2.2.2])]
    have e1 : ∀ i : Fin (count w), cL i * pieceInv w i (i * w)
        = elt 0 t 0 * elt α β σ * elt (bp w i) (bp w (i + 1)) 0 := by
      intro i
      rw [hcL3 i _ (hPv i), mul_assoc, piece_mul_pieceInv (adm_piece_lower hw i.2)]
    have e2 : ∀ i : Fin (count w), cH i * pieceInv w i (i * w - t)
        = elt t 1 0 * elt α β σ * elt (bp w i) (bp w (i + 1)) 0 := by
      intro i
      rw [hcH3 i _ (hQv i), mul_assoc, piece_mul_pieceInv (hU i)]
    have e3 : ∑ i : Fin (count w), elt.{u} (bp w i) (bp w (i + 1)) 0 = elt 0 1 0 := by
      rw [Fin.sum_univ_eq_sum_range (fun j => elt.{u} (bp w j) (bp w (j + 1)) 0) (count w),
        sum_elt_bp hw.le, bp_count hw]
    have e4 : elt.{u} 0 t 0 + elt t 1 0 = elt 0 1 0 :=
      isIntervalSystem_elt.add 0 t 1 0 adm_unit ht0.le ht1.le
    unfold quasiV
    rw [Fin.sum_univ_add]
    simp only [Fin.append_left, Fin.append_right]
    rw [Finset.sum_congr rfl (fun i _ => e1 i), Finset.sum_congr rfl (fun i _ => e2 i),
      ← Finset.mul_sum, ← Finset.mul_sum, e3, ← add_mul, ← add_mul, e4, unit_mul_elt ha,
      elt_mul_unit ha]

/-- The projection of the unit interval is represented by the identity. -/
theorem rep_unit : intervalData.{u}.rep (elt 0 1 0) = intervalData.{u}.rep 1 := by
  have h1 : intervalData.{u}.vec (1 - elt 0 1 0) = 0 :=
    (intervalData.vec_eq_zero_iff _).mpr tr_star_one_sub_unit
  have h2 : intervalData.{u}.rep (1 - elt 0 1 0) = 0 := by
    refine intervalData.eq_zero_of_apply_Ω_eq_zero (intervalData.rep_mem_vnAlg _) ?_
    rw [intervalData.rep_Ω, h1]
  have h3 : intervalData.{u}.rep (1 - elt 0 1 0)
      = intervalData.{u}.rep 1 - intervalData.{u}.rep (elt 0 1 0) :=
    map_sub intervalData.{u}.repHom 1 (elt 0 1 0)
  rw [h3, sub_eq_zero] at h2
  exact h2.symm

/-- The projection of the unit interval is a left unit for the first family of the
quasi-basis. -/
theorem unit_mul_quasiU (ht0 : 0 < t) (ht1 : t < 1)
    (j : Fin (count (width t) + count (width t))) :
    elt.{u} 0 1 0 * quasiU t j = quasiU t j := by
  unfold quasiU
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j
  · rw [Fin.append_left, mul_smul_comm]
    unfold piece
    rw [unit_mul_elt (adm_piece_lower (width_pos ht0 ht1) i.2)]
  · rw [Fin.append_right, mul_smul_comm]
    unfold piece
    rw [unit_mul_elt (adm_piece_upper ht0 ht1 i.2)]

/-- **Coefficients of every element of the algebra** in the quasi-basis. -/
theorem exists_coeff (ht0 : 0 < t) (ht1 : t < 1) (a : intervalData.{u}.alg) :
    ∃ c : Fin (count (width t) + count (width t)) → intervalData.{u}.alg,
      (∀ j, c j ∈ subalgN.{u} t ht0 ht1) ∧
      (∀ j, ∀ b ∈ subalgN.{u} t ht0 ht1,
        intervalData.{u}.tr (c j * b) = intervalData.{u}.tr (a * quasiU t j * b)) ∧
      intervalData.{u}.rep (∑ j, c j * quasiV t j) = intervalData.{u}.rep a := by
  induction a using alg_induction with
  | h1 =>
    obtain ⟨c, hc1, hc2, hc3⟩ := exists_coeff_elt.{u} ht0 ht1 adm_unit
    refine ⟨c, hc1, fun j b hb => ?_, ?_⟩
    · rw [hc2 j b hb, unit_mul_quasiU ht0 ht1, one_mul]
    · rw [hc3, rep_unit]
  | hpt α β σ ha =>
    obtain ⟨c, hc1, hc2, hc3⟩ := exists_coeff_elt.{u} ht0 ht1 ha
    exact ⟨c, hc1, hc2, by rw [hc3]⟩
  | hadd x y hx hy =>
    obtain ⟨c, hc1, hc2, hc3⟩ := hx
    obtain ⟨c', hc1', hc2', hc3'⟩ := hy
    refine ⟨fun j => c j + c' j, fun j => add_mem (hc1 j) (hc1' j), fun j b hb => ?_, ?_⟩
    · rw [add_mul, add_mul, add_mul, map_add, map_add, hc2 j b hb, hc2' j b hb]
    · simp only [add_mul]
      rw [Finset.sum_add_distrib, intervalData.rep_add, intervalData.rep_add, hc3, hc3']
  | hsmul k x hx =>
    obtain ⟨c, hc1, hc2, hc3⟩ := hx
    refine ⟨fun j => k • c j, fun j => (subalgN t ht0 ht1).smul_mem (hc1 j) k,
      fun j b hb => ?_, ?_⟩
    · rw [smul_mul_assoc, smul_mul_assoc, smul_mul_assoc, map_smul, map_smul, hc2 j b hb]
    · simp only [smul_mul_assoc]
      rw [← Finset.smul_sum, intervalData.rep_smul, intervalData.rep_smul, hc3]

/-- The sum of the traces of the quasi-basis. -/
theorem sum_tr_quasi (ht0 : 0 < t) (ht1 : t < 1) :
    ∑ j, intervalData.{u}.tr (quasiV t j * quasiU t j) = ((t⁻¹ + (1 - t)⁻¹ : ℝ) : ℂ) := by
  have hw := width_pos ht0 ht1
  have hU : ∀ j : Fin (count (width t)),
      Adm 1 (bp (width t) j) (bp (width t) (j + 1)) (j * width t - t) := fun j =>
    adm_piece_upper ht0 ht1 j.2
  unfold quasiU quasiV
  set w := width t
  have e1 : ∀ i : Fin (count w), intervalData.{u}.tr
      (pieceInv w i (i * w) * (((t⁻¹ : ℝ) : ℂ) • piece w i (i * w)))
      = ((t⁻¹ : ℝ) : ℂ) * ((bp w (i + 1) - bp w i : ℝ) : ℂ) := by
    intro i
    rw [mul_smul_comm, map_smul, tr_pieceInv_mul_piece hw.le (adm_piece_lower hw i.2),
      smul_eq_mul]
  have e2 : ∀ i : Fin (count w), intervalData.{u}.tr
      (pieceInv w i (i * w - t) * ((((1 - t)⁻¹ : ℝ) : ℂ) • piece w i (i * w - t)))
      = (((1 - t)⁻¹ : ℝ) : ℂ) * ((bp w (i + 1) - bp w i : ℝ) : ℂ) := by
    intro i
    rw [mul_smul_comm, map_smul, tr_pieceInv_mul_piece hw.le (hU i), smul_eq_mul]
  have e3 : ∑ i : Fin (count w), ((bp w (i + 1) - bp w i : ℝ) : ℂ) = 1 := by
    rw [Fin.sum_univ_eq_sum_range (fun j => ((bp w (j + 1) - bp w j : ℝ) : ℂ)) (count w),
      ← Complex.ofReal_sum, Finset.sum_range_sub, bp_count hw, bp_zero, sub_zero,
      Complex.ofReal_one]
  rw [Fin.sum_univ_add]
  simp only [Fin.append_left, Fin.append_right]
  rw [Finset.sum_congr rfl (fun i _ => e1 i), Finset.sum_congr rfl (fun i _ => e2 i),
    ← Finset.mul_sum, ← Finset.mul_sum, e3, mul_one, mul_one, Complex.ofReal_add]

/-- **The index of the subalgebra.** For `0 < t < 1`, the von Neumann algebra of the partial
translations of `[0, t)` with their copies in `[t, 1)` has index `1 / t + 1 / (1 - t)` in the von
Neumann algebra of the partial translations of the unit interval. -/
theorem jonesIndex_subalgN (ht0 : 0 < t) (ht1 : t < 1) :
    VonNeumannAlgebra.jonesIndex (intervalData.{u}.subAlg (subalgN t ht0 ht1))
      (intervalData.{u}.subAlg ⊤) = ENNReal.ofReal (t⁻¹ + (1 - t)⁻¹) :=
  TracialData.jonesIndex_subAlg_eq_of_forall_exists le_top (isFactor_subalgN ht0 ht1)
    (quasiU t) (quasiV t) (fun _ => trivial) (fun a _ => exists_coeff ht0 ht1 a) _
    (sum_tr_quasi ht0 ht1)

/-- **The subalgebra generates a factor of type II₁.** -/
theorem isIIOneFactor_subalgN (ht0 : 0 < t) (ht1 : t < 1) :
    (intervalData.{u}.subAlg (subalgN t ht0 ht1)).IsIIOneFactor := by
  refine ⟨isFactor_subalgN ht0 ht1, ?_, _, TracialData.isTrace_subAlg _⟩
  refine TracialData.not_finiteDimensional_subAlg_of_orthogonal _
    (fun n : ℕ => eltN t (t / ((n : ℝ) + 2)) (t / ((n : ℝ) + 1)) 0)
    (fun n => eltN_mem_subalgN ht0 ht1 (adm_div ht0 n))
    (fun m n hmn => (isIntervalSystem_eltN ht0 ht1).mul_eq_zero_of_ne ht0 hmn) (fun n => ?_)
  have h := adm_div ht0 n
  rw [(isIntervalSystem_eltN ht0 ht1).mul_self h, tr_eltN ht0 ht1 h, tr_elt (h.of_le ht1.le),
    if_pos rfl]
  have h1 : (0 : ℝ) < t / ((n : ℝ) + 1) - t / ((n : ℝ) + 2) := by
    have h2 : t / ((n : ℝ) + 2) < t / ((n : ℝ) + 1) :=
      div_lt_div_of_pos_left ht0 (by positivity) (by linarith)
    linarith
  rw [max_eq_left h1.le, ← Complex.ofReal_mul]
  have h3 : t⁻¹ * (t / ((n : ℝ) + 1) - t / ((n : ℝ) + 2)) ≠ 0 :=
    mul_ne_zero (inv_ne_zero ht0.ne') h1.ne'
  exact_mod_cast h3

end Sub

/-- **An index that is not an integer.** For `t = 1 / 3` the subfactor has index `9 / 2` in the
factor of the partial translations of the unit interval. -/
theorem jonesIndex_subalgN_one_third :
    VonNeumannAlgebra.jonesIndex
      (intervalData.{u}.subAlg (subalgN (1 / 3) (by norm_num) (by norm_num)))
      (intervalData.{u}.subAlg ⊤) = ENNReal.ofReal (9 / 2) := by
  rw [jonesIndex_subalgN (by norm_num) (by norm_num)]
  norm_num

/-- **Inclusions of factors of type II₁ of every real index at least `4`.** For every real
`r ≥ 4` there is, in every universe, an inclusion of factors of type II₁ with index `r`. -/
theorem exists_isIIOneFactor_jonesIndex_eq_ofReal {r : ℝ} (hr : 4 ≤ r) :
    ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (N M : VonNeumannAlgebra H), N.IsIIOneFactor ∧ M.IsIIOneFactor ∧ N ≤ M ∧
        VonNeumannAlgebra.jonesIndex N M = ENNReal.ofReal r := by
  have hr0 : (0 : ℝ) < r := by linarith
  have hx0 : 0 ≤ 1 - 4 / r := by
    rw [sub_nonneg, div_le_one hr0]
    exact hr
  have hx1 : 1 - 4 / r < 1 := by
    have : 0 < 4 / r := by positivity
    linarith
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = Real.sqrt (1 - 4 / r) := ⟨_, rfl⟩
  have hs0 : 0 ≤ s := by rw [hs]; exact Real.sqrt_nonneg _
  have hs2 : s ^ 2 = 1 - 4 / r := by rw [hs]; exact Real.sq_sqrt hx0
  have hs1 : s < 1 := by nlinarith
  have ht0 : 0 < (1 - s) / 2 := by linarith
  have ht1 : (1 - s) / 2 < 1 := by linarith
  have hidx : ((1 - s) / 2)⁻¹ + (1 - (1 - s) / 2)⁻¹ = r := by
    have h1 : (1 - s) ≠ 0 := by linarith
    have h2 : (1 + s) ≠ 0 := by linarith
    have h3 : 1 - (1 - s) / 2 = (1 + s) / 2 := by ring
    have h4 : (1 - s) * (1 + s) = 4 / r := by nlinarith
    rw [h3, inv_div, inv_div]
    field_simp
    rw [eq_div_iff hr0.ne'] at h4
    linarith
  refine ⟨intervalData.{u}.Space, inferInstance, inferInstance, inferInstance,
    intervalData.{u}.subAlg (subalgN ((1 - s) / 2) ht0 ht1), intervalData.{u}.subAlg ⊤,
    isIIOneFactor_subalgN ht0 ht1, isIIOneFactor_interval, TracialData.subAlg_mono le_top, ?_⟩
  rw [jonesIndex_subalgN ht0 ht1, hidx]

/-- **Inclusions of factors of type II₁ of every index in `[4, ∞]`.** For every extended
nonnegative real `r ≥ 4` there is, in every universe, an inclusion of factors of type II₁ with
index `r`. -/
theorem exists_isIIOneFactor_jonesIndex_eq (r : ENNReal) (hr : 4 ≤ r) :
    ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (N M : VonNeumannAlgebra H), N.IsIIOneFactor ∧ M.IsIIOneFactor ∧ N ≤ M ∧
        VonNeumannAlgebra.jonesIndex N M = r := by
  by_cases htop : r = ⊤
  · rw [htop]
    exact GroupVonNeumann.exists_isIIOneFactor_jonesIndex_eq_top
  · have h4 : (4 : ℝ) ≤ r.toReal := by
      have h := ENNReal.toReal_mono htop hr
      simpa using h
    have h := exists_isIIOneFactor_jonesIndex_eq_ofReal.{u} h4
    rwa [ENNReal.ofReal_toReal htop] at h

end PartialTranslation
