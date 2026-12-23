import Canon.Other.Proofs.Lemmas.QuantumGroup.IntegralCoproduct
import Canon.Other.Proofs.Lemmas.QuantumGroup.IntegralDual.Orthogonality

/-!
# The lattice dual to the integral form of `f`

The elements of `f` whose values of Lusztig's form against the integral form lie in `ℤ[q, q⁻¹]`
form a subalgebra, as the coproduct keeps the integral form. For a word of the longest element it
is spanned over `ℤ[q, q⁻¹]` by the monomials in divided powers of root vectors times their factors
`(q², q²)_n`, and the coproduct keeps it (Habiro–Lê, §5).

## Main definitions

* `Canon.NegativeHalf.dualForm`: the dual lattice, as a subalgebra.

## Main statements

* `Canon.NegativeHalf.mem_dualForm_iff`: its basis of scaled monomials.
* `Canon.NegativeHalf.coproduct_mem_span_dualForm`: it is closed under the coproduct.
-/

noncomputable section

open Finsupp (linearCombination)
open scoped LaurentPolynomial TensorProduct

namespace Canon.NegativeHalf

variable {I : Type*} {D : CartanDatum I}

variable (D) in
/-- The lattice dual to the integral form for Lusztig's form. -/
def dualForm : Subalgebra ℤ[T;T⁻¹] (NegativeHalf D) where
  carrier := {x | ∀ y ∈ integralForm D, form D x y ∈ integralLaurent}
  zero_mem' y _ := by simp [zero_mem]
  add_mem' {a b} ha hb y hy := by
    rw [map_add, LinearMap.add_apply]
    exact add_mem (ha y hy) (hb y hy)
  algebraMap_mem' c y hy := by
    rw [algebraMap_laurent, Algebra.algebraMap_eq_smul_one, map_smul, LinearMap.smul_apply,
      form_one_left, smul_eq_mul]
    exact mul_mem ⟨c, rfl⟩ (augmentation_mem_integralLaurent hy)
  mul_mem' {a b} ha hb y hy := by
    obtain ⟨t, ht⟩ := coproduct_mem_mrange hy
    rw [form_mul_coproduct, ← ht]
    clear ht
    induction t using TensorProduct.induction_on with
    | zero => simp [zero_mem]
    | tmul c d =>
      rw [integralTensorInclusion_tmul, tensorForm_tmul]
      exact mul_mem (ha _ c.2) (hb _ d.2)
    | add s t hs ht =>
      rw [map_add, map_add]
      exact add_mem hs ht

variable {w : List I}

/-- Over `ℚ(q)` the monomials of a longest word span `f`. -/
lemma mem_span_pbwHalf (hD : D.IsFiniteType) (hw : D.IsLongestWord w) (x : NegativeHalf D) :
    x ∈ Submodule.span (RatFunc ℚ) (Set.range (pbwHalf D w)) := by
  obtain ⟨P, hP, -, hspan⟩ := exists_integral_pbwBasis hD hw
  obtain rfl : P = pbwHalf D w := funext fun n => eq_pbwHalf hD hw.1 (hP n)
  have hint : ∀ y ∈ integralForm D, y ∈ Submodule.span (RatFunc ℚ) (Set.range (pbwHalf D w)) :=
    fun y hy => by
      obtain ⟨c, -, rfl⟩ := hspan y hy
      exact Finsupp.mem_span_range_iff_exists_finsupp.2 ⟨c, rfl⟩
  have hsub : ∀ y ∈ Submodule.span (RatFunc ℚ) (Set.range (pbwHalf D w)),
      ∀ z ∈ Submodule.span (RatFunc ℚ) (Set.range (pbwHalf D w)),
        y * z ∈ Submodule.span (RatFunc ℚ) (Set.range (pbwHalf D w)) := by
    intro y hy z hz
    have h := Submodule.mul_mem_mul hy hz
    rw [Submodule.span_mul_span] at h
    refine Submodule.span_le.2 ?_ h
    rintro _ ⟨_, ⟨n, rfl⟩, _, ⟨m, rfl⟩, rfl⟩
    exact hint _ (mul_mem (pbwHalf_mem_integralForm hD hw.1 n)
      (pbwHalf_mem_integralForm hD hw.1 m))
  induction x using induction with
  | algebraMap r =>
    rw [Algebra.algebraMap_eq_smul_one]
    exact Submodule.smul_mem _ _ (hint 1 (one_mem _))
  | theta i =>
    refine hint _ ?_
    simpa [dividedPower, qFactorial, qInt, qNat] using dividedPower_mem_integralForm (D := D) i 1
  | mul a b ha hb => exact hsub _ ha _ hb
  | add a b ha hb => exact add_mem ha hb

/-- A value of the form on a combination of the monomials. -/
lemma form_linearCombination_pbwHalf (hD : D.IsFiniteType) (hw : D.IsLongestWord w)
    (c : (Fin w.length → ℕ) →₀ RatFunc ℚ) (n : Fin w.length → ℕ) :
    form D (linearCombination (RatFunc ℚ) (pbwHalf D w) c) (pbwHalf D w n) =
      c n * form D (pbwHalf D w n) (pbwHalf D w n) := by
  classical
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp [ha, hb, add_mul]
  | single m r =>
    rcases eq_or_ne m n with rfl | h
    · simp
    · simp [form_pbwHalf_of_ne hD hw h, h]

/-- The dual lattice is spanned by the scaled monomials. -/
theorem mem_dualForm_iff (hD : D.IsFiniteType) (hw : D.IsLongestWord w) {x : NegativeHalf D} :
    x ∈ dualForm D ↔
      x ∈ Submodule.span ℤ[T;T⁻¹] (Set.range fun n => halfScale D n • pbwHalf D w n) := by
  classical
  obtain ⟨P, hP, -, hspan⟩ := exists_integral_pbwBasis hD hw
  obtain rfl : P = pbwHalf D w := funext fun n => eq_pbwHalf hD hw.1 (hP n)
  refine ⟨fun hx => ?_, fun hx => ?_⟩
  · obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 (mem_span_pbwHalf hD hw x)
    rw [← Finsupp.linearCombination_apply (RatFunc ℚ), Finsupp.linearCombination_apply]
    refine Submodule.sum_mem _ fun n _ => ?_
    obtain ⟨u, hu, hun⟩ := exists_form_pbwHalf_self hD hw n
    obtain ⟨r, hr⟩ : c n * form D (pbwHalf D w n) (pbwHalf D w n) * (u⁻¹ : (RatFunc ℚ)ˣ) ∈
        integralLaurent := by
      refine mul_mem ?_ (coe_mem_integralLaurent (inv_mem hu))
      rw [← form_linearCombination_pbwHalf hD hw]
      exact hx _ (pbwHalf_mem_integralForm hD hw.1 n)
    have : c n = integralLaurentHom r * integralLaurentHom (halfScale D n) := by
      rw [hr, mul_right_comm, mul_assoc _ (form D _ _), hun, mul_assoc, ← Units.val_mul,
        mul_inv_cancel, Units.val_one, mul_one]
    simp only [this, ← map_mul, ← laurent_smul_def]
    rw [mul_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨n, rfl⟩)
  · refine (Submodule.span_le (p := (dualForm D).toSubmodule)).2 ?_ hx
    rintro _ ⟨n, rfl⟩ y hy
    obtain ⟨c, hc, rfl⟩ := hspan y hy
    obtain ⟨u, hu, hun⟩ := exists_form_pbwHalf_self hD hw n
    dsimp only
    rw [form_comm, laurent_smul_def, map_smul, form_linearCombination_pbwHalf hD hw, smul_eq_mul,
      mul_left_comm, mul_comm (integralLaurentHom _), hun]
    exact mul_mem (hc n) (coe_mem_integralLaurent hu)

/-- A scaled monomial lies in the dual lattice. -/
lemma halfScale_smul_pbwHalf_mem_dualForm (hD : D.IsFiniteType) (hw : D.IsLongestWord w)
    (n : Fin w.length → ℕ) : halfScale D n • pbwHalf D w n ∈ dualForm D :=
  (mem_dualForm_iff hD hw).2 (Submodule.subset_span ⟨n, rfl⟩)

/-- The coproduct takes the dual lattice to the span of its tensor products. -/
theorem coproduct_mem_span_dualForm (hD : D.IsFiniteType) (hw : D.IsLongestWord w)
    {x : NegativeHalf D} (hx : x ∈ dualForm D) :
    ∃ c : (Fin w.length → ℕ) × (Fin w.length → ℕ) →₀ RatFunc ℚ,
      (∀ p, c p ∈ integralLaurent) ∧ coproduct D x = c.sum fun p r =>
        r • ((halfScale D p.1 • pbwHalf D w p.1) ⊗ₜ[RatFunc ℚ]
          (halfScale D p.2 • pbwHalf D w p.2)) := by
  classical
  set P := fun p : (Fin w.length → ℕ) × (Fin w.length → ℕ) =>
    pbwHalf D w p.1 ⊗ₜ[RatFunc ℚ] pbwHalf D w p.2 with hPdef
  obtain ⟨e, he⟩ : ∃ e, linearCombination (RatFunc ℚ) P e = coproduct D x := by
    refine Finsupp.mem_span_range_iff_exists_finsupp.1 ?_
    induction coproduct D x using TensorProduct.induction_on with
    | zero => exact zero_mem _
    | add u v hu hv => exact add_mem hu hv
    | tmul a b =>
      have h := Submodule.apply_mem_map₂ (TensorProduct.mk (RatFunc ℚ) _ _)
        (mem_span_pbwHalf hD hw a) (mem_span_pbwHalf hD hw b)
      rw [Submodule.map₂_span_span] at h
      refine Submodule.span_mono ?_ h
      rintro _ ⟨_, ⟨n, rfl⟩, _, ⟨m, rfl⟩, rfl⟩
      exact ⟨(n, m), rfl⟩
  have hvalue : ∀ p, e p * (form D (pbwHalf D w p.1) (pbwHalf D w p.1) *
      form D (pbwHalf D w p.2) (pbwHalf D w p.2)) ∈ integralLaurent := by
    intro p
    have h := hx _ (mul_mem (pbwHalf_mem_integralForm hD hw.1 p.1)
      (pbwHalf_mem_integralForm hD hw.1 p.2))
    rw [form_comm, form_mul_coproduct, ← he, Finsupp.linearCombination_apply, map_finsuppSum,
      Finsupp.sum, Finset.sum_eq_single p] at h
    · simpa [hPdef, mul_comm, mul_left_comm] using h
    · intro q _ hq
      rcases ne_or_eq p.1 q.1 with h1 | h1
      · simp [hPdef, form_pbwHalf_of_ne hD hw h1]
      · have h2 : p.2 ≠ q.2 := fun h2 => hq (Prod.ext h1.symm h2.symm)
        simp [hPdef, form_pbwHalf_of_ne hD hw h2]
    · intro hp
      simp [Finsupp.notMem_support_iff.1 hp]
  choose u hu hun using exists_form_pbwHalf_self hD hw (w := w)
  have hN : ∀ n, form D (pbwHalf D w n) (pbwHalf D w n) ≠ 0 := fun n h =>
    (u n).ne_zero (by rw [← hun, h, zero_mul])
  have hH : ∀ n : Fin w.length → ℕ, integralLaurentHom (halfScale D n) ≠ 0 := fun n h =>
    (u n).ne_zero (by rw [← hun, h, mul_zero])
  refine ⟨Finsupp.onFinset e.support (fun p => e p *
      (form D (pbwHalf D w p.1) (pbwHalf D w p.1) * form D (pbwHalf D w p.2) (pbwHalf D w p.2)) *
        ((u p.1 * u p.2)⁻¹ : (RatFunc ℚ)ˣ)) fun p hp => Finsupp.mem_support_iff.2 fun h => hp
          (by simp [h]), fun p => ?_, ?_⟩
  · exact mul_mem (hvalue p) (coe_mem_integralLaurent (inv_mem (mul_mem (hu _) (hu _))))
  rw [Finsupp.sum_of_support_subset _ Finsupp.support_onFinset_subset _ (by simp), ← he,
    Finsupp.linearCombination_apply, Finsupp.sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [hPdef]
  simp only [Finsupp.onFinset_apply, laurent_smul_def, TensorProduct.smul_tmul', smul_smul,
    TensorProduct.tmul_smul]
  congr 1
  rw [Units.val_inv_eq_inv_val, Units.val_mul, ← hun, ← hun]
  have := hN p.1
  have := hN p.2
  have := hH p.1
  have := hH p.2
  field_simp


end Canon.NegativeHalf

end
