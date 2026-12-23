/-
Tests for the Pochhammer ideals.
-/
import Canon.Published3.RootSystem.PochhammerIdeal
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Tests for the Pochhammer ideals

* The elements of the ideal of length `M` vanish at `e^(α_i) = q_i ^ (-x_i)`, for every family of
  integers `0 ≤ x_i < M`.
* The ideal of length one is the augmentation ideal: it consists of the elements whose coefficients
  have the sum `0`.
* The ideal of length zero is the whole ring, and the ideals decrease with the length.
-/

namespace Published3.PochhammerIdealSanity

open QuantumGroup AddMonoidAlgebra

variable {I k : Type*} [CommRing k] (C : CartanDatum I)

private theorem qPochhammer_mem (q : k) (M : ℕ) (i : I) :
    Ring.qPochhammer (single (Finsupp.single i 1) 1)
      (algebraMap k (AddMonoidAlgebra k (I →₀ ℤ)) (q ^ C.d i)) M ∈ rootPochhammerIdeal C q M :=
  Ideal.subset_span ⟨i, rfl⟩

/-- The elements of the ideal vanish at the points `e^(α_i) = q_i ^ (-x_i)`. -/
theorem map_eq_zero_of_mem (q : kˣ) (M : ℕ) {x : I → ℕ} (hx : ∀ i, x i < M)
    (φ : AddMonoidAlgebra k (I →₀ ℤ) →ₐ[k] k)
    (hφ : ∀ i, φ (single (Finsupp.single i 1) 1) * (q : k) ^ (C.d i * x i) = 1)
    {f : AddMonoidAlgebra k (I →₀ ℤ)} (hf : f ∈ rootPochhammerIdeal C (q : k) M) : φ f = 0 := by
  have h : rootPochhammerIdeal C (q : k) M ≤ RingHom.ker φ := by
    refine Ideal.span_le.2 ?_
    rintro _ ⟨i, rfl⟩
    change φ (Ring.qPochhammer _ _ M) = 0
    rw [Ring.qPochhammer, map_prod]
    refine Finset.prod_eq_zero (Finset.mem_range.2 (hx i)) ?_
    rw [map_sub, map_one, map_mul, map_pow, AlgHom.commutes, Algebra.algebraMap_self_apply,
      ← pow_mul, hφ, sub_self]
  exact h hf

/-- The ideal of length one is the augmentation ideal. -/
theorem mem_rootPochhammerIdeal_one_iff (q : k) (f : AddMonoidAlgebra k (I →₀ ℤ)) :
    f ∈ rootPochhammerIdeal C q 1 ↔ AddMonoidAlgebra.lift k k (I →₀ ℤ) 1 f = 0 := by
  set J := rootPochhammerIdeal C q 1
  have hgen (i : I) : 1 - single (Finsupp.single i 1) (1 : k) ∈ J := by
    simpa [Ring.qPochhammer] using qPochhammer_mem C q 1 i
  constructor
  · intro hf
    have h : J ≤ RingHom.ker (AddMonoidAlgebra.lift k k (I →₀ ℤ) 1) := by
      refine Ideal.span_le.2 ?_
      rintro _ ⟨i, rfl⟩
      simp [Ring.qPochhammer]
    exact h hf
  · intro hf
    let H : AddSubgroup (I →₀ ℤ) :=
      { carrier := {β | 1 - single β (1 : k) ∈ J}
        zero_mem' := by simp [← one_def]
        add_mem' := fun {β γ} hβ hγ => by
          have h := J.add_mem hβ (J.mul_mem_left (single β 1) hγ)
          rwa [mul_sub, single_mul_single, mul_one, mul_one, sub_add_sub_cancel] at h
        neg_mem' := fun {β} hβ => by
          have h := J.mul_mem_left (-single (-β) 1) hβ
          rwa [neg_mul, mul_sub, single_mul_single, neg_add_cancel, mul_one, mul_one, ← one_def,
            neg_sub] at h }
    have hH (β : I →₀ ℤ) : β ∈ H := by
      induction β using Finsupp.induction_linear with
      | zero => exact H.zero_mem
      | add β γ hβ hγ => exact H.add_mem hβ hγ
      | single i n => simpa using H.zsmul_mem (hgen i) n
    have h : ∀ f : AddMonoidAlgebra k (I →₀ ℤ),
        f - algebraMap k _ (AddMonoidAlgebra.lift k k (I →₀ ℤ) 1 f) ∈ J := fun f => by
      induction f using AddMonoidAlgebra.induction_linear with
      | zero => simp
      | add f g hf hg =>
        rw [map_add, map_add, add_sub_add_comm]
        exact J.add_mem hf hg
      | single β a =>
        have h := J.mul_mem_left (-single 0 a) (hH β)
        rw [neg_mul, mul_sub, mul_one, single_mul_single, zero_add, mul_one, neg_sub] at h
        simpa using h
    simpa [hf] using h f

/-- The ideal of length zero is the whole ring. -/
theorem rootPochhammerIdeal_zero [Nonempty I] (q : k) : rootPochhammerIdeal C q 0 = ⊤ := by
  obtain ⟨i⟩ := ‹Nonempty I›
  have h := qPochhammer_mem C q 0 i
  rwa [Ring.qPochhammer, Finset.prod_range_zero, ← Ideal.eq_top_iff_one] at h

/-- The ideals decrease with the length. -/
theorem antitone_rootPochhammerIdeal (q : k) : Antitone (rootPochhammerIdeal C q) := by
  refine antitone_nat_of_succ_le fun M => Ideal.span_le.2 ?_
  rintro _ ⟨i, rfl⟩
  change Ring.qPochhammer _ _ (M + 1) ∈ _
  rw [Ring.qPochhammer, Finset.prod_range_succ]
  exact Ideal.mul_mem_right _ _ (qPochhammer_mem C q M i)

end Published3.PochhammerIdealSanity
