/-
Criteria for almost stable subspaces.
-/
import Canon.Published3.FunctionField.AlmostStable
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RingTheory.LaurentSeries

/-!
# Criteria for almost stable subspaces

A subspace `A` is almost stable when every `f A` lies in the sum of `A` with a space of finite
dimension.  So a ring is almost stable in its field of fractions if its non-zero ideals have finite
codimension, for instance the ring of the power series in the field of the Laurent series.

## Main results

* `Published3.isAlmostStable_iff`: the criterion with a complement of finite dimension.
* `Published3.isAlmostStable_range`: rings in their fields of fractions.
* `Published3.isAlmostStable_powerSeries`: the power series in the Laurent series.
-/

namespace Published3

open Submodule

variable {k : Type*} [Field k]

/-- The subspace `A` is almost stable exactly when each `f A` is contained in the sum of `A` with a
space of finite dimension. -/
theorem isAlmostStable_iff {R V : Type*} [CommRing R] [Algebra k R] [AddCommGroup V] [Module k V]
    [Module R V] [IsScalarTower k R V] {A : Submodule k V} : IsAlmostStable R A ↔
      ∀ f : R, ∃ F : Submodule k V, FiniteDimensional k F ∧ ∀ a ∈ A, f • a ∈ A ⊔ F := by
  refine forall_congr' fun f => ⟨fun h => ?_, fun ⟨F, hF, h⟩ => ?_⟩
  · obtain ⟨s, hs⟩ := A.mkQ.exists_rightInverse_of_surjective A.range_mkQ
    refine ⟨_, Module.Finite.of_fg (h.comp_left s), fun a ha => ?_⟩
    rw [← sub_add_cancel (f • a) (s (A.mkQ (f • a)))]
    refine add_mem (mem_sup_left ?_) (mem_sup_right ⟨⟨a, ha⟩, rfl⟩)
    rw [← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_sub, sub_eq_zero]
    exact (LinearMap.congr_fun hs _).symm
  · refine ((fg_iff_finiteDimensional _).2 (finiteDimensional_of_le (S₂ := F.map A.mkQ) ?_))
    rintro _ ⟨a, rfl⟩
    obtain ⟨b, hb, c, hc, h'⟩ := mem_sup.1 (h a a.2)
    refine ⟨c, hc, ?_⟩
    change A.mkQ c = A.mkQ (f • (a : V))
    rw [← h', map_add, show A.mkQ b = 0 from (Submodule.Quotient.mk_eq_zero A).2 hb, zero_add]

/-- A ring `O` in its field of fractions `K` is almost stable if each non-zero ideal `a O` has
finite codimension. -/
theorem isAlmostStable_range {O K : Type*} [CommRing O] [Nontrivial O] [Algebra k O] [Field K]
    [Algebra O K] [IsFractionRing O K] [Algebra k K] [IsScalarTower k O K]
    (h : ∀ a : O, a ≠ 0 → ∃ F : Submodule k O, FiniteDimensional k F ∧ ∀ x, ∃ y, x - a * y ∈ F) :
    IsAlmostStable K (IsScalarTower.toAlgHom k O K).toLinearMap.range := by
  refine isAlmostStable_iff.2 fun f => ?_
  obtain ⟨b, a, ha, rfl⟩ := IsFractionRing.div_surjective (A := O) f
  have ha : algebraMap O K a ≠ 0 :=
    IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors ha
  obtain ⟨F, hF, h⟩ := h a fun h0 => ha (by rw [h0, map_zero])
  refine ⟨F.map (LinearMap.mulLeft k (algebraMap O K a)⁻¹ ∘ₗ
    (IsScalarTower.toAlgHom k O K).toLinearMap), inferInstance, ?_⟩
  rintro _ ⟨x, rfl⟩
  obtain ⟨y, hy⟩ := h (b * x)
  refine mem_sup.2 ⟨_, ⟨y, rfl⟩, _, ⟨_, hy, rfl⟩, ?_⟩
  simp [mul_sub, ha]
  field_simp

attribute [local instance 2000] HahnSeries.instAlgebra in
/-- The power series are almost stable under the multiplications by Laurent series. -/
theorem isAlmostStable_powerSeries :
    IsAlmostStable (LaurentSeries k)
      (HahnSeries.ofPowerSeriesAlg ℤ k (A := k)).toLinearMap.range := by
  have : IsScalarTower k (PowerSeries k) (LaurentSeries k) :=
    IsScalarTower.of_algebraMap_eq fun c => by
      simp [HahnSeries.algebraMap_apply]
  have := isAlmostStable_range (k := k) (O := PowerSeries k) (K := LaurentSeries k) fun a ha => by
    obtain ⟨n, u, hu⟩ := IsDiscreteValuationRing.associated_pow_irreducible ha
      PowerSeries.X_irreducible
    refine ⟨span k (Set.range fun i : Fin n => PowerSeries.X ^ (i : ℕ)),
      FiniteDimensional.span_of_finite k (Set.finite_range _), fun x => ?_⟩
    obtain ⟨q, hq⟩ : PowerSeries.X ^ n ∣
        x - ∑ i : Fin n, PowerSeries.coeff (i : ℕ) x • PowerSeries.X ^ (i : ℕ) := by
      rw [PowerSeries.X_pow_dvd_iff]
      intro m hm
      rw [map_sub, map_sum, sub_eq_zero, Finset.sum_eq_single ⟨m, hm⟩ _ (by simp)]
      · simp
      · intro i _ hi
        rw [map_smul, PowerSeries.coeff_X_pow, if_neg fun h => hi (Fin.ext h.symm), smul_zero]
    refine ⟨u * q, ?_⟩
    rw [← mul_assoc, hu, ← hq, sub_sub_cancel]
    exact sum_mem fun i _ => smul_mem _ _ (subset_span ⟨i, rfl⟩)
  exact this

end Published3
