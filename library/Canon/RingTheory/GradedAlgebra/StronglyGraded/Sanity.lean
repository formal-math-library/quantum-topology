import Canon.RingTheory.GradedAlgebra.StronglyGraded
import Mathlib.Algebra.MonoidAlgebra.Grading

open scoped Pointwise

namespace GradedRing

open AddMonoidAlgebra

/-- The group ring `R[G]` with its natural grading is strongly graded.
Catalogue: rt-def-strongly-graded-ring. -/
theorem isStronglyGraded_grade (R : Type*) [CommSemiring R] (G : Type*) [AddGroup G]
    [DecidableEq G] : IsStronglyGraded (grade R : G → Submodule R R[G]) := by
  intro i j r hr
  obtain ⟨c, rfl⟩ := (mem_grade_iff' R (i + j) r).1 hr
  refine AddSubmonoid.subset_closure ⟨single i c, single_mem_grade i c, single j 1,
    single_mem_grade j 1, ?_⟩
  change single i c * single j 1 = _
  rw [single_mul_single, mul_one]
  rfl

/-- Non-instance: `ℚ[ℕ]` graded by `ℤ` concentrated in degree `0` is not strongly graded
(`R_1 R_{-1} = 0` while `1 ∈ R_0`).
Catalogue: rt-def-strongly-graded-ring. -/
theorem not_isStronglyGraded_gradeBy_zero :
    ¬ IsStronglyGraded (gradeBy ℚ ((0 : ℕ →+ ℤ) : ℕ → ℤ)) := by
  intro h
  have h1 : (1 : ℚ[ℕ]) ∈ gradeBy ℚ ((0 : ℕ →+ ℤ) : ℕ → ℤ) (1 + -1) := by
    rw [one_def]
    exact single_mem_gradeBy _ 0 1
  have hzero : ∀ a ∈ gradeBy ℚ ((0 : ℕ →+ ℤ) : ℕ → ℤ) 1, a = 0 := by
    intro a ha
    rw [← coeff_inj, coeff_zero, ← Finsupp.support_eq_empty]
    refine Finset.eq_empty_of_forall_notMem fun m hm => ?_
    have := ha m hm
    simp only [AddMonoidHom.zero_apply, zero_ne_one] at this
  have h2 := h 1 (-1) 1 h1
  have hsub : ((gradeBy ℚ ((0 : ℕ →+ ℤ) : ℕ → ℤ) 1 : Set ℚ[ℕ]) *
      (gradeBy ℚ ((0 : ℕ →+ ℤ) : ℕ → ℤ) (-1) : Set ℚ[ℕ])) ⊆
        ((⊥ : AddSubmonoid ℚ[ℕ]) : Set ℚ[ℕ]) := by
    rintro _ ⟨a, ha, b, -, rfl⟩
    simp only [AddSubmonoid.coe_bot, hzero a ha, zero_mul, Set.mem_singleton_iff]
  have h3 := (AddSubmonoid.closure_le.2 hsub) h2
  simp only [AddSubmonoid.mem_bot, one_ne_zero] at h3

end GradedRing
