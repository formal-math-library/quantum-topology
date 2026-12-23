import Canon.RingTheory.HopfAlgebra.Grouplike
import Mathlib.Algebra.Algebra.Hom.Rat
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.PowerSeries.Inverse

open GradedAlgebra Polynomial

universe u

namespace GradedAlgebra.Sanity

section TrivialGrading

variable (R : Type u) (A : Type u) [CommRing R] [Ring A] [Algebra R A]

/-- The trivial grading of `A`: everything in degree `0`. -/
def trivialGrading : ℕ → Submodule R A := fun n => if n = 0 then ⊤ else ⊥

/-- The trivial grading is `⊤` in degree `0`. -/
theorem trivialGrading_zero : trivialGrading R A 0 = ⊤ := if_pos rfl

/-- The trivial grading vanishes in positive degrees. -/
theorem trivialGrading_eq_bot {n : ℕ} (hn : n ≠ 0) : trivialGrading R A n = ⊥ := if_neg hn

/-- The trivial grading is multiplicative. -/
instance : SetLike.GradedMonoid (trivialGrading R A) where
  one_mem := by rw [trivialGrading_zero]; exact Submodule.mem_top
  mul_mem i j a b ha hb := by
    by_cases hi : i = 0
    · by_cases hj : j = 0
      · subst hi hj; rw [trivialGrading_zero]; exact Submodule.mem_top
      · rw [trivialGrading_eq_bot R A hj, Submodule.mem_bot] at hb
        rw [hb, mul_zero]; exact zero_mem _
    · rw [trivialGrading_eq_bot R A hi, Submodule.mem_bot] at ha
      rw [ha, zero_mul]; exact zero_mem _

/-- `A` is the direct sum of its trivial grading. -/
theorem trivialGrading_isInternal : DirectSum.IsInternal (trivialGrading R A) := by
  refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top ?_
    (eq_top_iff.mpr (le_iSup_of_le 0 (trivialGrading_zero R A).ge))
  refine iSupIndep_def.mpr fun i => ?_
  by_cases hi : i = 0
  · subst hi
    refine disjoint_bot_right.mono_right (iSup₂_le fun j hj => ?_)
    rw [trivialGrading_eq_bot R A hj]
  · rw [trivialGrading_eq_bot R A hi]; exact disjoint_bot_left

/-- `A`, trivially graded, as a graded algebra. -/
noncomputable instance : GradedAlgebra (trivialGrading R A) :=
  DirectSum.IsInternal.gradedAlgebra (R := R) (A := A) (M := trivialGrading R A)
    (trivialGrading_isInternal R A)

end TrivialGrading

/-- The ground ring `R`, trivially graded and augmented by `ε = id`, has
`ε⁻¹(1) ∩ R₀ = {1}`, the trivial group, so it is grouplike.
Catalogue: ht-def-grouplike-algebra. -/
theorem ground_ring (R : Type u) [CommRing R] :
    augmentationFiberOne (trivialGrading R R) (AlgHom.id R R) = ⊥ ∧
      IsGrouplike (trivialGrading R R) (AlgHom.id R R) := by
  have h : augmentationFiberOne (trivialGrading R R) (AlgHom.id R R) = ⊥ := by
    ext a
    simp [trivialGrading_zero]
  refine ⟨h, fun a ha => ?_⟩
  rw [h, Submonoid.mem_bot] at ha
  subst ha
  exact ⟨1, one_mem _, one_mul 1, one_mul 1⟩

/-- Non-instance: the polynomial ring `ℚ[x]` with `x` in degree `0` and augmentation `x ↦ 0` is not
grouplike: `1 + x` has degree `0` and augmentation `1` but is not invertible (evaluate at `-1`).
Catalogue: ht-def-grouplike-algebra. -/
theorem not_isGrouplike_polynomial :
    ¬ IsGrouplike (trivialGrading ℚ ℚ[X]) (Polynomial.aeval (0 : ℚ)) := by
  intro h
  obtain ⟨b, -, hb, -⟩ := h (1 + X) (by simp [trivialGrading_zero])
  have := congrArg (Polynomial.eval (-1 : ℚ)) hb
  simp at this

/-- Grouplike with a non-trivial group: the power series ring `ℚ⟦x⟧`, trivially graded, with the
constant coefficient as augmentation, is grouplike (a power series with constant coefficient `1`
is invertible), and `1 + x ≠ 1` lies in its group `ε⁻¹(1)`.
Catalogue: ht-def-grouplike-algebra. -/
theorem isGrouplike_powerSeries :
    IsGrouplike (trivialGrading ℚ (PowerSeries ℚ))
        (PowerSeries.constantCoeff : PowerSeries ℚ →+* ℚ).toRatAlgHom ∧
      (1 + PowerSeries.X : PowerSeries ℚ) ∈ augmentationFiberOne (trivialGrading ℚ (PowerSeries ℚ))
        (PowerSeries.constantCoeff : PowerSeries ℚ →+* ℚ).toRatAlgHom ∧
      (1 + PowerSeries.X : PowerSeries ℚ) ≠ 1 := by
  refine ⟨fun a ha => ?_, by simp [trivialGrading_zero], by simp [PowerSeries.X_ne_zero]⟩
  have ha1 : PowerSeries.constantCoeff a = 1 := by
    simpa [trivialGrading_zero] using ha
  have ha0 : PowerSeries.constantCoeff a ≠ 0 := by rw [ha1]; exact one_ne_zero
  exact ⟨a⁻¹, by simp [trivialGrading_zero, PowerSeries.constantCoeff_inv, ha1],
    PowerSeries.mul_inv_cancel a ha0, PowerSeries.inv_mul_cancel a ha0⟩

attribute [local instance] MvPolynomial.gradedAlgebra

/-- Connected case: `ℚ[x] = MvPolynomial Unit ℚ` with its standard grading (`x` in degree `1`) and
augmentation `x ↦ 0` has `A₀ ∩ ε⁻¹(1) = {1}`, so it is grouplike, although `1 + x`, of mixed degree,
has augmentation `1` and is not invertible.
Catalogue: ht-def-grouplike-algebra. -/
theorem augmentationFiberOne_mvPolynomial :
    augmentationFiberOne (MvPolynomial.homogeneousSubmodule Unit ℚ)
        (MvPolynomial.aeval fun _ => (0 : ℚ)) = ⊥ ∧
      IsGrouplike (MvPolynomial.homogeneousSubmodule Unit ℚ)
        (MvPolynomial.aeval fun _ => (0 : ℚ)) := by
  have h : augmentationFiberOne (MvPolynomial.homogeneousSubmodule Unit ℚ)
      (MvPolynomial.aeval fun _ => (0 : ℚ)) = ⊥ := by
    ext a
    refine ⟨fun ha => ?_, fun ha => ?_⟩
    · rw [mem_augmentationFiberOne, MvPolynomial.mem_homogeneousSubmodule] at ha
      have hC := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp
        ((MvPolynomial.totalDegree_zero_iff_isHomogeneous Unit).mpr ha.1)
      have h1 := ha.2
      rw [hC, MvPolynomial.aeval_C, Algebra.algebraMap_self, RingHom.id_apply] at h1
      rw [Submonoid.mem_bot, hC, h1, map_one]
    · rw [Submonoid.mem_bot] at ha
      rw [ha]
      exact one_mem _
  refine ⟨h, fun a ha => ?_⟩
  rw [h, Submonoid.mem_bot] at ha
  subst ha
  exact ⟨1, one_mem _, one_mul 1, one_mul 1⟩

end GradedAlgebra.Sanity

namespace GradedAlgebra.Sanity

attribute [local instance] MvPolynomial.weightedGradedAlgebra MvPolynomial.gradedAlgebra

/-- Non-instance: `ℚ[x] = MvPolynomial Unit ℚ`, graded by the weight `0` (everything in degree
`0`), augmented by `x ↦ 0`, is not grouplike: `1 + x` has degree `0` and augmentation `1` but is
not invertible (evaluate at `-1`).
Catalogue: ht-def-grouplike-algebra. -/
theorem not_isGrouplike_weightedMvPolynomial :
    ¬ IsGrouplike (MvPolynomial.weightedHomogeneousSubmodule ℚ (0 : Unit → ℕ))
      (MvPolynomial.aeval fun _ => (0 : ℚ)) := by
  intro h
  have hmem : 1 + MvPolynomial.X () ∈ augmentationFiberOne
      (MvPolynomial.weightedHomogeneousSubmodule ℚ (0 : Unit → ℕ))
      (MvPolynomial.aeval fun _ => (0 : ℚ)) := by
    refine ⟨?_, by simp⟩
    rw [MvPolynomial.mem_weightedHomogeneousSubmodule]
    exact (MvPolynomial.isWeightedHomogeneous_one ℚ _).add
      (MvPolynomial.isWeightedHomogeneous_X ℚ _ ())
  obtain ⟨b, -, hb, -⟩ := h _ hmem
  have := congrArg (MvPolynomial.eval fun _ => (-1 : ℚ)) hb
  simp at this

/-- Grouplike with a non-trivial group: `ℚ⟦x⟧[y] = MvPolynomial Unit ℚ⟦x⟧` with `y` in degree
`1`, graded as a `ℚ`-algebra, augmented by `y ↦ 0` followed by the constant coefficient, has
degree-`0` part the constants `ℚ⟦x⟧`; a constant of augmentation `1` is invertible with inverse a
constant of augmentation `1`, so it is grouplike, and `1 + x ≠ 1` lies in its group `ε⁻¹(1) ∩ A₀`.
Catalogue: ht-def-grouplike-algebra. -/
theorem isGrouplike_mvPolynomial_powerSeries :
    IsGrouplike (fun n => (MvPolynomial.homogeneousSubmodule Unit (PowerSeries ℚ) n).restrictScalars ℚ)
        ((PowerSeries.constantCoeff : PowerSeries ℚ →+* ℚ).comp
          (MvPolynomial.eval fun _ => (0 : PowerSeries ℚ))).toRatAlgHom ∧
      (MvPolynomial.C (1 + PowerSeries.X) : MvPolynomial Unit (PowerSeries ℚ)) ∈
        augmentationFiberOne
          (fun n => (MvPolynomial.homogeneousSubmodule Unit (PowerSeries ℚ) n).restrictScalars ℚ)
          ((PowerSeries.constantCoeff : PowerSeries ℚ →+* ℚ).comp
            (MvPolynomial.eval fun _ => (0 : PowerSeries ℚ))).toRatAlgHom ∧
      (MvPolynomial.C (1 + PowerSeries.X) : MvPolynomial Unit (PowerSeries ℚ)) ≠ 1 := by
  refine ⟨fun a ha => ?_, ⟨?_, by simp⟩, ?_⟩
  · obtain ⟨ha0, ha1⟩ := ha
    rw [Submodule.restrictScalars_mem, MvPolynomial.mem_homogeneousSubmodule] at ha0
    have hC := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp
      ((MvPolynomial.totalDegree_zero_iff_isHomogeneous Unit).mpr ha0)
    set s := MvPolynomial.coeff 0 a
    have hs : PowerSeries.constantCoeff s = 1 := by
      rw [hC] at ha1; simpa using ha1
    have hs0 : PowerSeries.constantCoeff s ≠ 0 := by rw [hs]; exact one_ne_zero
    refine ⟨MvPolynomial.C s⁻¹, ⟨?_, ?_⟩, ?_, ?_⟩
    · rw [Submodule.restrictScalars_mem, MvPolynomial.mem_homogeneousSubmodule]
      exact MvPolynomial.isHomogeneous_C _ _
    · simp [PowerSeries.constantCoeff_inv, hs]
    · rw [hC, ← map_mul, PowerSeries.mul_inv_cancel s hs0, map_one]
    · rw [hC, ← map_mul, PowerSeries.inv_mul_cancel s hs0, map_one]
  · rw [Submodule.restrictScalars_mem, MvPolynomial.mem_homogeneousSubmodule]
    exact MvPolynomial.isHomogeneous_C _ _
  · rw [Ne, ← map_one MvPolynomial.C, MvPolynomial.C_inj]
    simp [PowerSeries.X_ne_zero]

end GradedAlgebra.Sanity
