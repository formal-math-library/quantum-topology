import Canon.RepresentationTheory.QuantumGroup.RootOfUnity.Representation
import Mathlib.RingTheory.Polynomial.Basic

noncomputable section

namespace WeightGradedWidening

open Polynomial

/-- Auxiliary: the grading of an `R`-module `V` concentrated in one degree `d`: `V_d = V` and
`V_ν = 0` for `ν ≠ d`.
See more: Andersen–Jantzen–Soergel, Representations of quantum groups at a p-th root of unity and
of semisimple groups in characteristic p, §2.3, (C)-(D), p. 20.
Catalogue: rt-def-category-x-graded-u-p-modules. -/
def concentrated (R V : Type*) [CommRing R] [AddCommGroup V] [Module R V] (d : ℤ) (ν : ℤ) :
    Submodule R V :=
  if ν = d then ⊤ else ⊥

/-- Auxiliary: a grading concentrated in one degree is a direct sum decomposition.
See more: Andersen–Jantzen–Soergel, Representations of quantum groups at a p-th root of unity and
of semisimple groups in characteristic p, §2.3, (C)-(D), p. 20.
Catalogue: rt-def-category-x-graded-u-p-modules. -/
theorem concentrated_isInternal (R V : Type*) [CommRing R] [AddCommGroup V] [Module R V]
    (d : ℤ) : DirectSum.IsInternal (concentrated R V d) := by
  refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top ?_ ?_
  · intro i
    by_cases hi : i = d
    · subst hi
      have h : (⨆ j, ⨆ (_ : j ≠ i), concentrated R V i j) = ⊥ :=
        iSup₂_eq_bot.2 fun j hj => by simp [concentrated, hj]
      rw [h]
      exact disjoint_bot_right
    · simp [concentrated, hi]
  · exact eq_top_iff.2 (le_iSup_of_le d (by simp [concentrated]))

/-- Auxiliary: the decomposition of a grading concentrated in one degree.
See more: Andersen–Jantzen–Soergel, Representations of quantum groups at a p-th root of unity and
of semisimple groups in characteristic p, §2.3, (C)-(D), p. 20.
Catalogue: rt-def-category-x-graded-u-p-modules. -/
instance concentrated_decomposition (R V : Type*) [CommRing R] [AddCommGroup V] [Module R V]
    (d : ℤ) : DirectSum.Decomposition (concentrated R V d) :=
  (concentrated_isInternal R V d).chooseDecomposition

/-- Auxiliary: an algebra placed in degree `0` is graded.
See more: Andersen–Jantzen–Soergel, Representations of quantum groups at a p-th root of unity and
of semisimple groups in characteristic p, §2.3, (C)-(D), p. 20.
Catalogue: rt-def-category-x-graded-u-p-modules. -/
instance concentrated_gradedMonoid (R U : Type*) [CommRing R] [Ring U] [Algebra R U] :
    SetLike.GradedMonoid (concentrated R U 0) where
  one_mem := by simp [concentrated]
  mul_mem := by
    intro i j a b ha hb
    by_cases hi : i = 0
    · by_cases hj : j = 0
      · simp [concentrated, hi, hj]
      · simp only [concentrated, hj, if_false, Submodule.mem_bot] at hb
        simp [hb]
    · simp only [concentrated, hi, if_false, Submodule.mem_bot] at ha
      simp [ha]

/-- Auxiliary: an algebra placed in degree `0` is a graded algebra.
See more: Andersen–Jantzen–Soergel, Representations of quantum groups at a p-th root of unity and
of semisimple groups in characteristic p, §2.3, (C)-(D), p. 20.
Catalogue: rt-def-category-x-graded-u-p-modules. -/
instance concentrated_gradedAlgebra (R U : Type*) [CommRing R] [Ring U] [Algebra R U] :
    GradedAlgebra (concentrated R U 0) :=
  { concentrated_gradedMonoid R U, concentrated_decomposition R U 0 with }

/-- Auxiliary: an algebra placed in degree `0` acts gradedly on a module placed in any one
degree.
See more: Andersen–Jantzen–Soergel, Representations of quantum groups at a p-th root of unity and
of semisimple groups in characteristic p, §2.3, (C)-(D), p. 20.
Catalogue: rt-def-category-x-graded-u-p-modules. -/
instance concentrated_gradedSMul (R U V : Type*) [CommRing R] [Ring U] [Algebra R U]
    [AddCommGroup V] [Module R V] [Module U V] (d : ℤ) :
    SetLike.GradedSMul (concentrated R U 0) (concentrated R V d) where
  smul_mem := by
    intro i j a x ha hx
    by_cases hi : i = 0
    · subst hi
      rw [vadd_eq_add, zero_add]
      by_cases hj : j = d
      · simp [concentrated, hj]
      · simp only [concentrated, hj, if_false, Submodule.mem_bot] at hx ⊢
        simp [hx]
    · simp only [concentrated, hi, if_false, Submodule.mem_bot] at ha
      simp [ha]

/-- The augmentation characters `χ ν = π : ℚ[H] → ℚ`, `H ↦ 0`, the same at every weight `ν`
(a free family, not the printed one).
See more: Andersen–Jantzen–Soergel, Representations of quantum groups at a p-th root of unity and
of semisimple groups in characteristic p, §2.3, (D), p. 20.
Catalogue: rt-def-category-x-graded-u-p-modules. -/
def augChar (_ν : ℤ) : (⊤ : Subalgebra ℚ ℚ[X]) →ₐ[ℚ] ℚ :=
  (aeval (0 : ℚ)).comp (⊤ : Subalgebra ℚ ℚ[X]).val

/-- The characters of the printed shape, Case 1, rank one, here over `ℚ`: `χ ν = π ∘ ν̃` with
`ν̃ H = H + ν`, i.e. evaluation
at `ν`.
See more: Andersen–Jantzen–Soergel, Representations of quantum groups at a p-th root of unity and
of semisimple groups in characteristic p, §2.1, (D), and §2.3, (D), p. 20.
Catalogue: rt-def-category-x-graded-u-p-modules. -/
def printedChar (ν : ℤ) : (⊤ : Subalgebra ℚ ℚ[X]) →ₐ[ℚ] ℚ :=
  (aeval (ν : ℚ)).comp (⊤ : Subalgebra ℚ ℚ[X]).val

/-- The object `ℚ[H] ⧸ (H)`, placed in degree `1`, of the graded modules over `U = ℚ[H]` (graded
in degree `0`).
See more: Andersen–Jantzen–Soergel, Representations of quantum groups at a p-th root of unity and
of semisimple groups in characteristic p, §2.3, (C)-(D), p. 20.
Catalogue: rt-def-category-x-graded-u-p-modules. -/
def augModule : GradedModuleCat.{0} (concentrated ℚ ℚ[X] 0) where
  carrier := ℚ[X] ⧸ Ideal.span {(X : ℚ[X])}
  grading := concentrated ℚ _ 1

/-- The object `ℚ[H] ⧸ (H - 1)`, placed in degree `1`: `H` acts by `1`.
See more: Andersen–Jantzen–Soergel, Representations of quantum groups at a p-th root of unity and
of semisimple groups in characteristic p, §2.3, (C)-(D), p. 20.
Catalogue: rt-def-category-x-graded-u-p-modules. -/
def shiftModule : GradedModuleCat.{0} (concentrated ℚ ℚ[X] 0) where
  carrier := ℚ[X] ⧸ Ideal.span {(X - C 1 : ℚ[X])}
  grading := concentrated ℚ _ 1

/-- The instance, on the grading: with the free constant character `χ ν = π`, the grading of
`ℚ[H] ⧸ (H)` placed in degree `1` is a weight grading.
See more: Andersen–Jantzen–Soergel, Representations of quantum groups at a p-th root of unity and
of semisimple groups in characteristic p, §2.3, (D), p. 20.
Catalogue: rt-def-category-x-graded-u-p-modules. -/
theorem isWeightGrading_augChar :
    Module.IsWeightGrading (⊤ : Subalgebra ℚ ℚ[X]) augChar
      (concentrated ℚ (ℚ[X] ⧸ Ideal.span {(X : ℚ[X])}) 1) := by
  intro ν x _ h
  obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [← Ideal.Quotient.mk_eq_mk, ← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_smul,
    Submodule.Quotient.eq, Ideal.mem_span_singleton, smul_eq_mul, Polynomial.smul_eq_C_mul,
    ← sub_mul]
  refine dvd_mul_of_dvd_left ?_ g
  simpa only [augChar, AlgHom.coe_comp, Subalgebra.coe_val, Function.comp_apply,
    Polynomial.coe_aeval_eq_eval, Polynomial.coeff_zero_eq_eval_zero]
    using Polynomial.X_dvd_sub_C (p := (h : ℚ[X]))

/-- The instance: with the free constant character `χ ν = π`, `ℚ[H] ⧸ (H)` in degree `1` lies in
the category `GradedModuleCat.weightGraded`.
See more: Andersen–Jantzen–Soergel, Representations of quantum groups at a p-th root of unity and
of semisimple groups in characteristic p, §2.3, (C)-(D), p. 20.
Catalogue: rt-def-category-x-graded-u-p-modules. -/
theorem augModule_mem_weightGraded :
    GradedModuleCat.weightGraded (concentrated ℚ ℚ[X] 0) ⊤ augChar augModule :=
  isWeightGrading_augChar

/-- The instance is not degenerate: the degree-`1` piece of `ℚ[H] ⧸ (H)` is not zero.
See more: Andersen–Jantzen–Soergel, Representations of quantum groups at a p-th root of unity and
of semisimple groups in characteristic p, §2.3, (C)-(D), p. 20.
Catalogue: rt-def-category-x-graded-u-p-modules. -/
theorem augModule_grading_one_ne_bot :
    concentrated ℚ (ℚ[X] ⧸ Ideal.span {(X : ℚ[X])}) 1 1 ≠ ⊥ := by
  have hI : Ideal.span {(X : ℚ[X])} ≠ ⊤ :=
    fun h => Polynomial.not_isUnit_X (Ideal.span_singleton_eq_top.1 h)
  have : Nontrivial (ℚ[X] ⧸ Ideal.span {(X : ℚ[X])}) := Ideal.Quotient.nontrivial_iff.2 hI
  rw [concentrated, if_pos rfl]
  exact top_ne_bot

/-- The printed assumption fails at the instance: its character at the weight `1` is not the
printed one, `π ≠ π ∘ 1̃` (at `H`: `0 ≠ 1`).
See more: Andersen–Jantzen–Soergel, Representations of quantum groups at a p-th root of unity and
of semisimple groups in characteristic p, §2.3, (D), p. 20.
Catalogue: rt-def-category-x-graded-u-p-modules. -/
theorem augChar_one_ne_printedChar : augChar 1 ≠ printedChar 1 := by
  intro h
  have h1 := congrArg (fun φ => φ ⟨X, Algebra.mem_top⟩) h
  simp [augChar, printedChar] at h1

/-- With the characters as we read them in the source, the same module is not in the category: `H` acts on it by `0`,
not by `1`.
See more: Andersen–Jantzen–Soergel, Representations of quantum groups at a p-th root of unity and
of semisimple groups in characteristic p, §2.3, (C)-(D), p. 20.
Catalogue: rt-def-category-x-graded-u-p-modules. -/
theorem augModule_not_mem_printed :
    ¬ GradedModuleCat.weightGraded (concentrated ℚ ℚ[X] 0) ⊤ printedChar augModule := by
  intro hw
  have hw' : Module.IsWeightGrading (⊤ : Subalgebra ℚ ℚ[X]) printedChar
      (concentrated ℚ (ℚ[X] ⧸ Ideal.span {(X : ℚ[X])}) 1) := hw
  have h1 := hw' 1 (Ideal.Quotient.mk _ 1)
    (by rw [concentrated, if_pos rfl]; exact Submodule.mem_top) ⟨X, Algebra.mem_top⟩
  rw [← Ideal.Quotient.mk_eq_mk, ← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_smul,
    Submodule.Quotient.eq, Ideal.mem_span_singleton, smul_eq_mul, Polynomial.smul_eq_C_mul,
    ← sub_mul, mul_one] at h1
  simp only [printedChar, AlgHom.coe_comp, Subalgebra.coe_val, Function.comp_apply,
    Polynomial.aeval_X, Int.cast_one, map_one] at h1
  rw [Polynomial.X_dvd_iff, Polynomial.coeff_sub, Polynomial.coeff_X_zero,
    Polynomial.coeff_one_zero] at h1
  norm_num at h1

/-- The printed case back: with the printed characters, `ℚ[H] ⧸ (H - 1)` in degree `1` lies in the
category.
See more: Andersen–Jantzen–Soergel, Representations of quantum groups at a p-th root of unity and
of semisimple groups in characteristic p, §2.3, (C)-(D), p. 20.
Catalogue: rt-def-category-x-graded-u-p-modules. -/
theorem shiftModule_mem_printed :
    GradedModuleCat.weightGraded (concentrated ℚ ℚ[X] 0) ⊤ printedChar shiftModule := by
  show Module.IsWeightGrading (⊤ : Subalgebra ℚ ℚ[X]) printedChar
    (concentrated ℚ (ℚ[X] ⧸ Ideal.span {(X - C 1 : ℚ[X])}) 1)
  intro ν x hx h
  by_cases hν : ν = 1
  · subst hν
    obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [← Ideal.Quotient.mk_eq_mk, ← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_smul,
      Submodule.Quotient.eq, Ideal.mem_span_singleton, smul_eq_mul, Polynomial.smul_eq_C_mul,
      ← sub_mul]
    refine dvd_mul_of_dvd_left ?_ g
    simpa only [printedChar, AlgHom.coe_comp, Subalgebra.coe_val, Function.comp_apply,
      Polynomial.coe_aeval_eq_eval, Int.cast_one] using
      Polynomial.X_sub_C_dvd_sub_C_eval (a := (1 : ℚ)) (p := (h : ℚ[X]))
  · have hx0 : x = 0 := by
      have hx' : x ∈ concentrated ℚ _ 1 ν := hx
      simpa [concentrated, hν] using hx'
    simp [hx0]

end WeightGradedWidening
