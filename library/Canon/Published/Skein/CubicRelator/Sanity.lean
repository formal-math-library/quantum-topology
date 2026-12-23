/-
Tests for the cubic relator.
-/
import Canon.Published.Skein.CubicRelator
import Canon.Skein.Torus.CyclicCommutator
import Canon.Skein.TorusGenerators.Sanity
import Mathlib.Data.Rat.Cast.Defs
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum

/-!
# Tests for the cubic relator

The relator vanishes on the three generators of the skein algebra of the torus; at `A = -1` it is
the trace of a commutator, less `2`; it is central when the cyclic commutator relations hold; and it
has computed values.
-/

namespace Published.Skein.CubicRelatorTests

variable {R B : Type*} [CommRing R] [Ring B] [Algebra R B]

/-- The relator of the classes of the curves of slopes `(1, 0)`, `(0, 1)` and `(1, 1)` is zero in the
skein algebra of the torus. -/
theorem cubicRelator_torus (R : Type*) [CommRing R] (A : Rˣ) :
    cubicRelator A
      ![_root_.Skein.torusY R A, _root_.Skein.torusX R A, _root_.Skein.torusZ R A] = 0 := by
  have := _root_.Skein.TorusGeneratorsSanity.torus_cubic_relation R A
  rwa [← Algebra.algebraMap_eq_smul_one] at this

/-- At `A = -1`, on the negative traces of `g`, `h` and `g h` for two matrices `g` and `h` of
determinant one, the relator is the trace of their commutator, less `2`. -/
theorem cubicRelator_trace (g h : Matrix (Fin 2) (Fin 2) R) (hg : g.det = 1) (hh : h.det = 1) :
    cubicRelator (-1 : Rˣ) ![-g.trace, -h.trace, -(g * h).trace] =
      (g * h * g.adjugate * h.adjugate).trace - 2 := by
  rw [Matrix.det_fin_two] at hg hh
  simp only [cubicRelator, Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two,
    Matrix.adjugate_fin_two, Matrix.of_apply, Matrix.cons_val, smul_eq_mul, Algebra.algebraMap_self,
    RingHom.id_apply, inv_neg, inv_one, Units.val_neg, Units.val_one]
  linear_combination (-(h 0 0 + h 1 1) ^ 2 + 2 * (h 0 0 * h 1 1 - h 0 1 * h 1 0)) * hg +
    (-(g 0 0 + g 1 1) ^ 2 + 2) * hh

/-- If the cyclic commutator relations hold, the relator does not change when the three elements are
rotated. -/
theorem cubicRelator_rotate (A : Rˣ) {t : Fin 3 → B}
    (ht : _root_.Skein.cyclicCommutatorRelators A t ⊆ {0}) :
    cubicRelator A (fun i => t (i + 1)) = cubicRelator A t := by
  have h₀ := ht ⟨0, rfl⟩
  have h₂ := ht ⟨2, rfl⟩
  rw [Set.mem_singleton_iff] at h₀ h₂
  have h : cubicRelator A t - cubicRelator A (fun i => t (i + 1)) =
      t 1 * ((A : R) • (t 2 * t 0) - (↑A⁻¹ : R) • (t 0 * t 2) -
          ((A : R) ^ 2 - (↑A⁻¹ : R) ^ 2) • t 1) -
        ((A : R) • (t 0 * t 1) - (↑A⁻¹ : R) • (t 1 * t 0) -
          ((A : R) ^ 2 - (↑A⁻¹ : R) ^ 2) • t 2) * t 2 := by
    simp only [cubicRelator, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, pow_two, zero_add,
      Fin.reduceAdd, mul_assoc]
    module
  rw [← sub_eq_zero, ← neg_sub, h, neg_eq_zero]
  exact (congrArg₂ (fun u v => t 1 * u - v * t 2) h₂ h₀).trans (by simp)

/-- If the cyclic commutator relations hold, the relator commutes with the first element. -/
theorem commute_cubicRelator_zero (A : Rˣ) {t : Fin 3 → B}
    (ht : _root_.Skein.cyclicCommutatorRelators A t ⊆ {0}) :
    Commute (cubicRelator A t) (t 0) := by
  have h₀ := ht ⟨0, rfl⟩
  have h₂ := ht ⟨2, rfl⟩
  rw [Set.mem_singleton_iff] at h₀ h₂
  have h (u v : B)
      (hu : u = (A : R) • (t 0 * t 1) - (↑A⁻¹ : R) • (t 1 * t 0) -
        ((A : R) ^ 2 - (↑A⁻¹ : R) ^ 2) • t 2)
      (hv : v = (A : R) • (t 2 * t 0) - (↑A⁻¹ : R) • (t 0 * t 2) -
        ((A : R) ^ 2 - (↑A⁻¹ : R) ^ 2) • t 1) :
      cubicRelator A t * t 0 - t 0 * cubicRelator A t =
        (A : R) • (t 2 * v - u * t 1) + (↑A⁻¹ : R) • (v * t 2 - t 1 * u) + t 0 * u * t 2 -
          t 0 * t 1 * v := by
    simp only [hu, hv, cubicRelator, mul_sub, sub_mul, mul_add, add_mul, mul_smul_comm,
      smul_mul_assoc, pow_two, mul_assoc, Algebra.algebraMap_eq_smul_one, mul_one, one_mul]
    module
  exact sub_eq_zero.1 ((h 0 0 h₀.symm h₂.symm).trans (by simp))

/-- If the cyclic commutator relations hold, the relator commutes with all three elements. -/
theorem commute_cubicRelator (A : Rˣ) {t : Fin 3 → B}
    (ht : _root_.Skein.cyclicCommutatorRelators A t ⊆ {0}) (i : Fin 3) :
    Commute (cubicRelator A t) (t i) := by
  have hr (s : Fin 3 → B) (hs : _root_.Skein.cyclicCommutatorRelators A s ⊆ {0}) :
      _root_.Skein.cyclicCommutatorRelators A (fun i => s (i + 1)) ⊆ {0} := by
    rintro _ ⟨i, rfl⟩
    fin_cases i
    exacts [hs ⟨1, rfl⟩, hs ⟨2, rfl⟩, hs ⟨0, rfl⟩]
  have h₁ := commute_cubicRelator_zero A (hr t ht)
  have h₂ := commute_cubicRelator_zero A (hr _ (hr t ht))
  rw [cubicRelator_rotate A (hr t ht)] at h₂
  rw [cubicRelator_rotate A ht] at h₁ h₂
  fin_cases i
  exacts [commute_cubicRelator_zero A ht, h₁, h₂]

/-- A value over the rational numbers. -/
theorem cubicRelator_two :
    cubicRelator (Units.mk0 (2 : ℚ) two_ne_zero) ![(1 : ℚ), 2, 3] = 41 / 2 := by
  simp only [cubicRelator, Matrix.cons_val, Units.val_mk0, Units.val_inv_eq_inv_val, smul_eq_mul,
    Algebra.algebraMap_self, RingHom.id_apply]
  norm_num

end Published.Skein.CubicRelatorTests
