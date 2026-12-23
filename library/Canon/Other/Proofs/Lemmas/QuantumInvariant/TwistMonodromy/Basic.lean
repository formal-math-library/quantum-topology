import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Twist monodromy of the four-punctured sphere in colour one

On the two-dimensional state space of the sphere with four points of colour one, the Dehn twists
along the two standard curves act, up to scalars and in a suitable basis, by the triangular
matrices `horizontal p` and `vertical p`, where `p = A⁻⁴`. A word in the twists acts by the value
of `monodromy p`. At `p = -1` the two matrices are integral shears.

## Main definitions

* `Canon.TwistMonodromy.monodromy`: the matrix of a word in the two twists.
-/

noncomputable section

open Matrix

namespace Canon.TwistMonodromy

variable {R S : Type*} [CommRing R] [CommRing S]

/-- The matrix of the twist along the first curve. -/
def horizontal (p : Rˣ) : GL (Fin 2) R where
  val := !![(p : R) ^ 2, 1; 0, 1]
  inv := !![(↑p⁻¹ : R) ^ 2, -(↑p⁻¹ : R) ^ 2; 0, 1]
  val_inv := by
    have h : (p : R) ^ 2 * (↑p⁻¹ : R) ^ 2 = 1 := by simp [← mul_pow]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [h]
  inv_val := by
    have h : (↑p⁻¹ : R) ^ 2 * (p : R) ^ 2 = 1 := by simp [← mul_pow]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [h]

/-- The matrix of the twist along the second curve. -/
def vertical (p : Rˣ) : GL (Fin 2) R where
  val := !![1, 0; (p : R) * (1 - p) ^ 2, (p : R) ^ 2]
  inv := !![1, 0; -((↑p⁻¹ : R) * (1 - p) ^ 2), (↑p⁻¹ : R) ^ 2]
  val_inv := by
    have h : (p : R) ^ 2 * (↑p⁻¹ : R) ^ 2 = 1 := by simp [← mul_pow]
    have h' : (p : R) * ↑p⁻¹ = 1 := by simp
    ext i j
    fin_cases i <;> fin_cases j <;> simp [h]
    linear_combination -((p : R) * (1 - p) ^ 2) * h'
  inv_val := by
    have h : (↑p⁻¹ : R) ^ 2 * (p : R) ^ 2 = 1 := by simp [← mul_pow]
    have h' : (↑p⁻¹ : R) * p = 1 := by simp
    ext i j
    fin_cases i <;> fin_cases j <;> simp [h]
    linear_combination ((↑p⁻¹ : R) * (1 - p) ^ 2) * h'

/-- The matrix of a word in the two twists, `false` standing for the first one. -/
def monodromy (p : Rˣ) : FreeGroup Bool →* GL (Fin 2) R :=
  FreeGroup.lift fun b => bif b then vertical p else horizontal p

/-- The monodromy of the first generator is the first twist matrix. -/
@[simp]
theorem monodromy_of_false (p : Rˣ) :
    monodromy p (FreeGroup.of false) = horizontal p :=
  FreeGroup.lift_apply_of

/-- The monodromy of the second generator is the second twist matrix. -/
@[simp]
theorem monodromy_of_true (p : Rˣ) : monodromy p (FreeGroup.of true) = vertical p :=
  FreeGroup.lift_apply_of

/-- The monodromy commutes with ring homomorphisms. -/
theorem map_monodromy (f : R →+* S) (p : Rˣ) (w : FreeGroup Bool) :
    GeneralLinearGroup.map f (monodromy p w) = monodromy (Units.map (f : R →* S) p) w := by
  refine DFunLike.congr_fun (f := (GeneralLinearGroup.map f).comp (monodromy p))
    (FreeGroup.ext_hom _ _ fun b => ?_) w
  cases b <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [horizontal, vertical]

end Canon.TwistMonodromy

end
