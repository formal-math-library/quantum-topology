import Canon.Lemmas.Links2.SymmetricFunction.Omega
import Canon.Published2.SymmetricFunction.Omega
import Canon.SymmetricFunction.PowerSum

/-!
# Tests of the elementary functions and of the involution

* The elementary functions: `e₁ = h₁`, `e₂ = h₁ ^ 2 - h₂`, and the elementary symmetric polynomials
  as their values in finitely many variables.
* The involution exchanges the elementary and the complete functions and is its own inverse.
* It sends the Schur function of a diagram to that of the transposed diagram, and the power sum `p₂`
  to `-p₂`. It is not the identity.
-/

namespace Published2.SymmetricFunction.OmegaSanity

open MvPolynomial

variable (R : Type*) [CommRing R]

/-- The first elementary functions. -/
theorem elementary_values : elementary R 0 = 1 ∧ elementary R 1 = X 0 ∧
    elementary R 2 = X 0 ^ 2 - X 1 := by
  refine ⟨Matrix.det_fin_zero, ?_, ?_⟩
  · simp [elementary, SymmetricFunction.complete]
  · simp [elementary, SymmetricFunction.complete, Matrix.det_fin_two, sq]

/-- In `N` variables `e_k` is the elementary symmetric polynomial. -/
theorem elementary_esymm (N k : ℕ) : SymmetricFunctionRing.proj N
    (SymmetricFunctionRing.ofComplete R (elementary R k)) = esymm (Fin N) R k :=
  proj_ofComplete_elementary R N k

/-- The complete and the elementary functions are exchanged. -/
theorem omega_exchange (k : ℕ) : omega R (SymmetricFunction.complete R (k : ℕ)) = elementary R k ∧
    omega R (elementary R k) = SymmetricFunction.complete R (k : ℕ) :=
  ⟨omega_complete R k, omega_elementary R k⟩

/-- The map is its own inverse. -/
theorem involutive_omega : Function.Involutive (omega R) :=
  omega_omega R

/-- The Schur function of a diagram goes to that of the transposed diagram. -/
theorem omega_schur_transpose (μ : YoungDiagram) :
    omega R (SymmetricFunction.schur R μ) = SymmetricFunction.schur R μ.transpose :=
  omega_schur R μ

/-- The images of `h₁` and `h₂`. -/
theorem omega_values : omega R (X 0) = X 0 ∧ omega R (X 1) = X 0 ^ 2 - X 1 :=
  ⟨(aeval_X _ 0).trans (elementary_values R).2.1, (aeval_X _ 1).trans (elementary_values R).2.2⟩

/-- The function `h₂` is not fixed. -/
theorem omega_two_ne : omega ℤ (X 1) ≠ X 1 := by
  rw [(omega_values ℤ).2]
  intro h
  have h2 := congrArg (eval fun i => if i = 0 then (1 : ℤ) else 0) h
  simp at h2

/-- The power sum `p₂` changes its sign. -/
theorem omega_powerSum_two :
    omega R (SymmetricFunction.powerSum R 2) = -SymmetricFunction.powerSum R 2 := by
  have hp : SymmetricFunction.powerSum R 2 = 2 * X 1 - X 0 ^ 2 := by
    rw [SymmetricFunction.powerSum, Fin.sum_univ_one, Fin.val_zero, SymmetricFunction.powerSum]
    norm_num [SymmetricFunction.complete, show Int.toNat 2 - 1 = 1 from rfl]
    ring
  rw [hp, map_sub, map_mul, map_pow, (omega_values R).1, (omega_values R).2, map_ofNat]
  ring

end Published2.SymmetricFunction.OmegaSanity
