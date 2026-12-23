/-
Tests for the Heisenberg evolution.
-/
import Canon.Published.QuantumLattice.HeisenbergEvolution
import Canon.Quantum.Lattice.KuboHall
import Mathlib.Analysis.CStarAlgebra.Exponential
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# Tests for the Heisenberg evolution

* The evolutions of one Hamiltonian are a one-parameter group of automorphisms, and an observable
  satisfies the equation of motion `a' = i [H, a]`.
* The observables that commute with the Hamiltonian, such as the Hamiltonian itself, are constant.
* For a self-adjoint Hamiltonian the automorphisms respect adjoints.
* The matrix unit `|j⟩⟨k|` turns with the difference of the energies of the levels `j` and `k`.
* The dynamics of an interaction is the limit of the Heisenberg evolutions of its finite volumes, and
  the generator of the spectral flow is a time average of the Heisenberg evolution.
-/

namespace Published.QuantumLattice

namespace HeisenbergEvolutionSanity

open Filter Topology

section Banach

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]

/-- The formula for the evolution of an observable. -/
theorem heisenbergEvolution_apply (H : A) (t : ℝ) (a : A) :
    heisenbergEvolution H t a =
      NormedSpace.exp ((Complex.I * t) • H) * a * NormedSpace.exp (-((Complex.I * t) • H)) :=
  rfl

/-- Property. At the time `0` nothing has moved. -/
theorem heisenbergEvolution_zero (H a : A) : heisenbergEvolution H 0 a = a := by
  simp [heisenbergEvolution_apply, NormedSpace.exp_zero]

/-- Property. The evolutions of a Hamiltonian form a one-parameter group. -/
theorem heisenbergEvolution_add (H : A) (s t : ℝ) (a : A) :
    heisenbergEvolution H (s + t) a = heisenbergEvolution H s (heisenbergEvolution H t a) := by
  let := NormedAlgebra.restrictScalars ℚ ℂ A
  have h (u v : ℂ) : NormedSpace.exp ((u + v) • H) =
      NormedSpace.exp (u • H) * NormedSpace.exp (v • H) := by
    rw [add_smul, NormedSpace.exp_add_of_commute (((Commute.refl H).smul_left u).smul_right v)]
  simp only [heisenbergEvolution_apply, Complex.ofReal_add, mul_add, ← neg_smul]
  rw [h, neg_add_rev, h]
  simp only [mul_assoc]

/-- Property. An observable that commutes with the Hamiltonian is conserved. -/
theorem heisenbergEvolution_of_commute {H a : A} (h : Commute H a) (t : ℝ) :
    heisenbergEvolution H t a = a := by
  let := NormedAlgebra.restrictScalars ℚ ℂ A
  have h1 : Commute (NormedSpace.exp ((Complex.I * t) • H)) a := (h.smul_left _).exp_left
  rw [heisenbergEvolution_apply, h1.eq, mul_assoc,
    ← NormedSpace.exp_add_of_commute (Commute.refl _).neg_right, add_neg_cancel,
    NormedSpace.exp_zero, mul_one]

/-- Property. The energy is conserved. -/
theorem heisenbergEvolution_self (H : A) (t : ℝ) : heisenbergEvolution H t H = H :=
  heisenbergEvolution_of_commute (Commute.refl H) t

/-- Property. The equation of motion `a' = i [H, a]` of the Heisenberg picture. -/
theorem hasDerivAt_heisenbergEvolution (H a : A) (t : ℝ) :
    HasDerivAt (fun s => heisenbergEvolution H s a)
      (Complex.I • (H * heisenbergEvolution H t a - heisenbergEvolution H t a * H)) t := by
  have hs (s : ℝ) : (Complex.I * s) • H = s • (Complex.I • H) := by
    rw [mul_comm, mul_smul, Complex.coe_smul]
  have hn (s : ℝ) : -((Complex.I * s) • H) = s • -(Complex.I • H) := by rw [hs, smul_neg]
  have h1 := hasDerivAt_exp_smul_const' (Complex.I • H) t
  have h2 := hasDerivAt_exp_smul_const (-(Complex.I • H)) t
  simp only [heisenbergEvolution_apply, hn]
  simp only [hs]
  refine ((h1.mul_const a).mul h2).congr_deriv ?_
  simp only [mul_neg, smul_mul_assoc, mul_smul_comm, mul_assoc, sub_eq_add_neg, smul_add, smul_neg]

end Banach

section Star

variable {A : Type*} [CStarAlgebra A]

/-- Property. Under a self-adjoint Hamiltonian the evolution respects adjoints. -/
theorem heisenbergEvolution_star {H : A} (hH : IsSelfAdjoint H) (t : ℝ) (a : A) :
    heisenbergEvolution H t (star a) = star (heisenbergEvolution H t a) := by
  simp only [heisenbergEvolution_apply, star_mul, NormedSpace.star_exp, star_neg, star_smul,
    hH.star_eq, mul_assoc]
  simp [mul_comm]

end Star

section Matrix

open scoped Matrix.Norms.Operator

/-- Value. For levels of energies `E` the matrix unit `|j⟩⟨k|` is multiplied by the phase
`exp (i t (E j - E k))`. -/
theorem heisenbergEvolution_single {n : Type*} [Fintype n] [DecidableEq n] (E : n → ℂ) (j k : n)
    (t : ℝ) :
    heisenbergEvolution (Matrix.diagonal E) t (Matrix.single j k 1) =
      Complex.exp (Complex.I * t * (E j - E k)) • Matrix.single j k (1 : ℂ) := by
  have h (z : ℂ) : NormedSpace.exp (z • Matrix.diagonal E) =
      Matrix.diagonal fun i => Complex.exp (z * E i) := by
    have h1 := Matrix.exp_diagonal (z • E)
    rw [Matrix.diagonal_smul] at h1
    refine h1.trans (congrArg _ (funext fun i => ?_))
    rw [Pi.coe_exp, Complex.exp_eq_exp_ℂ]
    rfl
  have h' := h (-(Complex.I * t))
  rw [neg_smul] at h'
  refine (congrArg₂ (fun x y => x * Matrix.single j k 1 * y) (h _) h').trans ?_
  ext a b
  by_cases hab : j = a ∧ k = b
  · obtain ⟨rfl, rfl⟩ := hab
    simp [← Complex.exp_add, mul_add, sub_eq_add_neg]
  · simp [hab]

/-- Value. The Hamiltonian `diag(1, 0)` has turned the matrix unit `|0⟩⟨1|` by a quarter at the time
`π / 2`. -/
theorem heisenbergEvolution_half_pi :
    heisenbergEvolution (Matrix.diagonal ![1, 0]) (Real.pi / 2) (Matrix.single 0 1 1) =
      Complex.I • Matrix.single 0 1 (1 : ℂ) := by
  rw [heisenbergEvolution_single]
  have h : Complex.I * ((Real.pi / 2 : ℝ) : ℂ) * (![1, 0] 0 - ![1, 0] 1) =
      (Real.pi / 2 : ℂ) * Complex.I := by
    push_cast
    simp [mul_comm]
  rw [h, Complex.exp_pi_div_two_mul_I]

end Matrix

section Lattice

open Quantum.Lattice

/-- Agreement. The dynamics of an interaction is the limit, along the finite volumes, of the
Heisenberg evolutions of their Hamiltonians. -/
theorem tendsto_heisenbergEvolution {V : Type*} [DecidableEq V] {d : V → ℕ} {A : Type*}
    [CStarAlgebra A] {ι : ∀ X : Finset V, VolumeOp d X →⋆ₐ[ℂ] A} {Φ : ∀ X : Finset V, VolumeOp d X}
    {τ : ℝ → (A ≃⋆ₐ[ℂ] A)} (hτ : IsDynamics ι Φ τ) (t : ℝ) (X : Finset V) (a : VolumeOp d X) :
    Tendsto (fun Λ => heisenbergEvolution (ι Λ (volumeHamiltonian Φ Λ)) t (ι X a)) atTop
      (𝓝 (τ t (ι X a))) :=
  hτ.tendsto t X a

/-- Agreement. The generator of the spectral flow is the average of the Heisenberg evolution of the
derivative of the Hamiltonian against the weight. -/
theorem generator_eq_integral_heisenbergEvolution {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]
    [CompleteSpace A] (W : ℝ → ℝ) (H H' : A) :
    Quantum.SpectralFlow.generator W H H' = ∫ t : ℝ, (W t : ℂ) • heisenbergEvolution H t H' :=
  rfl

end Lattice

end HeisenbergEvolutionSanity

end Published.QuantumLattice
