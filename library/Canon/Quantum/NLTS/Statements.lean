import Canon.Quantum.CSSCode
import Canon.Quantum.CircuitDepth
import Canon.Quantum.DensityMatrix
import Canon.Quantum.EnergyLevel
import Canon.Quantum.SiteOperator
import Canon.Quantum.StabilizerHamiltonian
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# No low-energy trivial states

The statements of the NLTS theorem of Anshu, Breuckmann and Nirkhe: good quantum LDPC codes give
local commuting Hamiltonians all whose states of low energy need circuits of logarithmic depth.
-/

namespace Quantum

/-- Good quantum LDPC codes exist, and their code Hamiltonians are sums of commuting local
projections with bounded degree.

Catalogue: qt-thm-w-nlts-hamiltonian-family-from-good-quantum-ldpc-c
First proved or stated (we believe): Panteleev, Kalachev (2021), Asymptotically good quantum and locally testable classical LDPC codes. -/
theorem exists_good_css_ldpc_hamiltonians :
    ∃ w : ℕ, 1 ≤ w ∧ ∃ ρ δ : ℝ, 0 < ρ ∧ 0 < δ ∧
      ∃ (n mX mZ : ℕ → ℕ) (C : ∀ j, CSSCode (n j) (mX j) (mZ j)),
        StrictMono n ∧ Filter.Tendsto n Filter.atTop Filter.atTop ∧ ∀ j,
          (C j).IsSparse w ∧ ρ * n j ≤ (C j).dimension ∧
          (∃ d : ℕ, (C j).distance = d ∧ δ * n j ≤ d) ∧
          (C j).hamiltonian = ∑ t, (C j).term t ∧
          (∀ t, IsStarProjection ((C j).term t)) ∧
          (∀ t, (support ((C j).term t)).ncard ≤ w) ∧
          (∀ s t, Commute ((C j).term s) ((C j).term t)) ∧
          (∀ q : Fin (n j), {t | q ∈ support ((C j).term t)}.ncard ≤ 2 * w) ∧
          mX j + mZ j ≤ 2 * w * n j := sorry

/-- There is a family of stabilizer Hamiltonians of bounded locality with linearly many terms all
whose states of energy at most `ε n` have circuit depth at least a constant times `log n`.

Catalogue: qt-thm-w-nlts-low-energy-states-of-a-commuting-code-hamil
First proved or stated (we believe): Anshu, Breuckmann, Nirkhe (2022), NLTS Hamiltonians from good quantum codes. -/
theorem exists_stabilizer_hamiltonians_depth_log :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ ε c : ℝ, 0 < ε ∧ 0 < c ∧
      ∃ (N : Set ℕ) (m : ℕ → ℕ)
        (H : ∀ n : ℕ, EuclideanSpace ℂ (Fin n → ZMod 2) →L[ℂ] EuclideanSpace ℂ (Fin n → ZMod 2)),
        N.Infinite ∧ (∀ n ∈ N, 0 < n) ∧
        (∀ n ∈ N, IsStabilizerHamiltonian k (m n) (H n)) ∧
        (∃ C : ℝ, ∀ n ∈ N, (m n : ℝ) ≤ C * n) ∧
        ∀ n ∈ N, 2 ≤ n → ∀ ρ : Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℂ,
          IsDensityMatrix ρ → energy (H n) ρ ≤ ε * n →
            ∀ d : ℕ, circuitDepth ρ ≤ d → c * Real.log n ≤ d := sorry

/-- The NLTS conjecture holds: there are local Hamiltonians for which, at every fixed depth, the
states that circuits of this depth produce on enough qubits exceed the least eigenvalue by more
than a fixed fraction of the number of terms.

Catalogue: qt-thm-w-nlts-conjecture-holds-anshubreuckmannnirkhe
First proved or stated (we believe): Anshu, Breuckmann, Nirkhe (2022), NLTS Hamiltonians from good quantum codes. -/
theorem nlts_conjecture :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ ε : ℝ, 0 < ε ∧
      ∃ (N : Set ℕ) (m : ℕ → ℕ)
        (H : ∀ n : ℕ, EuclideanSpace ℂ (Fin n → ZMod 2) →L[ℂ] EuclideanSpace ℂ (Fin n → ZMod 2)),
        N.Infinite ∧ (∀ n ∈ N, 0 < n) ∧
        (∀ n ∈ N, 1 ≤ m n ∧ IsQubitLocalHamiltonian k (m n) (H n)) ∧
        ∀ D : ℕ, 1 ≤ D → ∃ n₀ : ℕ, ∀ n ∈ N, n₀ ≤ n →
          ∀ ρ : Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℂ, IsPreparableInDepth D ρ →
            energyLevel (H n) ⟨0, Fintype.card_pos⟩ + ε * m n < energy (H n) ρ := sorry

end Quantum
