import Canon.Quantum.CubicCode.Lattice
import Canon.Quantum.CubicCode.TorusRing
import Canon.Quantum.SiteOperator
import Canon.Quantum.Stabilizer
import Canon.Quantum.Relabel
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Topology.MetricSpace.Pseudo.Pi
import Mathlib.Topology.Instances.Int

/-!
# Haah's cubic code: statements

Haah's cubic code is a commuting translation-invariant stabilizer code; on the torus its number of
logical qubits is given by the dimension of a ring quotient and is unbounded; on `ℤ³` it has no
logical strings.
-/

namespace Quantum

namespace CubicCode

/-- **Haah's cubic code is a commuting translation-invariant stabilizer code.** On the
`L × L × L` torus each cube term acts only on the eight sites of its cube, a translation by `w`
carries `A_v` to `A_{v+w}` and `B_v` to `B_{v+w}`, all cube terms commute with one another, the
group `S` that they generate is a stabilizer group (of Pauli operators, abelian, without `-I`), and
its code space, the common fixed space of the cube terms, is non-zero.

Catalogue: qt-thm-w-haah-s-cubic-code-is-a-commuting-translation-inv

First proved or stated (we believe): Haah (2011), Local stabilizer codes in three dimensions without string logical operators.
See more: haah-local-stabilizer-codes p.4 -/
theorem isStabilizerCode (L : ℕ) [NeZero L] :
    (∀ v : Fin 3 → ZMod L,
      support (L := fun _ : Qubit (ZMod L) => ZMod 2) (xTerm L v) ⊆
        {q | ∃ a : Fin 3 → Fin 2, q.1 = v + fun i => ((a i : ℕ) : ZMod L)} ∧
      support (L := fun _ : Qubit (ZMod L) => ZMod 2) (zTerm L v) ⊆
        {q | ∃ a : Fin 3 → Fin 2, q.1 = v - fun i => ((a i : ℕ) : ZMod L)}) ∧
    (∀ v w : Fin 3 → ZMod L,
      relabel (Equiv.prodCongr (Equiv.addRight w) (Equiv.refl (Fin 2))) (xTerm L v) =
        xTerm L (v + w) ∧
      relabel (Equiv.prodCongr (Equiv.addRight w) (Equiv.refl (Fin 2))) (zTerm L v) =
        zTerm L (v + w)) ∧
    (∀ u v : Fin 3 → ZMod L, Commute (xTerm L u) (xTerm L v) ∧
      Commute (zTerm L u) (zTerm L v) ∧ Commute (xTerm L u) (zTerm L v)) ∧
    IsStabilizerGroup (stabilizerGroup L) ∧
    stabilizerCodeSpace (stabilizerGroup L) = codeSpace L ∧
    codeSpace L ≠ ⊥ :=
  sorry

/-- **The number of logical qubits of Haah's cubic code.** For every `L ≥ 2` the cube terms
commute and the code space is non-zero of dimension `2 ^ k L`, where `k L` is twice the dimension
over `𝔽₂` of `R_L / I_L`. For `2 ≤ L ≤ 200` it is
`2 (1 - 2 q₂ + 2 ^ (r + 1) (q₂ + 12 q₁₅ + 60 q₆₃))`, where `q_n` is `1` if `n` divides `L` and `0`
otherwise and `2 ^ r` is the largest power of two dividing `L`; it is `4 L - 2` when `L` is a power
of two, is not constant and is unbounded.

Catalogue: qt-thm-w-number-of-logical-qubits-of-haah-s-cubic-code-on

First proved or stated (we believe): Haah (2011), Local stabilizer codes in three dimensions without string logical operators (empirical formula for 2 ≤ L ≤ 200); Haah (2013), Commuting Pauli Hamiltonians as maps between free modules (quotient ring expression and values at powers of two).
See more: haah-local-stabilizer-codes p.17 -/
theorem numLogicalQubits :
    ∃ k : ℕ → ℕ,
      (∀ (L : ℕ) [NeZero L], 2 ≤ L →
        (∀ u v : Fin 3 → ZMod L, Commute (xTerm L u) (xTerm L v) ∧
          Commute (zTerm L u) (zTerm L v) ∧ Commute (xTerm L u) (zTerm L v)) ∧
        codeSpace L ≠ ⊥ ∧
        Module.finrank ℂ (codeSpace L) = 2 ^ k L ∧
        k L = 2 * Module.finrank (ZMod 2) (torusRing L ⧸ cubicIdeal L)) ∧
      (∀ L : ℕ, 2 ≤ L → L ≤ 200 → (k L : ℤ) =
        2 * (1 - 2 * (if 2 ∣ L then 1 else 0) + 2 ^ (padicValNat 2 L + 1) *
          ((if 2 ∣ L then 1 else 0) + 12 * (if 15 ∣ L then 1 else 0) +
            60 * (if 63 ∣ L then 1 else 0)))) ∧
      (∀ m : ℕ, 1 ≤ m → k (2 ^ m) = 4 * 2 ^ m - 2) ∧
      (∃ L L' : ℕ, 2 ≤ L ∧ 2 ≤ L' ∧ k L ≠ k L') ∧
      ∀ N : ℕ, ∃ L : ℕ, 2 ≤ L ∧ N < k L :=
  sorry

/-- **Haah's cubic code satisfies the no-strings rule.** The generators on `ℤ³` commute and every
excitation set is finite. There are constants `α ≥ 1` and `c ≥ 0` such that whenever the
excitations of an operator `P` are based in two boxes of width `w` at `ℓ∞`-distance more than
`α w`, the excitations in either box are exactly those of an operator supported within distance
`c w` of that box.

Catalogue: qt-thm-w-haah-s-cubic-code-satisfies-the-no-strings-rule

First proved or stated (we believe): Haah (2011), Local stabilizer codes in three dimensions without string logical operators (absence of string logical operators); Bravyi, Haah (2011), On the energy landscape of 3D spin Hamiltonians with topological order (form as a no-strings rule); Haah (2013), Lattice quantum codes and exotic topological phases of matter (algebraic proof of the rule).
See more: haah-local-stabilizer-codes p.12 -/
theorem noStringsRule :
    (∀ s t, pauliForm (generator s) (generator t) = 0) ∧
    (∀ P, (excitation P).Finite) ∧
    ∃ α c : ℝ, 1 ≤ α ∧ 0 ≤ c ∧
      ∀ (w : ℕ) (v₁ v₂ : Fin 3 → ℤ) (P : Qubit ℤ →₀ ZMod 2 × ZMod 2), 1 ≤ w →
        (∀ t ∈ excitation P, Sum.elim id id t ∈ box v₁ w ∪ box v₂ w) →
        (∀ x ∈ box v₁ w, ∀ y ∈ box v₂ w, α * w < dist x y) →
        ∀ v ∈ ({v₁, v₂} : Set (Fin 3 → ℤ)), ∃ Q : Qubit ℤ →₀ ZMod 2 × ZMod 2,
          (∀ q ∈ Q.support, ∃ u ∈ box v w, dist q.1 u ≤ c * w) ∧
          excitation Q = {t ∈ excitation P | Sum.elim id id t ∈ box v w} :=
  sorry

/-- **Haah's cubic code has immobile point excitations.** The generators on `ℤ³` commute. There
are absolute constants `α ≥ 1` and `c ≥ 0` such that whenever the excitations of an operator `P`
lie in two boxes of width `w` at `ℓ∞`-distance more than `α w`, the excitations in either box are
exactly those of an operator supported within distance `c` of that box.

Catalogue: qt-thm-w-haah-s-cubic-code-obeys-the-no-strings-rule-immo

First proved or stated (we believe): Haah (2011), Local stabilizer codes in three dimensions without string logical operators (absence of string logical operators); Bravyi, Haah (2011), On the energy landscape of 3D spin Hamiltonians with topological order (form as a no-strings rule); Haah (2013), Lattice quantum codes and exotic topological phases of matter (algebraic proof of the rule).
See more: haah-local-stabilizer-codes p.12 -/
theorem noStringsRule_absolute :
    (∀ s t, pauliForm (generator s) (generator t) = 0) ∧
    ∃ α c : ℝ, 1 ≤ α ∧ 0 ≤ c ∧
      ∀ (w : ℕ) (v₁ v₂ : Fin 3 → ℤ), 1 ≤ w →
        (∀ x ∈ box v₁ w, ∀ y ∈ box v₂ w, α * w < dist x y) →
        ∀ P : Qubit ℤ →₀ ZMod 2 × ZMod 2,
          (∀ t ∈ excitation P, Sum.elim id id t ∈ box v₁ w ∪ box v₂ w) →
          ∀ v ∈ ({v₁, v₂} : Set (Fin 3 → ℤ)), ∃ Q : Qubit ℤ →₀ ZMod 2 × ZMod 2,
            (∀ q ∈ Q.support, ∃ u ∈ box v w, dist q.1 u ≤ c) ∧
            excitation Q = {t ∈ excitation P | Sum.elim id id t ∈ box v w} :=
  sorry

end CubicCode

end Quantum
