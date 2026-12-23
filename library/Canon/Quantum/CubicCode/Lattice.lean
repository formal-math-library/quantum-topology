import Canon.Quantum.CubicCode
import Canon.Quantum.PauliCommutation
import Mathlib.Algebra.Ring.Int.Defs

/-!
# The cubic code on the infinite lattice

On `ℤ³` the cubic code is studied through the Pauli operators that act on finitely many qubits,
taken up to phase, and their excitations: the generators that they anticommute with.

## Main definitions

* `Quantum.CubicCode.generator`: the generators as Pauli operators up to phase.
* `Quantum.CubicCode.excitation`: the generators that anticommute with a given operator.
* `Quantum.CubicCode.box`: the cubes of a given width.
-/

namespace Quantum

namespace CubicCode

/-- The generators of the cubic code on `ℤ³` as Pauli operators up to phase: the label `inl v`
stands for `A_v`, the product of `σˣ` over the pattern of `A_v`, and `inr v` for `B_v`, the
product of `σᶻ` over the pattern of `B_v`.

See more: haah-local-stabilizer-codes p.4 ; haah-local-stabilizer-codes p.5
Convention: Sum.inl labels the X-type and Sum.inr the Z-type generators, each by its base site. -/
noncomputable def generator :
    (Fin 3 → ℤ) ⊕ (Fin 3 → ℤ) → (Qubit ℤ →₀ ZMod 2 × ZMod 2) :=
  Sum.elim (fun v => (xPattern v).mapRange (fun a => (a, 0)) rfl)
    fun v => (zPattern v).mapRange (fun a => (0, a)) rfl

/-- The excitation set of a Pauli operator with finite support on `ℤ³`, taken up to phase: the
set of the generators of the cubic code that anticommute with it.

See more: haah-local-stabilizer-codes p.20 ; haah-local-stabilizer-codes p.2 -/
noncomputable def excitation (P : Qubit ℤ →₀ ZMod 2 × ZMod 2) :
    Set ((Fin 3 → ℤ) ⊕ (Fin 3 → ℤ)) :=
  {t | pauliForm P (generator t) = 1}

/-- The box of width `w` with least corner `v`: the cube of the `w ^ 3` sites `v + a`, with every
coordinate of `a` in `{0, …, w - 1}`.

See more: haah-local-stabilizer-codes p.11 -/
def box (v : Fin 3 → ℤ) (w : ℕ) : Set (Fin 3 → ℤ) :=
  {u | ∀ i, v i ≤ u i ∧ u i < v i + w}

end CubicCode

end Quantum
