import Canon.Quantum.LocalOperator
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Data.ENat.Lattice

/-!
# Error-correcting codes, the Knill–Laflamme conditions and the distance of a quantum code

A quantum code on a register of qubits is a subspace `C` of the Hilbert space of the register,
with orthogonal projection `P`. The code detects an operator `O` when `P O P` is a scalar multiple
of `P`: the composition of the inclusion of `C`, the operator `O` and the projection onto `C` is a
scalar multiple of the identity of `C`, so that measuring whether the state is still in `C`
reveals the error or leaves the encoded state unchanged. Rowell and Wang call `C` an
error-correcting code when there is an integer `k ≥ 0` for which it detects every `k`-local
operator; as every subspace detects the scalars, the condition is kept with `k` as an argument. The
Knill–Laflamme conditions for the errors on at most `t` qubits ask for the detection of the
products `E₁† E₂` of two such errors. The distance of the code is the least number of qubits on
which an operator that the code does not detect can be supported; it is infinite for a code that
detects every operator.
-/

namespace Quantum

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A code `C`, a subspace of the Hilbert space of a register of qubits indexed by `ι`, detects
the errors on `k` qubits when every operator `O` that is `j`-local for some `j ≤ k`, that is,
every operator that acts as the identity on all but at most `k` qubits, satisfies `P O P = c P`
for some complex number `c`, where `P` is the orthogonal projection onto `C`: the composition of
the inclusion of `C`, the operator `O` and the projection onto `C` is `c` times the identity of
`C`. For `k` at most the number of qubits these are the `k`-local operators. From that number on
they are all the operators, so that the condition never holds vacuously.

See more: rowell-wang-math-tqc p.19
Convention: the integer `k` is an argument: this is the condition of Theorem 3.1 of the source at `k`; "acts on `k` qubits" is read as "acts on at most `k`", which is the same for `k` less than the number `m` of qubits, the source's range, and means all operators for `k ≥ m`; the code may be any subspace. -/
def Detects (C : Submodule ℂ (EuclideanSpace ℂ (ι → ZMod 2))) [C.HasOrthogonalProjection]
    (k : ℕ) : Prop :=
  ∀ O : EuclideanSpace ℂ (ι → ZMod 2) →L[ℂ] EuclideanSpace ℂ (ι → ZMod 2),
    (∃ j ≤ k, IsLocal j O) →
      ∃ c : ℂ, C.starProjection * O * C.starProjection = c • C.starProjection

/-- The Knill–Laflamme conditions for a code `C`, a subspace of the Hilbert space of a register of
qubits indexed by `ι`, and the errors on at most `t` qubits: for all operators `E₁` and `E₂`, each
of them `j`-local for some `j ≤ t`, there is a complex number `c` with `P E₁† E₂ P = c P`, where
`P` is the orthogonal projection onto `C`.

See more: standard textbooks
Convention: the form of Knill and Laflamme, for the set of the errors on at most `t` qubits; the conditions hold exactly when `P O P = λ P` for every operator `O` on at most `2 t` qubits. -/
def KnillLaflamme (C : Submodule ℂ (EuclideanSpace ℂ (ι → ZMod 2))) [C.HasOrthogonalProjection]
    (t : ℕ) : Prop :=
  ∀ E₁ E₂ : EuclideanSpace ℂ (ι → ZMod 2) →L[ℂ] EuclideanSpace ℂ (ι → ZMod 2),
    (∃ j ≤ t, IsLocal j E₁) → (∃ j ≤ t, IsLocal j E₂) →
      ∃ c : ℂ, C.starProjection * star E₁ * E₂ * C.starProjection = c • C.starProjection

/-- The distance of a quantum code `C`, a subspace of the Hilbert space of a register of qubits
indexed by `ι`, with orthogonal projection `P`: the least number `k` such that the code does not
detect the `k`-local operators, that is, such that some operator `O` supported on a set of `k`
qubits has `P O P` not a scalar multiple of `P`; the distance is infinite when there is no such
number.

See more: standard textbooks
Convention: the distance is `⊤` exactly when the code detects every operator, that is, exactly when its dimension is at most one; otherwise it lies between `1` and the number of qubits. -/
noncomputable def codeDistance (C : Submodule ℂ (EuclideanSpace ℂ (ι → ZMod 2)))
    [C.HasOrthogonalProjection] : ℕ∞ :=
  ⨅ (k : ℕ) (_ : ¬Detects C k), (k : ℕ∞)

end Quantum
