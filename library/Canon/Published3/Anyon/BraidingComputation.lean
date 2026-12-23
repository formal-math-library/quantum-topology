import Canon.Published3.Category.HomTensorPowRep
import Canon.Quantum.QubitSpace
import Canon.TensorCat.Unitary
import Mathlib.CategoryTheory.Simple

/-!
# Quantum computation by braiding anyons

The states of `n` anyons of type `X` in a disc with total charge `t` form the space `V_{n,X;t} =
Hom(X^{⊗n}, t)`, on which the braid group `B_n` acts by unitary operators.  These are the quantum
gates of a topological quantum computer.

## Main definitions

* `Published3.Anyon.IsNonAbelian X`: the anyon `X` is non-abelian.
* `Published3.Anyon.IsStateSpace X t n ρ`: the unitary representation `ρ` is `V_{n,X;t}`.
* `Published3.Anyon.Simulates ρ m`: the operators of `ρ` approximate all operators on `m` qubits.
* `Published3.Anyon.IsComputationallyUniversal X`: braiding anyons `X` approximates any quantum
  computation.
-/

namespace Published3.Anyon

open CategoryTheory BraidRep TensorCat DaggerCategory Quantum

universe v u

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [BraidedCategory C]

/-- An anyon `X` is non-abelian when its exchanges do not all commute: for some number `n` of anyons
and some simple total charge `t`, two braids act on the space `Hom(X^{⊗n}, t)` of their states by
operators that do not commute.

See more: rowell-wang-math-tqc p.9
Convention: `X` is any object of a `ℂ`-linear braided monoidal category, the source's anyons being the simple objects of unitary modular categories. -/
def IsNonAbelian (X : C) : Prop :=
  ∃ (n : ℕ) (t : C) (b b' : Braid.BraidGroup n), Simple t ∧
    ¬ Commute (homTensorPowRep ℂ X t n b) (homTensorPowRep ℂ X t n b')

variable [DaggerCategory C]

/-- The unitary representation `ρ` of the braid group `B_n` on the Hilbert space `H` is the space
`V_{n,X;t} = Hom(X^{⊗n}, t)` of the states of `n` anyons of type `X` with total charge `t`: a linear
isomorphism of `H` with `Hom(X^{⊗n}, t)` carries the operators of `ρ` to the action of the braids
and the inner product `⟨x, y⟩` to the scalar of `g ∘ f†`, for the morphisms `f` and `g` of `x` and
`y`.

See more: rowell-wang-math-tqc p.30; rowell-wang-math-tqc p.32
Convention: the inner product is fixed up to a non-zero real factor, which does not matter for unitary operators; the form of a dagger is definite, but it can be negative. -/
def IsStateSpace (X t : C) (n : ℕ) {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (ρ : Braid.BraidGroup n →* (H ≃ₗᵢ[ℂ] H)) : Prop :=
  ∃ (c : ℝ) (L : H ≃ₗ[ℂ] (tensorPow X n ⟶ t)), c ≠ 0 ∧
    (∀ x y, dagger (L x) ≫ L y = ((c : ℂ) * inner ℂ x y) • 𝟙 t) ∧
    ∀ b x, L (ρ b x) = homTensorPowRep ℂ X t n b (L x)

/-- The operators of a unitary representation `ρ` on a Hilbert space `H` simulate all operators on
`m` qubits: the space of `m` qubits is encoded in `H` by an isometry `V`, and for every unitary
operator `U` on the qubits the diagram of `V`, `U` and an operator of `ρ` commutes to any precision,
up to a phase.

See more: rowell-wang-math-tqc p.32
Convention: the source's diagram commutes approximately, for the braids acting on the states of anyons; the precision is measured by the operator norm, and operators that differ by a phase are the same gate. -/
def Simulates {G H : Type*} [Group G] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (ρ : G →* (H ≃ₗᵢ[ℂ] H)) (m : ℕ) : Prop :=
  ∃ V : QubitSpace (Fin m) →ₗᵢ[ℂ] H, ∀ U : QubitSpace (Fin m) ≃ₗᵢ[ℂ] QubitSpace (Fin m),
    ∀ ε > (0 : ℝ), ∃ (g : G) (z : ℂ), ‖z‖ = 1 ∧ ∀ x, ‖ρ g (V x) - z • V (U x)‖ ≤ ε * ‖x‖

/-- Braiding anyons of type `X` is universal for quantum computation: for every number `m` of
qubits, the braids of some number of anyons `X` with some simple total charge simulate all operators
on `m` qubits.

See more: rowell-wang-math-tqc p.16
Convention: a computation on `m` qubits is a unitary operator, which is to be achieved to any precision and up to a phase. -/
def IsComputationallyUniversal (X : C) : Prop :=
  ∀ m : ℕ, ∃ (n : ℕ) (t : C) (d : ℕ)
    (ρ : Braid.BraidGroup n →* (EuclideanSpace ℂ (Fin d) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin d))),
      Simple t ∧ IsStateSpace X t n ρ ∧ Simulates ρ m

end Published3.Anyon
