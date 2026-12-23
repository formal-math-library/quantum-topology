import Canon.Published.CompactQuantumGroup.Slice

/-!
# Convolution on a compact quantum group

For a comultiplication `Δ : A → A ⊗ A` of a unital C*-algebra into its minimal tensor square, the
bounded functionals on `A` have a convolution product `φ ∗ ψ = (φ ⊗ ψ) Δ`, and each of them acts on
`A` by the two convolution operators `(φ ⊗ id) Δ` and `(id ⊗ φ) Δ`.  For the functions on a compact
group these are the convolution of measures and the translations averaged against a measure.

## Main definitions

* `conv Δ φ ψ`: the convolution `φ ∗ ψ`.
* `convPow Δ φ`: the sequence `φ`, `φ ∗ φ`, `φ ∗ φ ∗ φ`, ….
* `leftConv Δ φ`, `rightConv Δ φ`: the convolution operators on the algebra.
-/

noncomputable section

universe u

namespace Published.CompactQuantumGroup

variable {A : Type u} [CStarAlgebra A] (Δ : A →⋆ₐ[ℂ] CStarMinTensor A A)

/-- The convolution product `φ ∗ ψ = (φ ⊗ ψ) Δ` of two bounded functionals.

See more: banica-principles-operator-algebras p.167 -/
def conv (φ ψ : StrongDual ℂ A) : StrongDual ℂ A := (prodDual φ ψ).comp (homCLM Δ)

/-- The convolution powers `φ`, `φ ∗ φ`, `φ ∗ φ ∗ φ`, … of a bounded functional; the term with
index `n` has `n + 1` factors.

See more: banica-principles-operator-algebras p.167
Convention: the sequence begins with the first power, as a bounded counit need not exist. -/
def convPow (φ : StrongDual ℂ A) : ℕ → StrongDual ℂ A
  | 0 => φ
  | n + 1 => conv Δ (convPow φ n) φ

/-- The convolution operator `(φ ⊗ id) Δ` of a bounded functional, which applies `φ` to the first
leg of `Δ a`.

See more: banica-principles-operator-algebras p.167 -/
def leftConv (φ : StrongDual ℂ A) : A →L[ℂ] A := (sliceLeft φ).comp (homCLM Δ)

/-- The convolution operator `(id ⊗ φ) Δ` of a bounded functional, which applies `φ` to the second
leg of `Δ a`.

See more: banica-principles-operator-algebras p.167 -/
def rightConv (φ : StrongDual ℂ A) : A →L[ℂ] A := (sliceRight φ).comp (homCLM Δ)

end Published.CompactQuantumGroup

end
