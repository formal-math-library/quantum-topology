import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Analysis.InnerProductSpace.StarOrder

/-!
# Conditional expectations between von Neumann algebras

For von Neumann algebras `N ≤ M` on a Hilbert space `H` we consider maps `E` of the ambient
algebra `H →L[ℂ] H` of bounded operators and say when such a map, restricted to `M`, is a
conditional expectation of `M` onto `N`, when it is the conditional expectation that preserves a
trace `τ` of `M`, when it is faithful and when it is normal.  Only the values of `E` on `M` enter;
this lets expectations along a chain `N ≤ M ≤ P` be composed with `Function.comp`.

A von Neumann algebra without a trace can have conditional expectations onto a subalgebra, and
several of them; the conditional expectations of `M` onto `N` that preserve a given faithful
tracial state of `M` all agree on `M`.

## Main definitions

* `Subfactor.IsExpectation N M E`
* `Subfactor.IsConditionalExpectation N M τ E`
* `Subfactor.IsFaithfulOn M E`
* `Subfactor.IsNormalOn M E`
-/

namespace Subfactor

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- `E` restricts to a *conditional expectation* of the von Neumann algebra `M` onto its von
Neumann subalgebra `N`, in the general sense, for algebras with or without a trace: it maps `M`
into `N`, is complex linear and positive on `M` (for the Loewner order of bounded operators), is
a bimodule map over `N`, and fixes every element of `N`, so that it is unital. No trace or state
has to be preserved.

See more: chen-standard-lambda-lattices p.6
Convention: the von Neumann algebras need not be finite; `E` is a function on all bounded operators of which only the values on `M` are constrained; positivity is asked, not complete positivity. -/
def IsExpectation (N M : VonNeumannAlgebra H)
    (E : (H →L[ℂ] H) → (H →L[ℂ] H)) : Prop :=
  N ≤ M ∧ (∀ x ∈ M, E x ∈ N) ∧ (∀ x ∈ M, ∀ y ∈ M, E (x + y) = E x + E y) ∧
    (∀ (c : ℂ), ∀ x ∈ M, E (c • x) = c • E x) ∧ (∀ x ∈ M, 0 ≤ x → 0 ≤ E x) ∧
    (∀ a ∈ N, ∀ x ∈ M, ∀ b ∈ N, E (a * x * b) = a * E x * b) ∧ ∀ a ∈ N, E a = a

/-- `τ` restricts to a faithful tracial state of the von Neumann algebra `M`: on `M` it is
additive and complex homogeneous, `τ 1 = 1`, `τ (x * y) = τ (y * x)`, and `τ (star x * x)` is a
positive real number for every nonzero `x` of `M`. Normality is not asked. -/
def IsFaithfulTracialState (M : VonNeumannAlgebra H) (τ : (H →L[ℂ] H) → ℂ) : Prop :=
  (∀ x ∈ M, ∀ y ∈ M, τ (x + y) = τ x + τ y) ∧ (∀ (c : ℂ), ∀ x ∈ M, τ (c • x) = c * τ x) ∧
    τ 1 = 1 ∧ (∀ x ∈ M, ∀ y ∈ M, τ (x * y) = τ (y * x)) ∧
    ∀ x ∈ M, x ≠ 0 → ∃ r : ℝ, 0 < r ∧ τ (star x * x) = r

/-- `E` restricts to the conditional expectation of the von Neumann algebra `M` with the trace
`τ` onto its von Neumann subalgebra `N`: `τ` is a faithful tracial state of `M`, and on `M` the
map `E` is linear, positive and unital with values in `N`, a bimodule map over `N`, and preserves
the trace: `τ (E x) = τ x` for every `x` in `M`.

See more: banica-principles-operator-algebras p.274
See more: banica-principles-operator-algebras p.300
Convention: the trace of the finite von Neumann algebra `M` is the argument `τ`, asked to be a faithful tracial state of `M` (normality is not asked); `E` is a function on all bounded operators constrained only on `M`, where `N`, `M` and `τ` determine it. -/
def IsConditionalExpectation (N M : VonNeumannAlgebra H) (τ : (H →L[ℂ] H) → ℂ)
    (E : (H →L[ℂ] H) → (H →L[ℂ] H)) : Prop :=
  IsFaithfulTracialState M τ ∧ IsExpectation N M E ∧ ∀ x ∈ M, τ (E x) = τ x

/-- `E` is faithful on `M`: an element `x` of `M` with `E (x⋆ x) = 0` vanishes.

See more: standard textbooks -/
def IsFaithfulOn (M : VonNeumannAlgebra H) (E : (H →L[ℂ] H) → (H →L[ℂ] H)) : Prop :=
  ∀ x ∈ M, E (star x * x) = 0 → x = 0

/-- `E` is normal on `M`: whenever a nonempty upward directed subset `s` of `M` has a least upper
bound `x` among the bounded operators (Loewner order), `E x` is the least upper bound of the image
of `s` under `E`.

See more: standard textbooks -/
def IsNormalOn (M : VonNeumannAlgebra H) (E : (H →L[ℂ] H) → (H →L[ℂ] H)) : Prop :=
  ∀ s : Set (H →L[ℂ] H), s ⊆ M → s.Nonempty → DirectedOn (· ≤ ·) s →
    ∀ x, IsLUB s x → IsLUB (E '' s) (E x)

end Subfactor
