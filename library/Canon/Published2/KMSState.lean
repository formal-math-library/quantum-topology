/-
KMS states of C*-algebras.
-/
import Canon.Analysis.CStarAlgebra.State
import Mathlib.Analysis.Calculus.FDeriv.Basic

/-!
# KMS states

The equilibrium states of a C*-dynamical system at the inverse temperature `β` are the states `φ`
that satisfy the condition of Kubo, Martin and Schwinger: exchanging two factors in `φ (b * a)`
amounts to moving `b` along the dynamics by the imaginary time `i β`.

## Main definition

* `Published2.IsKMSState α β φ`: the state `φ` is a KMS state at the inverse temperature `β`.
-/

namespace Published2

/-- The state `φ` of a C*-algebra `A` is a **KMS state** at the inverse temperature `β` for the
strongly continuous one-parameter group `α` of automorphisms of `A`: if `b` is an entire analytic
element, so that `t ↦ α t b` extends to an entire function `f` with values in `A`, then
`φ (a * f (i β)) = φ (b * a)` for every `a`.

Original citation: Bratteli, Robinson, Operator Algebras and Quantum Statistical Mechanics 2.
See more: standard notion (Christensen, Thomsen, KMS states on crossed products by abelian groups,
arXiv:2006.14443, Section 2, (2.1); Dereziński, Introduction to representations of the canonical
commutation and anticommutation relations, arXiv:math-ph/0511030; Naaijkens, Quantum Spin Systems on
Infinite Lattices, arXiv:1311.2717) -/
structure IsKMSState {A : Type*} [CStarAlgebra A] (α : ℝ → A →⋆ₐ[ℂ] A) (β : ℝ) (φ : A →ₗ[ℂ] ℂ) :
    Prop where
  /-- The dynamics starts at the identity. -/
  map_zero : α 0 = StarAlgHom.id ℂ A
  /-- The dynamics is a one-parameter group. -/
  map_add (s t : ℝ) : α (s + t) = (α s).comp (α t)
  /-- The dynamics is strongly continuous. -/
  continuous (a : A) : Continuous fun t => α t a
  /-- The functional is a state. -/
  isState : CStarAlgebra.IsState φ
  /-- The condition of Kubo, Martin and Schwinger. -/
  apply_mul {b : A} {f : ℂ → A} (hf : Differentiable ℂ f) (hb : ∀ t : ℝ, f t = α t b) (a : A) :
    φ (a * f (Complex.I * β)) = φ (b * a)

end Published2
