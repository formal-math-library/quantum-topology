/-
Weyl systems over a real vector space with an alternating form.
-/
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Complex.Exponential
import Mathlib.LinearAlgebra.BilinearForm.Properties

/-!
# Weyl systems

The canonical commutation relations `[Φ u, Φ v] = i ω (u, v)` ask for unbounded operators.  Their
Weyl form is the relation that the unitary operators `W u = exp (i Φ u)` satisfy.

## Main definition

* `Published.Quantum.IsWeylSystem ω W`: the family `W` of unitary operators is a Weyl system over
  the alternating form `ω`.
-/

namespace Published.Quantum

variable {V : Type*} [AddCommGroup V] [Module ℝ V]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A *Weyl system* over a real vector space `V` with an alternating bilinear form `ω`: a family of
unitary operators `W u` of a Hilbert space, `u ∈ V`, which satisfies the Weyl form of the canonical
commutation relations, `W u W v = exp (-i ω (u, v) / 2) W (u + v)`, and is strongly continuous along
every line `t ↦ t u`.

Original citation: Bratteli, Robinson, Operator Algebras and Quantum Statistical Mechanics 2.
See more: standard notion (Dereziński, Introduction to Representations of the Canonical Commutation and
Anticommutation Relations, arXiv:math-ph/0511030, §3.1, (9) and (15))
Convention: the form may be degenerate; for the imaginary part of the scalar product of a complex Hilbert space these are the regular representations of its Weyl operators. -/
structure IsWeylSystem (ω : LinearMap.BilinForm ℝ V) (W : V → unitary (H →L[ℂ] H)) : Prop where
  /-- The form is alternating. -/
  isAlt : ω.IsAlt
  /-- The relation of Weyl. -/
  mul_eq : ∀ u v, (W u * W v : H →L[ℂ] H) =
    Complex.exp (-(ω u v / 2 : ℝ) * Complex.I) • (W (u + v) : H →L[ℂ] H)
  /-- Strong continuity along lines. -/
  continuous : ∀ (u : V) (x : H), Continuous fun t : ℝ => (W (t • u) : H →L[ℂ] H) x

end Published.Quantum
