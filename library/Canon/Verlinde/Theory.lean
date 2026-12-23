/-
The Verlinde theory: the two-dimensional topological quantum field theory of the Verlinde ring.
-/
import Canon.Bordism.TwoDim.CircleAlgebra
import Canon.Verlinde.Basic

/-!
# The Verlinde theory

The Verlinde ring `Ver_k` of a simple Lie algebra at a level `k`, with complex coefficients and
with the Frobenius trace `ε (V_x) = δ_{x,0}`, is a commutative Frobenius algebra.  A commutative
Frobenius algebra determines a two-dimensional topological quantum field theory, the theory
whose value on the circle is this algebra; for `Ver_k ⊗ ℂ` it is the Verlinde theory.  A theory
is determined by its algebra up to isomorphism, so the Verlinde theory is given here as a
property of a two-dimensional theory.

## Main definition

* `Verlinde.IsVerlindeTheory C k R`: the two-dimensional theory `R` is the Verlinde theory of
  the simple Lie algebra of `C` at level `k`.
-/

universe u

open BordismB QuantumGroup
open scoped TensorProduct

namespace Verlinde

/-- The two-dimensional topological quantum field theory `R` is the **Verlinde theory** of the
simple Lie algebra with Cartan datum `C` at level `k`: the theory determined by the commutative
Frobenius algebra `Ver_k ⊗ ℂ`, the Verlinde ring with complex coefficients and the Frobenius
trace `ε (V_x) = δ_{x,0}`.

The source assumes that the group is simple and simply connected.  Accordingly the datum `C` is
asked to be of finite type and indecomposable, that is, to be the Cartan datum of a simple Lie
algebra; for any other datum no theory has the property.

A two-dimensional theory is determined, up to isomorphism, by the commutative Frobenius algebra
on its value on the circle, whose product, unit and trace are the maps of the pair of pants, of
the disc and of the reversed disc.  So `R` is the Verlinde theory when `R(S¹)`, with these three
maps, is isomorphic to `Ver_k ⊗ ℂ` with its product, its unit and its trace: there is a linear
isomorphism `φ : ℂ ⊗ Ver_k → R(S¹)` such that `φ (1 ⊗ 1)` is the unit, `φ (1 ⊗ a b)` is the
product of `φ (1 ⊗ a)` and `φ (1 ⊗ b)`, and the trace of `φ (1 ⊗ a)` is the Frobenius trace of
`a`, for all `a` and `b` in the Verlinde ring.

The coproduct of a Frobenius algebra is determined by its product and its trace, so that `φ` is
an isomorphism of Frobenius algebras, and two theories with this property are isomorphic.

See more: teleman-five-lectures-tft p.9
See more: teleman-five-lectures-tft p.7
See more: teleman-five-lectures-tft p.3
Convention: complex coefficients, as the source's theories have (1.9: trace A → ℂ): the algebra is ℂ ⊗ V(G; h), V(G; h) the Frobenius ℤ-algebra of (2.10) with the vacuum trace; that it controls indexes is a theorem, not asked. A property: a theory is fixed up to isomorphism. G simple, simply connected (p.7). -/
def IsVerlindeTheory {I : Type u} [Fintype I] [DecidableEq I] (C : CartanDatum I) (k : ℕ)
    (R : TQFT 1 (ModuleCat.{0} ℂ)) : Prop :=
  C.IsFiniteType ∧ C.IsIndecomposable ∧
  ∃ φ : ℂ ⊗[ℤ] ring C k ≃ₗ[ℂ] R.obj circle,
    φ (1 ⊗ₜ 1) = R.circleUnit 1 ∧
    (∀ a b : ring C k, φ (1 ⊗ₜ (a * b)) = R.circleMul (φ (1 ⊗ₜ a) ⊗ₜ φ (1 ⊗ₜ b))) ∧
    ∀ a : ring C k, R.circleCounit (φ (1 ⊗ₜ a)) = Coalgebra.counit (R := ℂ) a.1

end Verlinde
