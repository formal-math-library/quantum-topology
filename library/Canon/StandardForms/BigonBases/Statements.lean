/-
The two geometric bases of the bigon over Laurent polynomials: statement.
-/
import Canon.Algebra.PositiveBasis
import Canon.Skein.Bigon
import Canon.Skein.StatedAlgebra
import Canon.StandardForms.BigonBases
import Mathlib.LinearAlgebra.Basis.Defs

/-!
# Bases and positivity in the bigon over `ℤ[q^{±1/2}]`

The ground ring is `LaurentPolynomial ℤ`, its variable being `q^{1/2}`. The coefficients
`ℕ[q, q⁻¹]` are the members of `LaurentPolynomial.nonneg ℤ` with the variable replaced by its
square.

## Main statements

* `StandardForms.BigonBases.bases_and_positivity`: the proposition of Costantino and Lê.
-/

open scoped Manifold TensorProduct

namespace StandardForms.BigonBases

/-- **Bigon bases and positivity over Laurent polynomials** (Costantino–Lê). Let
`R = ℤ[q^{±1/2}]` and `S` be the stated skein algebra of the bigon. An index is a number `n ≥ 0`
with two weakly increasing sequences `(η, μ)` of `n` states. The family `B(o₊)` has the members
`β_{η, μ}`, the states listed by increasing height; in `B_can` the height order on the left edge
is reversed and the states are kept, so the member is `arcs` at the reversal of `η` and at `μ`.
The two families have the sets `positiveBasis` and `canonicalBasis` as their images.

There is exactly one coproduct `Δ`. Each of the two families is a basis `b` of `S`; every
coefficient in `b` of a product of two members lies in `ℕ[q, q⁻¹]`; the tensors of two members
form a basis of the tensor square, and every coefficient in it of `Δ` of a member lies in
`ℕ[q, q⁻¹]`.

Catalogue: qt-thm-w-std-bigon-bases-and-positivity-over-laurent-polynomials

Convention: the coproduct is the algebra homomorphism given by the state sum along the middle line of the bigon, its tensor square indexed by the left and the right half; the state `-` is `-1`. -/
theorem bases_and_positivity :
    let A := LaurentPolynomial ℤ
    let r : Aˣ := (LaurentPolynomial.isUnit_T (R := ℤ) 1).unit
    let Nq : Subsemiring A :=
      (LaurentPolynomial.nonneg ℤ).map (LaurentPolynomial.eval₂ (Int.castRingHom A) (r ^ 2))
    let S := Skein.StatedSkein Skein.Bigon.orientation A r
    let I := Σ n : ℕ, {x : (Fin n → ℤˣ) × (Fin n → ℤˣ) // Monotone x.1 ∧ Monotone x.2}
    let positive : I → S := fun x => positiveArcs A r x.2.1.1 x.2.1.2
    let canonical : I → S := fun x => Skein.Bigon.arcs A r (fun j => x.2.1.1 j.rev) x.2.1.2
    (Set.range positive = Skein.Bigon.positiveBasis A r ∧
        Set.range canonical = Skein.Bigon.canonicalBasis A r) ∧
      (∃! Δ : S →ₐ[A] ⨂[A] _ : Fin 2, S, Skein.Bigon.IsCoproduct A r Δ) ∧
      ∀ f ∈ ({positive, canonical} : Set (I → S)),
        ∃ b : Module.Basis I A S, ⇑b = f ∧
          (∀ x y z, b.repr (b x * b y) z ∈ Nq) ∧
          ∃ bb : Module.Basis (I × I) A (⨂[A] _ : Fin 2, S),
            (∀ x y, bb (x, y) = PiTensorProduct.tprod A ![b x, b y]) ∧
            ∀ Δ : S →ₐ[A] ⨂[A] _ : Fin 2, S, Skein.Bigon.IsCoproduct A r Δ →
              ∀ x z, bb.repr (Δ (b x)) z ∈ Nq :=
  sorry

end StandardForms.BigonBases
