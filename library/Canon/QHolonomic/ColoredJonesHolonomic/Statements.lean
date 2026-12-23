import Canon.ColoredJones.LinkFunction
import Canon.QHolonomic.Holonomic
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# The coloured Jones function is `q`-holonomic

The theorems of Garoufalidis and Lê: the coloured Jones function of a framed knot satisfies a
nontrivial linear `q`-difference recursion, and the coloured Jones function of a framed link
with `p` components is a `q`-holonomic function of `p` variables.

The `q`-Weyl algebra is taken over `ℤ[q, q⁻¹] = ℤ[T;T⁻¹]`, and the values of the coloured Jones
function are read in any commutative algebra over it with a fourth root `s` of `q`; the sources'
case is `ℤ[q ^ (1 / 4), q ^ (-1 / 4)]`.
-/

namespace QHolonomic

open LaurentPolynomial in
/-- Let `K` be a framed knot in `ℝ³`.  Then `K` has a coloured Jones function, and for every
coloured Jones function `J` of `K`, with values read in a commutative ring `R` that is an algebra
over `ℤ[q, q⁻¹]` and has a fourth root `s` of `q`, the recursion ideal of `J : ℕ → R` in the
`q`-Weyl algebra `ℤ[q, q⁻¹]⟨Q, E⟩ / (E Q = q Q E)` is not zero.

Catalogue: qt-thm-colored-jones-function-is-q-holonomic
Convention: the source's `q ^ (1 / 4)` is the inverse of the variable `T` of the coloured Jones function of a closed braid, for which a letter of the word closes to a positive crossing; so `T` is sent to `s⁻¹`.
First proved or stated (we believe): Garoufalidis, Lê (2005), The colored Jones function is q-holonomic. -/
theorem coloredJones_recursionIdeal_ne_bot {R : Type*} [CommRing R] [Algebra ℤ[T;T⁻¹] R]
    (s : Rˣ) (hs : (s : R) ^ 4 = algebraMap ℤ[T;T⁻¹] R (T 1))
    (K : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 1) :
    (∃ J : (Fin 1 → ℕ) → ℤ[T;T⁻¹], ColoredJones.IsColoredJonesFunction K J) ∧
      ∀ J : (Fin 1 → ℕ) → ℤ[T;T⁻¹], ColoredJones.IsColoredJonesFunction K J →
        recursionIdeal (T 1 : ℤ[T;T⁻¹])
          (fun n : Fin 1 → ℕ => eval₂ (Int.castRingHom R) s⁻¹ (J n)) ≠ ⊥ :=
  sorry

open LaurentPolynomial in
/-- Let `L` be a framed oriented link in `ℝ³` with `p ≥ 1` components.  Then `L` has a coloured
Jones function, and every coloured Jones function `J` of `L`, a function of the `p` colours of
the components with values read in a commutative ring `R` that is an algebra over `ℤ[q, q⁻¹]`
and has a fourth root `s` of `q`, is a `q`-holonomic function of `p` variables.

Catalogue: qt-thm-colored-jones-function-is-q-holonomic-link-version
Convention: the source's `q ^ (1 / 4)` is the inverse of the variable `T` of the coloured Jones function of a closed braid, so `T` is sent to `s⁻¹`; the ambient space is `ℝ³`.
First proved or stated (we believe): Garoufalidis, Lê (2005), The colored Jones function is q-holonomic. -/
theorem coloredJones_isQHolonomic {R : Type*} [CommRing R] [Algebra ℤ[T;T⁻¹] R]
    (s : Rˣ) (hs : (s : R) ^ 4 = algebraMap ℤ[T;T⁻¹] R (T 1))
    (p : ℕ) (hp : 1 ≤ p) (L : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) p) :
    (∃ J : (Fin p → ℕ) → ℤ[T;T⁻¹], ColoredJones.IsColoredJonesFunction L J) ∧
      ∀ J : (Fin p → ℕ) → ℤ[T;T⁻¹], ColoredJones.IsColoredJonesFunction L J →
        IsQHolonomic (T 1 : ℤ[T;T⁻¹])
          (fun n : Fin p → ℕ => eval₂ (Int.castRingHom R) s⁻¹ (J n)) :=
  sorry

end QHolonomic
