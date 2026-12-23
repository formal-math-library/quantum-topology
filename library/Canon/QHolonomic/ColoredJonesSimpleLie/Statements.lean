import Canon.QHolonomic.Holonomic
import Canon.QuantumInvariant.LinkValue
import Canon.RootSystem.TypeG2
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.FieldTheory.RatFunc.AsPolynomial

/-!
# The coloured Jones function of a simple Lie algebra is `q`-holonomic

The theorem of Garoufalidis and Lê for a simple Lie algebra other than `G₂`: the quantum
invariants of a knot coloured by the simple modules, as a function of the coordinates of the
highest weight in the fundamental weights, form a `q`-holonomic function, which is determined by
its recursion relations and finitely many of its values.  The invariants are computed over the
field `ℚ(X)`, where `X` stands for `q ^ (1 / (2 D))` and `D` is the determinant of the Cartan
matrix.
-/

open scoped Manifold

namespace QHolonomic

open LaurentPolynomial in
/-- Let `C` be the Cartan datum of a simple Lie algebra that is not of type `G₂`, with index set
`I` and determinant `D` of the Cartan matrix, and let `L` be a knot in the 3-sphere, with the
framing zero.  The quantum invariants of `L` are computed over `ℚ(X)` with
`X = q ^ (1 / (2 D))`, and `ℤ[q, q⁻¹]` acts on the values through the ring homomorphism that
sends `q` to `X ^ (2 D)`.  Then there is a function
`J` on `I → ℕ` such that `J n` is the quantum invariant of `L` coloured by the simple module
whose highest weight has the coordinates `n` in the fundamental weights; and for every such
function: every `J n` is a Laurent polynomial in `X` with integer coefficients; the function `J`
is `q`-holonomic; and there is a finite set of colours such that every function killed by the
recursion ideal of `J` and equal to `J` on this set is `J`.

Catalogue: qt-thm-q-holonomicity-of-the-colored-jones-function-general-lie-alg
Convention: the knot lies in the 3-sphere with framing zero; the invariant is computed on closed braids over the rational functions in `X = q ^ (1 / (2 D))`; the recursion relations are all the elements of the recursion ideal.
First proved or stated (we believe): Garoufalidis, Lê (2005), The colored Jones function is q-holonomic. -/
theorem coloredJones_simpleLie_isQHolonomic {I : Type*} [Fintype I] [DecidableEq I]
    (C : QuantumGroup.CartanDatum I) (hC : C.IsSimple) (hG : ¬ C.IsTypeG2)
    (L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (hL : L.framing 0 = 0) :
    let qAction : Algebra ℤ[T;T⁻¹] (RatFunc ℚ) :=
      (eval₂ (Int.castRingHom (RatFunc ℚ))
        (Units.mk0 RatFunc.X RatFunc.X_ne_zero ^ (2 * C.index))).toAlgebra
    (∃ J : (I → ℕ) → RatFunc ℚ, ∀ n : I → ℕ,
      QuantumInvariant.IsLinkValue C (Units.mk0 RatFunc.X RatFunc.X_ne_zero) L
        (fun _ i => (n i : ℤ)) (J n)) ∧
    ∀ J : (I → ℕ) → RatFunc ℚ,
      (∀ n : I → ℕ, QuantumInvariant.IsLinkValue C (Units.mk0 RatFunc.X RatFunc.X_ne_zero) L
        (fun _ i => (n i : ℤ)) (J n)) →
      (∀ n, ∃ p : ℤ[T;T⁻¹],
        J n = eval₂ (Int.castRingHom (RatFunc ℚ)) (Units.mk0 RatFunc.X RatFunc.X_ne_zero) p) ∧
      IsQHolonomic (T 1 : ℤ[T;T⁻¹]) J ∧
      ∃ F : Finset (I → ℕ), ∀ g : (I → ℕ) → RatFunc ℚ,
        recursionIdeal (T 1 : ℤ[T;T⁻¹]) J ≤ recursionIdeal (T 1 : ℤ[T;T⁻¹]) g →
          (∀ n ∈ F, g n = J n) → g = J :=
  sorry

end QHolonomic
