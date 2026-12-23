/-
The coloured Jones function of a knot for a simple Lie algebra.
-/
import Canon.QuantumInvariant.LinkValue
import Canon.QuantumInvariant.WeightForm
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.FieldTheory.RatFunc.AsPolynomial

/-!
# The coloured Jones function of a knot for a simple Lie algebra

Let `C` be the Cartan datum of a simple Lie algebra, with index set `I` and determinant `D` of the
Cartan matrix.  The dominant weights are the combinations `∑ i, n i • ω_i` of the fundamental
weights with `n : I → ℕ`, and the simple module of highest weight `∑ i, n i • ω_i` is the colour
`V_n`.  The coloured Jones function of a knot sends `n` to the quantum invariant of the knot
coloured by `V_n`, a Laurent polynomial with integer coefficients in `q ^ (1 / (2 D))`.

The quantum invariant of a coloured framed link is `QuantumInvariant.IsLinkValue`, computed over
a field; here the field is `ℚ(X)` and the Laurent polynomials are `ℤ[T;T⁻¹]`, with `T` for
`q ^ (1 / (2 D))`, read in `ℚ(X)` at `T = X`.

## Main definitions

* `QuantumInvariant.IsColoredJonesFunction C K J`: the function `J : (I → ℕ) → ℤ[T;T⁻¹]` is the
  coloured Jones function of the knot `K` of `ℝ³` for the Cartan datum `C`.
-/

open scoped Manifold

namespace QuantumInvariant

open QuantumGroup LaurentPolynomial

/-- The function `J`, from `I → ℕ` to the Laurent polynomials `ℤ[T;T⁻¹]`, is the coloured Jones
function of the knot `K` of `ℝ³` for the Cartan datum `C` of a simple Lie algebra: `C` is such a
datum (`CartanDatum.IsSimple`: of finite type, indecomposable, with the symmetrizer `1` at a
short root, so that the Cartan matrix determines it), and for every `n : I → ℕ` the value in `ℚ(X)` of the Laurent polynomial `J n` at `T = X` is a value of the
quantum invariant of Reshetikhin and Turaev of the knot `K`, seen in the 3-sphere with the
framing zero and coloured by the simple module `V_n` whose highest weight has the coordinates
`n i` in the fundamental weights.

The quantum invariant is `QuantumInvariant.IsLinkValue` over the field `ℚ(X)` with `s = X`: the
quantum group has the parameter `v = X ^ D`, where `D` is the determinant of the Cartan matrix,
so with `q = v ^ 2` the variable `T` stands for `q ^ (1 / (2 D))`.

See more: garoufalidis-le-q-holonomic p.24
Convention: framing zero, so the unknot has the quantum dimension of the colour; `T` is `q ^ (1 / (2 D))` with `q = v ^ 2` and `v = T ^ D` the parameter of the quantum group, short roots of square length 2; a relation: no function satisfies it for a datum which is not simple. -/
def IsColoredJonesFunction {I : Type*} [Fintype I] [DecidableEq I] (C : CartanDatum I)
    (K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) (J : (I → ℕ) → ℤ[T;T⁻¹]) : Prop :=
  C.IsSimple ∧ ∀ n : I → ℕ,
    IsLinkValue C (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
      (⟨K.toSphere, fun _ => 0⟩ :
        Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
      (fun _ i => (n i : ℤ))
      (eval₂ (Int.castRingHom (RatFunc ℚ)) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
        (J n))

end QuantumInvariant
