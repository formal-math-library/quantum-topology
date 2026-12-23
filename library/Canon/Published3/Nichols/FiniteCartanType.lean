/-
Braidings of finite Cartan type.
-/
import Canon.Cluster.CartanCounterpart
import Canon.Published3.Hopf.DiagonalBraiding
import Mathlib.GroupTheory.OrderOfElement

/-!
# Braidings of finite Cartan type

The braidings of diagonal type whose Nichols algebras behave like the positive part of the quantum
group of a semisimple Lie algebra.  In rank two these are the braidings with
`q₀₁ q₁₀ = q₀₀ ^ (-a) = q₁₁ ^ (-b)` for two numbers `a`, `b` with the product at most `3`.

## Main definition

* `Published3.Nichols.IsFiniteCartanType q a`: the braiding with the matrix `q` is of finite Cartan
  type, with the Cartan matrix `a`.
-/

namespace Published3.Nichols

/-- A braiding of diagonal type with the matrix `q` is **of finite Cartan type** with the Cartan
matrix `(aᵢⱼ)` when this is a Cartan matrix of finite type and, for all `i` and `j`,

* `qᵢᵢ ≠ 1` and `qᵢⱼ qⱼᵢ = qᵢᵢ ^ aᵢⱼ`;
* `-aᵢⱼ` is less than the order of `qᵢᵢ` if this order is finite and `i ≠ j`.

See more: andruskiewitsch-schneider-pointed-hopf p.35 -/
structure IsFiniteCartanType {I k : Type*} [Finite I] [DecidableEq I] [Field k] (q : I → I → kˣ)
    (a : Matrix I I ℤ) : Prop where
  /-- The Cartan matrix is of finite type. -/
  isFiniteType : a.IsFiniteTypeCartan
  /-- The diagonal entries of the braiding matrix differ from `1`. -/
  ne_one : ∀ i, q i i ≠ 1
  /-- The Cartan condition. -/
  cartan : CartanCondition q a
  /-- The numbers `-aᵢⱼ` are less than the order of `qᵢᵢ`. -/
  neg_lt_orderOf : ∀ i j, i ≠ j → IsOfFinOrder (q i i) → -a i j < orderOf (q i i)

end Published3.Nichols
