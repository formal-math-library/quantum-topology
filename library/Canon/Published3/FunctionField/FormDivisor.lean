/-
The divisor of a differential on a function field.
-/
import Canon.Lemmas.AlgebraicSet.PlaceOrder
import Mathlib.RingTheory.Kaehler.Basic

/-!
# The divisor of a differential

Let `K` be a function field of one variable over `k`. At a place `x` a differential is written
`f dt`, where `t` has a simple zero at `x`, and its order at `x` is that of `f`. The orders at all
places form the divisor of the differential.

## Main definitions

* `Published3.FunctionField.formOrder x ω`: the order of a differential at a place.
* `Published3.FunctionField.formDivisor ω`: the divisor of a differential.
-/

namespace Published3.FunctionField

open AlgebraicSet KaehlerDifferential

variable {k K : Type*} [Field k] [Field K] [Algebra k K]

open scoped Classical in
/-- The **order** of a differential `ω` at the place `x`: the order of `f` at `x`, where `ω = f dt`
for an element `t` of order one at `x`.

Original citation: Milne (2017), Modular Functions and Modular Forms (Elliptic Modular Curves), p.21.
See more: Clark, Algebraic Curves: An Algebraic Approach, Chapter 4, §2
Original citation: Serre, Algebraic Groups and Class Fields.
See more: standard notion (Takhtajan, Quantum field theories on algebraic curves I. Additive bosons,
arXiv:0812.0169, Sections 2.2 and 2.3; Gathmann, Plane Algebraic Curves)
Convention: the compact Riemann surface of the first source is given by its field `K` of meromorphic functions over `k = ℂ`, its points being the places; over an algebraically closed field `k` the order does not depend on the choice of `t`; the order of the differential 0 is 0, as the order of the function 0. -/
noncomputable def formOrder (x : Place k K) (ω : Ω[K⁄k]) : ℤ :=
  if h : ∃ f t : K, x.ord t = 1 ∧ ω = f • D k K t then x.ord h.choose else 0

open scoped Classical in
/-- The **divisor** of a differential `ω` of a function field of one variable: its coefficient at a
place is the order of `ω` there, positive at a zero and negative at a pole.

Original citation: Milne (2017), Modular Functions and Modular Forms (Elliptic Modular Curves), p.21.
See more: Clark, Algebraic Curves: An Algebraic Approach, Chapter 4, §2
Original citation: Serre, Algebraic Groups and Class Fields.
See more: standard notion (Takhtajan, Quantum field theories on algebraic curves I. Additive bosons,
arXiv:0812.0169, Sections 2.2 and 2.3; Gathmann, Plane Algebraic Curves)
Convention: the compact Riemann surface of the first source is given by its field of meromorphic functions; the divisor of the differential 0 is 0; so is that of a differential with infinitely many zeros and poles, which does not occur in a function field of one variable over an algebraically closed field. -/
noncomputable def formDivisor (ω : Ω[K⁄k]) : Place k K →₀ ℤ :=
  if h : (Function.support fun x : Place k K => formOrder x ω).Finite then
    Finsupp.ofSupportFinite _ h
  else 0

end Published3.FunctionField
