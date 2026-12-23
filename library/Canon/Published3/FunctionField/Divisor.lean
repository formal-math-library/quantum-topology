/-
Divisors of an algebraic function field of one variable.
-/
import Canon.Lemmas.AlgebraicSet.PlaceOrder
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.RingTheory.LocalRing.ResidueField.Basic

/-!
# Divisors of a function field

Let `K` be an algebraic function field of one variable over a field `k`. Its places
`AlgebraicSet.Place k K` are the discrete valuation rings of `K` that contain `k`, the closed points
of a curve. A divisor is a finite formal sum of places with integer coefficients, an element of
`AlgebraicSet.Place k K →₀ ℤ`.

* `Published3.FunctionField.placeDegree x`: the degree of a place, that of its residue field.
* `Published3.FunctionField.degree D`: the degree of a divisor.
* `Published3.FunctionField.principalDivisor f`: the divisor of the zeros and poles of `f`.
* `Published3.FunctionField.divisorLattice D x`: the elements of `K` whose order at the place `x` is
  at least `-D(x)`.
-/

namespace Published3.FunctionField

open AlgebraicSet

variable {k K : Type*} [Field k] [Field K] [Algebra k K]

/-- The **degree** of a place `x` of `K` over `k`: the dimension over `k` of the residue field of
its valuation ring.

Original citation: Stichtenoth, Algebraic Function Fields and Codes.
See more: standard notion (Clark, Algebraic Curves: An Algebraic Approach, Section 1.4; Poonen, Lectures on
rational points on curves, Definition 2.2.1)
Convention: the value is 0 if the residue field has infinite dimension over k, which does not happen in a function field of one variable. -/
noncomputable def placeDegree (x : Place k K) : ℕ :=
  letI : Algebra k x.ring :=
    ((algebraMap k K).codRestrict x.ring.toSubring x.algebraMap_mem).toAlgebra
  Module.finrank k (IsLocalRing.ResidueField x.ring)

/-- The **degree** of a divisor `D = ∑ D(x) x`: the integer `∑ D(x) deg x`. If `k` is algebraically
closed, all places have the degree one, and it is the sum of the coefficients.

Original citation: Stichtenoth, Algebraic Function Fields and Codes.
See more: standard notion (Clark, Algebraic Curves: An Algebraic Approach, Section 2.1; Edixhoven, van der
Geer, Moonen, Abelian Varieties) -/
noncomputable def degree (D : Place k K →₀ ℤ) : ℤ :=
  D.sum fun x n => n * placeDegree x

open scoped Classical in
/-- The **principal divisor** of an element `f` of `K`, `(f) = ∑ ord_x(f) x`: its coefficient at a
place is the order of `f` there, positive at a zero and negative at a pole.

Original citation: Stichtenoth, Algebraic Function Fields and Codes.
See more: standard notion (Clark, Algebraic Curves: An Algebraic Approach, Section 2.1; Edixhoven, van der
Geer, Moonen, Abelian Varieties)
Convention: the divisor of 0 is 0; so is that of an element with infinitely many zeros and poles, which does not occur in a function field of one variable. -/
noncomputable def principalDivisor (f : K) : Place k K →₀ ℤ :=
  if h : (Function.support fun x : Place k K => x.ord f).Finite then Finsupp.ofSupportFinite _ h
  else 0

/-- The **local lattice** of the divisor `D` at the place `x`: the elements `f` of `K` with
`ord_x(f) ≥ -D(x)`, together with `0`. An adele belongs to the space `R(D)` of the divisor if its
component at each place lies in this lattice.

Original citation: Serre, Algebraic Groups and Class Fields.
See more: standard notion (Takhtajan, Quantum field theories on algebraic curves I. Additive bosons,
arXiv:0812.0169, Section 2.1; Clark, Algebraic Curves: An Algebraic Approach) -/
def divisorLattice (D : Place k K →₀ ℤ) (x : Place k K) : Submodule k K where
  carrier := {f | f = 0 ∨ -D x ≤ x.ord f}
  zero_mem' := Or.inl rfl
  add_mem' := by
    intro f g hf hg
    rcases eq_or_ne f 0 with rfl | hf0
    · rwa [zero_add]
    rcases eq_or_ne g 0 with rfl | hg0
    · rwa [add_zero]
    rcases eq_or_ne (f + g) 0 with h0 | h0
    · exact Or.inl h0
    exact Or.inr ((le_min (hf.resolve_left hf0) (hg.resolve_left hg0)).trans
      (x.le_ord_add h0 hf0 hg0))
  smul_mem' := by
    intro c f hf
    rcases eq_or_ne c 0 with rfl | hc
    · exact Or.inl (zero_smul k f)
    rcases eq_or_ne f 0 with rfl | hf0
    · exact Or.inl (smul_zero c)
    refine Or.inr ?_
    rw [Algebra.smul_def, x.ord_mul (by simpa using hc) hf0, x.ord_algebraMap, zero_add]
    exact hf.resolve_left hf0

end Published3.FunctionField
