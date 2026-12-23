/-
Highest weight vectors of the simple weight representations of a quantum group.
-/
import Canon.Published3.QuantumGroup.WeightRep
import Mathlib.CategoryTheory.Simple

/-!
# Simple representations with a highest weight vector

The simple representation `L(x)` of a quantum group with highest weight `x` has a highest weight
vector `v`, unique up to a scalar.  The coefficient of `v` in the vectors of `L(x)` is a linear
form.

## Main definitions

* `Published3.QuantumGroup.WeightRep.IsSimpleHighest M x v`: the representation `M` is `L(x)`, with
  the highest weight vector `v`.
* `Published3.QuantumGroup.WeightRep.IsHighestCoefficient M x v φ`: moreover the linear form `φ` is
  the coefficient of `v`.
-/

universe u

namespace Published3.QuantumGroup.WeightRep

open _root_.QuantumGroup

variable {I : Type*} {C : CartanDatum I} {X : Type*} [AddCommGroup X] {α : I → X} {h : I → X →+ ℤ}
  {D : ∀ i j, h i (α j) = C.cartan i j} {k : Type u} [Field k] {q : kˣ}

/-- The weight representation `M` of a quantum group is the **simple representation `L(x)` of
highest weight** `x`, with the highest weight vector `v`: it is a simple object of the category of
weight representations, and `v` is a nonzero vector of weight `x` that all the `E_i` kill.

See more: standard notion (Jeong, Kang and Kashiwara, Crystal bases for quantum generalized Kac-Moody algebras,
arXiv:math/0305390, Section 2 (highest weight modules, V(λ)); Voigt and Yuncken, Complex semisimple
quantum groups and representation theory, arXiv:1705.05661)
Convention: over any field, at any unit `q` and for any root datum. -/
structure IsSimpleHighest (M : WeightRep D k q) (x : X) (v : M.V) : Prop where
  /-- The representation is simple. -/
  simple : CategoryTheory.Simple M
  /-- The vector `v` is not zero. -/
  ne_zero : v ≠ 0
  /-- The vector `v` has weight `x`. -/
  mem_weight : v ∈ M.weight x
  /-- The `E_i` kill the vector `v`. -/
  E_eq_zero : ∀ i, M.E i v = 0

/-- The linear form `φ` is the **coefficient of the highest weight vector** `v` in the vectors of
the simple representation `M` of highest weight `x`: it has the value `1` at `v` and the value `0`
at the vectors of all other weights.

See more: standard notion (Etingof–Varchenko, Exchange dynamical quantum groups, §2)
Convention: if no sum of simple roots is zero, as in finite type, the vectors of weight `x` are the multiples of `v`, and `φ` is unique. -/
structure IsHighestCoefficient (M : WeightRep D k q) (x : X) (v : M.V) (φ : Module.Dual k M.V) :
    Prop extends M.IsSimpleHighest x v where
  /-- The coefficient of `v` in `v` is `1`. -/
  apply_vector : φ v = 1
  /-- The coefficient of `v` in a vector of another weight is `0`. -/
  apply_eq_zero : ∀ y, y ≠ x → ∀ w ∈ M.weight y, φ w = 0

end Published3.QuantumGroup.WeightRep
