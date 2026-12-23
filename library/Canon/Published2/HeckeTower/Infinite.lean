/-
The inductive limit of the tower of Hecke algebras of type A.
-/
import Canon.Hecke.Tower

/-!
# The Hecke algebra on infinitely many strands

## Main definitions

* `Published2.HeckeTower.InfiniteAlgebra R a b`: the inductive limit `H_∞` of the tower of Hecke
  algebras.
-/

namespace Published2.HeckeTower

/-- The **inductive limit `H_∞`** of the tower `H_1 → H_2 → H_3 → ⋯` of the Hecke algebras over `R`
with parameters `a` and `b`, along the maps that send each generator to the generator with the same
index: the algebra of finite expressions in infinitely many generators.  The maps of the tower are
injective, so that it is the union of the algebras `H_n`.

See more: andersen-ueno-rt-from-cft p.15
Convention: the tower starts with the algebra on zero strands, which is the ground ring like that on one strand; the source's algebras are those over `ℂ` with `(a, b) = (q - 1, q)`. -/
abbrev InfiniteAlgebra (R : Type*) [CommRing R] (a b : R) : Type _ := HeckeAlgebraB.Limit R a b

end Published2.HeckeTower
