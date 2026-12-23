/-
The element exp e exp (-f) exp e of an sl₂ triple.
-/
import Mathlib.RingTheory.Nilpotent.Exp

/-!
# The Weyl element of an `sl₂` triple

On a finite-dimensional representation of `sl₂` the members `e` and `f` of the standard triple act
by nilpotent operators, and the operator `exp e · exp (-f) · exp e` carries the weight spaces of
weight `k` to those of weight `-k`.  For the Lefschetz operators `L` and `Λ` on the forms of a
Hermitian vector space it exchanges the degrees above and below the middle.

## Main definitions

* `Published3.weylElement e f`: the product `exp e · exp (-f) · exp e`.
-/

namespace Published3

/-- The **Weyl element** `exp e · exp (-f) · exp e` of an `sl₂` triple `e`, `h`, `f` of operators
with `e` and `f` nilpotent.  It lifts the reflection of the Weyl group of `sl₂`.

Original citation: Humphreys, Introduction to Lie algebras and representation theory.
See more: standard notion (Toledano Laredo, Quasi-Coxeter algebras, Dynkin diagram cohomology and quantum Weyl
groups, arXiv:math/0506529, Introduction, after Theorem 0.1)
Convention: `e` and `f` are elements of any algebra over the rational numbers; the exponential of an element is its series when the element is nilpotent, and zero otherwise. -/
noncomputable def weylElement {A : Type*} [Ring A] [Module ℚ A] (e f : A) : A :=
  IsNilpotent.exp e * IsNilpotent.exp (-f) * IsNilpotent.exp e

end Published3
