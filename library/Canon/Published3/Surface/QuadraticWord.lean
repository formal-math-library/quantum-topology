import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.GroupTheory.FreeGroup.Basic

/-!
# Quadratic words in standard form

A word in the generators of a free group is quadratic if every generator occurs in it exactly twice,
counted with its inverse. Up to an automorphism of the free group such a word is a product of
commutators `a b a⁻¹ b⁻¹` and squares `c c` of distinct generators. These products are the relators
of the groups of closed surfaces; the surface is orientable if there are no squares.

A factor is given by an element of `(X × X) ⊕ X`: two generators for their commutator, or one for
its square.

## Main definitions

* `Published3.quadraticWord l`: the product of the factors in the list `l`.
* `Published3.UsesEachGeneratorOnce l`: the factors use every generator exactly once.
-/

open commutatorElement

namespace Published3

variable {X : Type*}

/-- The quadratic word in standard form with the factors `l`: the product, in the order of the list,
of a commutator `a b a⁻¹ b⁻¹` for every pair `(a, b)` in it and a square `c c` for every single
generator `c`.

See more: standard notion (quadratic words: Lysenok, Myasnikov, A polynomial bound on solutions of quadratic
equations in free groups, arXiv:1107.1707, Proposition 2.1, Definition 2.2)
Convention: commutators and squares may be mixed, in any order, and the product is formed for every list; it is a quadratic word if no generator is used twice. -/
def quadraticWord (l : List ((X × X) ⊕ X)) : FreeGroup X :=
  (l.map <| Sum.elim (fun p => ⁅FreeGroup.of p.1, FreeGroup.of p.2⁆) fun c =>
    FreeGroup.of c ^ 2).prod

/-- The factors `l` of a quadratic word in standard form use every generator exactly once, each of
them in one commutator or in one square. Their product is then quadratic in all the generators.

See more: standard notion (quadratic words: Lysenok, Myasnikov, A polynomial bound on solutions of quadratic
equations in free groups, arXiv:1107.1707, Proposition 2.1, Definition 2.2) -/
def UsesEachGeneratorOnce (l : List ((X × X) ⊕ X)) : Prop :=
  (l.flatMap <| Sum.elim (fun p => [p.1, p.2]) fun c => [c]).Nodup ∧
    ∀ x, .inr x ∈ l ∨ ∃ y, .inl (x, y) ∈ l ∨ .inl (y, x) ∈ l

end Published3
