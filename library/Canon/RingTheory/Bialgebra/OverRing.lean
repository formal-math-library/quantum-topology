import Mathlib.RingTheory.Bialgebra.Basic

/-!
# Bialgebras over a commutative ring

`BialgebraOver A B` is the structure of a bialgebra over the commutative ring `A` on `B`: a
comultiplication `μ : B → B ⊗ B` and a counit `ε : B → A` making `B` a coalgebra, a multiplication
and a unit making `B` an associative algebra, the two being compatible. It is Mathlib's
`Bialgebra A B` under the name that the sources use.
-/

/-- A bialgebra over a commutative ring `A`: an `A`-module `B` with `A`-linear maps
`μ : B → B ⊗ B`, `ε : B → A`, `m : B ⊗ B → B` and `e : A → B` such that `(B, μ, ε)` is a coalgebra
(`μ` is coassociative and `ε` is a counit for it on both sides), `(B, m, e)` is an associative
algebra with unit, and `μ` and `ε` are morphisms of algebras.

See more: hazewinkel-formal-groups p.255
Original citation: May, Ponto (2012), More Concise Algebraic Topology: Localization, Completion, and Model Categories, p.451.
See more: Grinberg–Reiner, Hopf Algebras in Combinatorics, arXiv:1409.8356, Definition 1.3.7,
Proposition 1.3.5; Voigt–Yuncken, Complex semisimple quantum groups and representation theory,
arXiv:1705.05661, Definition 1.1; Isaev, Lectures on quantum groups and Yang-Baxter equations,
arXiv:2206.08902, Definition 2
Convention: Mathlib's `Bialgebra A B`, where the multiplication `m` and the unit `e` are the product of the semiring `B` and its `algebraMap`, the comultiplication `μ` is `Coalgebra.comul` and the counit `ε` is `Coalgebra.counit`; the condition that `m` and `e` be morphisms of coalgebras is equivalent to the one on `μ` and `ε` and is not a field; the ground ring may be any commutative semiring. -/
abbrev BialgebraOver (A : Type*) (B : Type*) [CommSemiring A] [Semiring B] : Type _ :=
  Bialgebra A B
