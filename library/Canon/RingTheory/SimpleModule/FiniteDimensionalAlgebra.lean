import Canon.Algebra.Central.Simple
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.RingTheory.SimpleModule.Isotypic

universe u v w

namespace Module.Basis

variable {k : Type u} {A : Type v} {ι : Type w} [CommSemiring k] [Semiring A] [Algebra k A]

/-- The *structure constants* of a `k`-algebra `A` relative to a basis `b = (e_i)_i` of `A` as a
`k`-module: the scalars `a_{ij}^l ∈ k` with `e_i e_j = ∑_l a_{ij}^l e_l`, i.e. `a_{ij}^l` is the
`l`-th coordinate of the product `e_i e_j`. Once the basis is chosen, they determine the
multiplication of `A`.
Original citation: Milne (2020), Class Field Theory, Ch. IV.
See more: Stein, Algebraic Number Theory, a Computational Approach, 16.2; Morris, Introduction to
Arithmetic Groups, arXiv:math/0106063.
Catalogue: nt-def-structure-constants. -/
noncomputable def structureConstants (b : Basis ι k A) (i j l : ι) : k :=
  b.repr (b i * b j) l

end Module.Basis

section Isotypic

variable (R : Type u) (M : Type v) (S : Type w) [Ring R] [AddCommGroup M] [Module R M]
  [AddCommGroup S] [Module R S]

/-- An `R`-module `M` is *isotypic of type `S`* (of type the isomorphism class of the simple
module `S`) if `S` is simple and `M` is isomorphic to a direct sum of copies of `S`, indexed by
some type `ι` (here `ι →₀ S`); for a finitely generated `M` the sum is finite, `M ≅ m S`. Such an
`M` is semisimple, and the isotypic components of a semisimple module (Mathlib's
`isotypicComponent R M S`, the sum of all submodules isomorphic to `S`) are isotypic of pairwise
distinct types.
Original citation: Milne (2020), Class Field Theory, §1.
See more: Clark, Noncommutative algebra, §2.3; Voigt and Yuncken, Complex semisimple quantum groups
and representation theory, arXiv:1705.05661.
See more: webb-finite-group-rep-theory, Theorem 5.3.2, parenthetical remark, p. 79.
Catalogue: nt-def-isotypic-component-2. -/
def IsIsotypicOfSimpleType : Prop :=
  IsSimpleModule R S ∧ ∃ ι : Type v, Nonempty (M ≃ₗ[R] (ι →₀ S))

end Isotypic
