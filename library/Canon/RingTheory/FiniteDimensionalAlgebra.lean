import Mathlib.LinearAlgebra.FiniteDimensional.Defs

/-!
# Finite-dimensional algebras over a field

Over a field `k`, the algebras of the theory of central simple algebras and Brauer groups are
rings that contain `k` in their centre and have finite dimension over it. Mathlib's
`Algebra k A` supplies the ring homomorphism `k → A` with central image;
`Algebra.IsFiniteDimensional k A` adds the two remaining conditions.
-/

/-- A finite-dimensional algebra over a field `k`: a ring `A`, commutative or not, with a
`k`-algebra structure (a ring homomorphism `algebraMap k A : k → A` whose values commute with
every element of `A`) such that this homomorphism is injective and `A`, as a vector space over
`k` through it, has finite dimension.

Original citation: Milne (2020), Class Field Theory, p.128.
See more: Stacks Project, Tag 073Y and Tag 073Z
See more: clay-harmonic-analysis-trace-formula p.370
Original citation: Poonen (2017), Rational points on varieties, p.30.
See more: Stacks Project, Tag 073Z -/
structure Algebra.IsFiniteDimensional (k : Type*) (A : Type*) [Field k] [Ring A] [Algebra k A] :
    Prop where
  /-- The structure map embeds `k` into `A`. -/
  injective_algebraMap : Function.Injective (algebraMap k A)
  /-- `A` has finite dimension over `k`. -/
  finiteDimensional : FiniteDimensional k A
