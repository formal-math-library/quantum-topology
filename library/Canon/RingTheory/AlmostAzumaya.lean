/-
Affine almost Azumaya algebras.
-/
import Canon.RingTheory.PrimeRing
import Mathlib.Algebra.Algebra.Subalgebra.Centralizer
import Mathlib.RingTheory.FiniteType

/-!
# Affine almost Azumaya algebras

An algebra over a field is called affine almost Azumaya when it is finitely generated as an
algebra, prime, and finitely generated as a module over its centre.
-/

/-- A `k`-algebra `A` is *affine almost Azumaya* when it is finitely generated as a `k`-algebra,
it is a prime ring, and it is finitely generated as a module over its centre.

See more: korinman-unicity-reduced-stated p.2 -/
def IsAffineAlmostAzumaya (k : Type*) (A : Type*) [Field k] [Ring A] [Algebra k A] : Prop :=
  Algebra.FiniteType k A ∧ IsPrimeRingB A ∧ Module.Finite (Subalgebra.center k A) A
