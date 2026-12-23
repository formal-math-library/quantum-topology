/-
Skew fields of fractions of a ring.
-/
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Ring.Hom.Defs

/-!
# Skew fields of fractions

`IsSkewFieldOfFractions φ` says that the ring homomorphism `φ : A → K` into a division ring makes
`K` a skew field of fractions of `A`: it is injective and every element of `K` is a fraction with
numerator and denominator in `A`.

A ring has a skew field of fractions exactly when it is a domain in which any two nonzero
elements have a nonzero common right multiple, and the skew field of fractions is then unique up
to a unique isomorphism; see `Canon.Lemmas.RingTheory.OreDomain`.
-/

/-- A ring homomorphism `φ : A → K` into a division ring `K` exhibits `K` as a *skew field of
fractions* of the ring `A` when `φ` is injective and every element of `K` is a right fraction
`φ a * (φ b)⁻¹` with `a`, `b` in `A` and `b ≠ 0`.

See more: berenstein-zelevinsky-quantum-cluster p.39
See more: muller-skein-cluster-marked-surfaces p.26
Convention: the skew field of fractions is given by this characterisation and not by a construction; the denominators of the fractions stand on the right, as in Berenstein and Zelevinsky. -/
def IsSkewFieldOfFractions {A K : Type*} [Ring A] [DivisionRing K] (φ : A →+* K) : Prop :=
  Function.Injective φ ∧ ∀ x : K, ∃ a b : A, b ≠ 0 ∧ x = φ a * (φ b)⁻¹
