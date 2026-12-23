import Canon.Lemmas.QuantumTorus.OreDomain
import Mathlib.RingTheory.OreLocalization.Ring

/-!
# The skew field of fractions of a quantum torus

A quantum torus over a commutative domain is an Ore domain, so it embeds in a division ring all
of whose elements are fractions of elements of the quantum torus. For the Chekhov–Fock algebra of
an ideal triangulation this is the division algebra of non-commutative rational fractions in the
edge variables, between which the coordinate changes of quantum Teichmüller theory are defined.

## Main definitions

* `Skein.QuantumTorus.FractionField R q ω`: the skew field of fractions, a division ring and an
  `R`-algebra.
* `Skein.QuantumTorus.toFractionField q ω`: the embedding of the quantum torus, a homomorphism
  of `R`-algebras; `Skein.QuantumTorus.FractionField.of q ω` is its underlying function.
-/

namespace Skein

namespace QuantumTorus

/-- The skew field of fractions of the quantum torus `QuantumTorus R q ω` over a commutative
domain `R`: the localization of the quantum torus at its non-zero elements, which form an Ore
set. It is a division ring and an `R`-algebra; each of its elements is a left fraction `Q⁻¹ P`
and a right fraction `P Q⁻¹` of elements `P`, `Q ≠ 0` of the quantum torus, and two fractions are
equal exactly when they become equal after bringing them to a common denominator.

See more: le-quantum-teichmuller-trace-map p.4 ; bonahon-liu-quantum-teichmuller-representations p.18 ; hiatt-quantum-traces p.5
Convention: fractions are left fractions `Q⁻¹ P`; each is also a right fraction `P Q⁻¹`. -/
abbrev FractionField (R : Type*) [CommRing R] [IsDomain R] (q : Rˣ) {Λ : Type*} [AddCommGroup Λ]
    [UniqueSums Λ] (ω : Λ →+ Λ →+ ℤ) : Type _ :=
  OreLocalization (nonZeroDivisors (QuantumTorus R q ω)) (QuantumTorus R q ω)

variable {R : Type*} [CommRing R] [IsDomain R] {q : Rˣ} {Λ : Type*} [AddCommGroup Λ]
  [UniqueSums Λ] {ω : Λ →+ Λ →+ ℤ}

/-- The fraction with numerator `P` and denominator `1`, as a bare function from the quantum
torus to its skew field of fractions. It is the function underlying `toFractionField`. -/
noncomputable def FractionField.of (q : Rˣ) (ω : Λ →+ Λ →+ ℤ) (P : QuantumTorus R q ω) :
    FractionField R q ω :=
  OreLocalization.numeratorHom P

/-- The embedding of a quantum torus into its skew field of fractions, sending `P` to the
fraction with numerator `P` and denominator `1`, as a homomorphism of `R`-algebras. -/
noncomputable def toFractionField (q : Rˣ) (ω : Λ →+ Λ →+ ℤ) :
    QuantumTorus R q ω →ₐ[R] FractionField R q ω :=
  { (OreLocalization.numeratorRingHom : QuantumTorus R q ω →+* FractionField R q ω) with
    commutes' := fun _ => rfl }

end QuantumTorus

end Skein
