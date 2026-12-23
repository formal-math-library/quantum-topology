import Canon.Topology.Knot.Khovanov.Frobenius
import Mathlib.RingTheory.Algebraic.MvPolynomial

noncomputable section

open scoped TensorProduct

namespace Khovanov.FrobeniusWideningAnyRing

/-- The printed case: in `R = ℤ[c]` the parameter `c` is the variable, transcendental over `ℤ`.
See more: Khovanov, A categorification of the Jones polynomial, §2.1-§2.2, pdf p. 6.
Catalogue: qt-def-khovanov-s-frobenius-algebra-a. -/
theorem transcendental_groundRing_c : Transcendental ℤ GroundRing.c :=
  MvPolynomial.transcendental_X ℤ ()

/-- The source's standing assumption fails at `R = ℤ`: no element of `ℤ` is transcendental over
`ℤ`, so `ℤ` is no polynomial ring `ℤ[c]` in a variable `c`.
See more: Khovanov, A categorification of the Jones polynomial, §2.1-§2.2, pdf p. 6.
Catalogue: qt-def-khovanov-s-frobenius-algebra-a. -/
theorem not_transcendental_int (x : ℤ) : ¬ Transcendental ℤ x := fun h =>
  h (by simpa using isAlgebraic_algebraMap (R := ℤ) (A := ℤ) x)

/-- At the instance `R = ℤ`, `c = 1`, the parameter `c = 1` is not transcendental over `ℤ`.
See more: Khovanov, A categorification of the Jones polynomial, §2.1-§2.2, pdf p. 6.
Catalogue: qt-def-khovanov-s-frobenius-algebra-a. -/
theorem not_transcendental_one : ¬ Transcendental ℤ (1 : ℤ) :=
  not_transcendental_int 1

/-- The counit at `R = ℤ`, `c = 1`: `ε(1) = -1`, `ε(X) = 1`.
See more: Khovanov, A categorification of the Jones polynomial, §2.2, eq. (15), pdf p. 6.
Catalogue: qt-def-khovanov-s-frobenius-algebra-a. -/
theorem deformedCounit_int_one :
    deformedCounit ℤ 1 1 = -1 ∧ deformedCounit ℤ 1 DualNumber.eps = 1 := by
  constructor <;> simp [deformedCounit, counit]

/-- The comultiplication at `R = ℤ`, `c = 1`: `Δ(1) = 1 ⊗ X + X ⊗ 1 + X ⊗ X`, `Δ(X) = X ⊗ X`.
See more: Khovanov, A categorification of the Jones polynomial, §2.2, unnumbered (eq. 11-15).
Catalogue: qt-def-khovanov-s-frobenius-algebra-a. -/
theorem deformedComul_int_one :
    deformedComul ℤ 1 1 = (1 : DualNumber ℤ) ⊗ₜ DualNumber.eps + DualNumber.eps ⊗ₜ 1 +
        DualNumber.eps ⊗ₜ DualNumber.eps ∧
      deformedComul ℤ 1 DualNumber.eps = DualNumber.eps ⊗ₜ[ℤ] (DualNumber.eps : DualNumber ℤ) := by
  constructor <;> simp [deformedComul, comul]

/-- The counit law `(ε ⊗ id) Δ(a) = a` holds at `R = ℤ`, `c = 1`.
See more: Khovanov, A categorification of the Jones polynomial, §2.2, unnumbered (eq. 11-15).
Catalogue: qt-def-khovanov-s-frobenius-algebra-a. -/
theorem counit_law_int_one (a : DualNumber ℤ) :
    TensorProduct.lid ℤ _ (LinearMap.rTensor _ (deformedCounit ℤ 1) (deformedComul ℤ 1 a)) = a := by
  have key : ∀ {R : Type} [CommRing R] (c : R) (b : DualNumber R),
      TensorProduct.lid R _ (LinearMap.rTensor _ (deformedCounit R c) (deformedComul R c b)) =
        b := by
    intro R _ c b
    simp [deformedComul, deformedCounit, comul, counit]
    ext <;> simp
    ring
  exact key 1 a

/-- The instance is not the undeformed one: at `c = 1` the counit differs from `Khovanov.counit`.
See more: Khovanov, A categorification of the Jones polynomial, §2.2, eq. (15), pdf p. 6.
Catalogue: qt-def-khovanov-s-frobenius-algebra-a. -/
theorem deformedCounit_int_one_ne_counit : deformedCounit ℤ 1 ≠ counit ℤ := fun h => by
  have := congrArg (fun f => f (1 : DualNumber ℤ)) h
  simp [deformedCounit, counit] at this

end Khovanov.FrobeniusWideningAnyRing
