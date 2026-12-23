/-
The exponent of Etingof and Gelaki in the involutory case: statements.
-/
import Canon.RingTheory.HopfAlgebra.SweedlerPower
import Canon.RingTheory.HopfAlgebra.TwistedExponent
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.SimpleModule.Basic

/-!
# The two exponents of an involutory Hopf algebra

* `Hopf.twistedExponent_eq_exponent_of_antipode_sq`: when the antipode squares to the identity,
  the exponent of Etingof and Gelaki is the untwisted exponent.
-/

namespace Hopf

/-- For a Hopf algebra over a field whose antipode is bijective and squares to the identity, the
exponent of Etingof and Gelaki is the least positive `n` with `m_n ∘ Δ_n` trivial; when moreover
the field is algebraically closed of characteristic zero and the Hopf algebra is semisimple, it
is the exponent of Kashina, Sommerhäuser and Zhu, that of the regular representation. Infinity
is recorded as `0` in all three exponents.

Catalogue: qt-thm-w-ref-add-exponentegagrees -/
theorem twistedExponent_eq_exponent_of_antipode_sq
    {k H : Type*} [Field k] [Ring H] [HopfAlgebra k H]
    (hinv : (HopfAlgebra.antipode k : H →ₗ[k] H) ∘ₗ HopfAlgebra.antipode k = LinearMap.id)
    (hS : Function.Bijective (HopfAlgebra.antipode k : H → H)) :
    twistedExponent k H hS = exponent k H ∧
      (IsAlgClosed k → CharZero k → IsSemisimpleRing H →
        twistedExponent k H hS = moduleExponent (Algebra.lmul k H)) := sorry

end Hopf
