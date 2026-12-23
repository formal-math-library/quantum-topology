/-
The evaluation of the quantum torus at `q = 1`.
-/
import Canon.Lemmas.Skein.QuantumTorus

/-!
# The quantum torus at `q = 1`

When the parameter `t` of the quantum torus `R⟨M^±1, L^±1⟩/(LM = t²ML)` is specialised to a square
root of one, the generators `L` and `M` commute, and an operator becomes a Laurent polynomial in
two commuting variables.

## Main definition

* `Published3.QHolonomic.classicalTorus φ t ht`: the ring homomorphism, for a homomorphism `φ` of
  the scalars with `φ t * φ t = 1`.
-/

noncomputable section

namespace Published3.QHolonomic

open Skein (QuantumTorus detForm)

variable {R S : Type*} [CommRing R] [CommRing S]

/-- The **evaluation at `q = 1` of the quantum torus** `R⟨M^±1, L^±1⟩/(LM = t²ML)`, `q = t²`: the
ring homomorphism to the commutative Laurent polynomials `S[L^±1, M^±1]` that sends `L` and `M` to
the variables of the same names and is `φ` on the scalars, where `φ : R →+* S` is a ring
homomorphism that sends `t` to a square root of one.  The basis vector `e (a, b)`, which is
`t ^ (-a b) L ^ a M ^ b`, goes to the same monomial with the sign `φ t ^ (a b)`.

See more: garoufalidis-characteristic-deformation p.3
Convention: the source evaluates operators without negative powers; `L = e (1, 0)` and `M = e (0, 1)`, and `L ^ a * M ^ b` is the monomial with exponent `(a, b)` of the group algebra `S[ℤ × ℤ]`. -/
def classicalTorus (φ : R →+* S) (t : Rˣ) (ht : φ t * φ t = 1) :
    QuantumTorus R t detForm →+* AddMonoidAlgebra S (ℤ × ℤ) :=
  letI : Algebra R (AddMonoidAlgebra S (ℤ × ℤ)) :=
    ((algebraMap S (AddMonoidAlgebra S (ℤ × ℤ))).comp φ).toAlgebra
  let s : Sˣ := Units.map φ t
  (QuantumTorus.lift (B := AddMonoidAlgebra S (ℤ × ℤ))
    (fun p => AddMonoidAlgebra.single p ((s ^ (p.1 * p.2) : Sˣ) : S))
    (fun p r => by
      have hs : s ^ (2 : ℤ) = 1 := Units.ext ((pow_two _).trans ht)
      have hφ : φ ((t ^ detForm p r : Rˣ) : R) = ((s ^ detForm p r : Sˣ) : S) :=
        congrArg Units.val (map_zpow (Units.map (φ : R →* S)) t _)
      have hk : detForm p r + (p + r).1 * (p + r).2 =
          p.1 * p.2 + r.1 * r.2 + 2 * (p.1 * r.2) := by
        simp only [detForm, AddMonoidHom.mk'_apply, Prod.fst_add, Prod.snd_add]
        ring
      have h : s ^ detForm p r * s ^ ((p + r).1 * (p + r).2) =
          s ^ (p.1 * p.2) * s ^ (r.1 * r.2) := by
        rw [← zpow_add, hk, zpow_add, zpow_mul s 2, hs, one_zpow, mul_one, zpow_add]
      rw [AddMonoidAlgebra.single_mul_single, Algebra.smul_def, ← Units.val_mul, ← h, Units.val_mul,
        ← hφ]
      refine Eq.trans ?_ (AddMonoidAlgebra.single_mul_single ..).symm
      rw [zero_add]
      rfl)
    (by simp [AddMonoidAlgebra.one_def])).toRingHom

end Published3.QHolonomic

end
