import Canon.Other.Proofs.QuantumInvariant.HabiroRing.Evaluation

/-!
# Computing in the Habiro ring from representatives
-/

open Polynomial Finset

namespace Canon.HabiroRing

variable {R : Type*} [CommRing R]

/-- Evaluation may be computed from a representative at any level not below the order. -/
lemma eval_eq_aeval {A : Type*} [CommRing A] [Algebra R A] {x : A} (hx : IsOfFinOrder x)
    (f : HabiroRing R) {n : ℕ}
    (hn : orderOf x ≤ n) {p : R[X]} (hp : proj n f = Ideal.Quotient.mk _ p) :
    eval x hx f = aeval x p := by
  simp only [eval, RingHom.comp_apply, ← factor_proj f hn, hp, Ideal.Quotient.factor_mk,
    Ideal.Quotient.lift_mk]
  rfl

lemma coeff_taylorOne (f : HabiroRing R) {k n : ℕ} (hk : k < n) {p : R[X]}
    (hp : proj n f = Ideal.Quotient.mk _ p) :
    PowerSeries.coeff k (taylorOne f) = (taylor 1 p).coeff k :=
  (PowerSeries.coeff_mk k fun i => taylorCoeff i (proj (i + 1) f)).trans (taylorCoeff_proj f hk hp)

end Canon.HabiroRing
