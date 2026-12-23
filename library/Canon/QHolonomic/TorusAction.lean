import Canon.Lemmas.Skein.QuantumTorus
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Algebra.Algebra.Basic
import Mathlib.RingTheory.Ideal.Defs

/-!
# The quantum torus acting on discrete functions, and recurrence ideals

The quantum torus `𝒯 = R⟨M^±1, L^±1⟩/(LM = t²ML)` over a commutative ring `R` with a unit `t`
acts on functions `f : ℤ → R` by `(M f)(n) = t ^ (2 * n) * f n` and `(L f)(n) = f (n + 1)`. The
operators annihilating a given function form a left ideal, its recurrence ideal.

## Main definitions

* `QHolonomic.shiftScale t p`: the operator `f ↦ (n ↦ t ^ (2 * p.2 * n + p.1 * p.2) * f (n + p.1))`.
* `QHolonomic.torusAction t`: the action, an algebra map from the quantum torus to the
  endomorphisms of `ℤ → R`.
* `QHolonomic.recurrenceIdeal t f`: the left ideal of the operators annihilating `f`.
-/

namespace QHolonomic

variable {R : Type*} [CommRing R]

/-- The operator on functions `ℤ → R` attached to a pair of integers `p = (a, b)`: it sends `f`
to `n ↦ t ^ (2 * b * n + a * b) * f (n + a)`. This is `t ^ (-(a * b))` times the `b`-th power of
the scaling `f ↦ (n ↦ t ^ (2 * n) * f n)` followed by the `a`-th power of the shift
`f ↦ (n ↦ f (n + 1))`. -/
def shiftScale (t : Rˣ) (p : ℤ × ℤ) : Module.End R (ℤ → R) where
  toFun f n := ((t ^ (2 * p.2 * n + p.1 * p.2) : Rˣ) : R) * f (n + p.1)
  map_add' f g := by
    funext n
    simp only [Pi.add_apply, mul_add]
  map_smul' c f := by
    funext n
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

/-- The action of the quantum torus `R⟨M^±1, L^±1⟩/(LM = t²ML)` on discrete functions
`f : ℤ → R`, as an algebra map into the endomorphisms of `ℤ → R`: the generator `M` multiplies
the value at `n` by `t ^ (2 * n)` and the generator `L` shifts the argument by one,
`(L f)(n) = f (n + 1)`.

See more: le-colored-jones-a-polynomial p.2; le-tran-aj-conjecture p.1
Convention: the quantum torus is `Skein.QuantumTorus R t Skein.detForm` with `L = e (1, 0)` and `M = e (0, 1)`, so `e (a, b) = t ^ (-(a * b)) • L ^ a * M ^ b`. -/
noncomputable def torusAction (t : Rˣ) :
    Skein.QuantumTorus R t Skein.detForm →ₐ[R] Module.End R (ℤ → R) :=
  Skein.QuantumTorus.lift (shiftScale t)
    (fun a b => by
      apply LinearMap.ext
      intro f
      funext n
      have h : (2 * a.2 * n + a.1 * a.2) + (2 * b.2 * (n + a.1) + b.1 * b.2) =
          Skein.detForm a b + (2 * (a + b).2 * n + (a + b).1 * (a + b).2) := by
        simp only [Skein.detForm, AddMonoidHom.mk'_apply, Prod.fst_add, Prod.snd_add]
        ring
      simp only [shiftScale, Module.End.mul_apply, LinearMap.coe_mk, AddHom.coe_mk,
        LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul, Prod.fst_add]
      rw [← mul_assoc, ← mul_assoc, ← Units.val_mul, ← Units.val_mul, ← zpow_add, ← zpow_add, h,
        add_assoc]
      simp only [Prod.fst_add])
    (by
      apply LinearMap.ext
      intro f
      funext n
      simp [shiftScale])

/-- The recurrence ideal of a discrete function `f : ℤ → R`: the left ideal of the quantum
torus formed by the operators `P` with `P f = 0` under `torusAction`.

See more: le-colored-jones-a-polynomial p.2; le-tran-aj-conjecture p.1 -/
noncomputable def recurrenceIdeal (t : Rˣ) (f : ℤ → R) :
    Ideal (Skein.QuantumTorus R t Skein.detForm) where
  carrier := {P | torusAction t P f = 0}
  add_mem' := fun {P Q} hP hQ => by
    simp only [Set.mem_ofPred_eq] at hP hQ ⊢
    rw [map_add, LinearMap.add_apply, hP, hQ, add_zero]
  zero_mem' := by simp
  smul_mem' := fun c P hP => by
    simp only [Set.mem_ofPred_eq] at hP ⊢
    rw [smul_eq_mul, map_mul, Module.End.mul_apply, hP, map_zero]

end QHolonomic
