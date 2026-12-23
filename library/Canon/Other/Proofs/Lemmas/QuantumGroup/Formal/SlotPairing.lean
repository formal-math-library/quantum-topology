import Canon.Other.Proofs.Lemmas.Algebra.Adic.DoubleSum
import Canon.Other.Proofs.Lemmas.Algebra.Adic.Sum
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors

/-!
# Pairing the coefficients of a tensor with tables in the slots

An element of a completed tensor power has coefficients `c J` that tend to zero. A table in every
slot, the values of a functional on the basis, gives the number `∑ c J ∏ f i (J i)`. Tables in all
slots but one give the coefficients of the partial evaluation in that slot.

## Main definitions

* `Canon.tensorPairing`: the number.
* `Canon.partialPairing`: the coefficients of the partial evaluation.

## Main results

* `Canon.hasAdicSum_partialPairing`: the partial evaluation as a sum in any module.
* `Canon.hasAdicSum_tensorPairing_update`: the table in the last slot is applied to it.
-/

noncomputable section

open PowerSeries

namespace Canon

variable {k P : Type*} [CommRing k] {n : ℕ} {c : (Fin n → P) → PowerSeries k}
  (hc : IsAdicNull (X : PowerSeries k) c)

/-- The number `∑ c J ∏ f i (J i)`. -/
def tensorPairing (f : Fin n → P → PowerSeries k) : PowerSeries k :=
  combinedCoefficient hc (fun J (_ : Unit) ↦ ∏ i, f i (J i)) ()

open scoped Classical in
/-- The coefficients of the partial evaluation that leaves the slot `i`. -/
def partialPairing (f : Fin n → P → PowerSeries k) (i : Fin n) : P → PowerSeries k :=
  combinedCoefficient hc fun J ↦ Pi.single (J i) (∏ j ∈ Finset.univ.erase i, f j (J j))

/-- The pairing is the sum of the terms. -/
theorem hasAdicSum_tensorPairing (f : Fin n → P → PowerSeries k) :
    HasAdicSum (X : PowerSeries k) (fun J ↦ c J * ∏ i, f i (J i)) (tensorPairing hc f) := fun N ↦
  ⟨(hc N).toFinset, fun s hs ↦ by
    obtain ⟨y, hy⟩ := dvd_combinedCoefficient_sub (e := fun J (_ : Unit) ↦ ∏ i,
      f i (J i)) hc N s hs ()
    exact ⟨y, by simpa [tensorPairing] using hy⟩⟩

/-- The coefficients of a partial evaluation tend to zero. -/
theorem isAdicNull_partialPairing (f : Fin n → P → PowerSeries k) (i : Fin n) :
    IsAdicNull (X : PowerSeries k) (partialPairing hc f i) := by
  classical
  exact isAdicNull_combinedCoefficient hc fun _ ↦ isAdicNull_single _ _

/-- The partial evaluation is the sum of the partially evaluated terms. -/
theorem hasAdicSum_partialPairing (f : Fin n → P → PowerSeries k) (i : Fin n) {M : Type*}
    [AddCommGroup M] [Module (PowerSeries k) M] (b : P → M) {x : M}
    (hx : HasAdicSum (X : PowerSeries k)
      (fun J ↦ c J • (∏ j ∈ Finset.univ.erase i, f j (J j)) • b (J i)) x) :
    HasAdicSum (X : PowerSeries k) (fun p ↦ partialPairing hc f i p • b p) x := by
  classical
  refine hasAdicSum_combinedCoefficient hc (fun J ↦ ?_) hx
  have e : (fun p ↦ (Pi.single (J i) (∏ j ∈ Finset.univ.erase i, f j (J j)) :
      P → PowerSeries k) p • b p) =
      Pi.single (J i) ((∏ j ∈ Finset.univ.erase i, f j (J j)) • b (J i)) := funext fun p ↦ by
    rcases eq_or_ne p (J i) with rfl | h
    · simp
    · simp [h]
  rw [e]
  exact hasAdicSum_single _ _

/-- A table applied to the partial evaluation is the pairing with it in that slot. -/
theorem hasAdicSum_tensorPairing_update (f : Fin n → P → PowerSeries k) (i : Fin n)
    (g : P → PowerSeries k) :
    HasAdicSum (X : PowerSeries k) (fun p ↦ partialPairing hc f i p * g p)
      (tensorPairing hc (Function.update f i g)) := by
  refine hasAdicSum_partialPairing hc f i g (M := PowerSeries k) ?_
  convert hasAdicSum_tensorPairing hc (Function.update f i g) using 2 with J
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), Function.update_self, mul_comm
    (g (J i)), smul_eq_mul, smul_eq_mul]
  refine congrArg (c J * ·) (congrArg (· * g (J i)) (Finset.prod_congr rfl fun j hj ↦ ?_))
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]

/-- Every sum of the terms is the pairing. -/
theorem eq_tensorPairing [IsDomain k] {f : Fin n → P → PowerSeries k} {z : PowerSeries k}
    (hz : HasAdicSum (X : PowerSeries k) (fun J ↦ c J * ∏ i, f i (J i)) z) :
    z = tensorPairing hc f :=
  hz.unique (fun _ h ↦ PowerSeries.ext fun N ↦ by
    obtain ⟨y, rfl⟩ := h (N + 1)
    simp [coeff_X_pow_mul']) (hasAdicSum_tensorPairing hc f)

end Canon

end
