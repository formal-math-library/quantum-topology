/-
The summands of the reduced sums of small knots as functions of a primitive root of unity.
-/
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.DilogSum.Exponent
import Canon.VolumeConjecture.Modularity.Proofs.RootValues

/-!
# The summands of a q-Pochhammer sum at every primitive root

A summand of `DilogData` is defined at the root `exp (2πi/N)`.  If the part of the phase that is
not multiplied by `N` is integral and the part that is multiplied by `N` is half integral, it is a
power of the root times a sign times q-Pochhammer symbols, so it extends to every root of unity and
lies in `rootAlgebra`; there the identities of the values move to the other primitive roots.

## Main definitions

* `VolumeConjecture.ModularityAux.HasRootPhase`: the integrality of the phase.
* `VolumeConjecture.ModularityAux.summandAt`: the summand at an arbitrary root.
* `VolumeConjecture.ModularityAux.sumAt`: the sum at an arbitrary root.

## Main results

* `VolumeConjecture.ModularityAux.sumAt_root`: at `exp (2πi/N)` it is the sum of the data.
* `VolumeConjecture.ModularityAux.sumAt_mem_rootAlgebra`: it is a rational expression in the root.
-/

noncomputable section

open scoped Real ComplexConjugate

open Complex Finset VolumeConjecture.Expansion

open Canon (qPochhammer)
open Canon.QuantumDilog (root)

namespace VolumeConjecture.ModularityAux

variable {n N : ℕ} (D : DilogData n)

/-- The exponent of the root in a summand: the part of the phase not multiplied by `N`. -/
def powerExponent (k : Fin n → ℤ) : ℤ :=
  ⌊∑ i, ∑ j, D.quad i j * k i * k j + ∑ i, D.lin i * k i⌋

/-- The exponent of `-1` in a summand: twice the part of the phase multiplied by `N`. -/
def signExponent (k : Fin n → ℤ) : ℤ :=
  ⌊2 * ∑ i, D.linN i * k i⌋

/-- The two parts of the phase are integral. -/
def HasRootPhase : Prop :=
  ∀ k : Fin n → ℤ, (powerExponent D k : ℚ) = ∑ i, ∑ j, D.quad i j * k i * k j + ∑ i, D.lin i * k i ∧
    (signExponent D k : ℚ) = 2 * ∑ i, D.linN i * k i

/-- The summand at the root `z` of order `N`. -/
def summandAt (N : ℕ) (k : Fin n → ℤ) (z : ℂ) : ℂ :=
  (∏ j, qPochhammer z ((D.term j).index N k).toNat ^ (D.term j).sign) *
    ((-1) ^ signExponent D k * z ^ powerExponent D k)

/-- The sum at the root `z` of order `N`. -/
def sumAt (N : ℕ) (z : ℂ) : ℂ :=
  ∑ k ∈ D.indices N, summandAt D N k z

/-- At the root `exp (2πi/N)` the summand is that of the data. -/
theorem summandAt_root (hD : HasRootPhase D) (hN : N ≠ 0) (k : Fin n → ℤ) :
    summandAt D N k (root N) = D.summand N k := by
  obtain ⟨hp, hs⟩ := hD k
  have hN' : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hN
  have hp' := congrArg (fun r : ℚ => (r : ℂ)) hp
  have hs' := congrArg (fun r : ℚ => (r : ℂ)) hs
  push_cast at hp' hs'
  have e : 2 * (π : ℂ) * I / N * D.phase N (fun i => (k i : ℂ)) =
      (powerExponent D k : ℂ) * (2 * π * I / N) + (signExponent D k : ℂ) * (π * I) := by
    rw [hp', hs', DilogData.phase]
    simp only [add_mul, sum_add_distrib, mul_assoc, ← mul_sum]
    field_simp
    ring
  rw [summandAt, DilogData.summand, e, exp_add, exp_int_mul, exp_int_mul, exp_pi_mul_I, root,
    mul_comm ((-1 : ℂ) ^ signExponent D k)]

/-- At the root `exp (2πi/N)` the sum is that of the data. -/
theorem sumAt_root (hD : HasRootPhase D) (hN : N ≠ 0) :
    sumAt D N (root N) = ∑ k ∈ D.indices N, D.summand N k :=
  sum_congr rfl fun k _ => summandAt_root D hD hN k

/-- Conjugation acts on the root alone. -/
theorem conj_sumAt (N : ℕ) (z : ℂ) : conj (sumAt D N z) = sumAt D N (conj z) := by
  simp only [sumAt, summandAt, qPochhammer, map_sum, map_mul, map_prod, map_zpow₀, map_neg,
    map_one, map_sub, map_pow]

/-- The sum at a member of the algebra is in the algebra. -/
theorem sumAt_mem_rootAlgebra (hN : 0 < N) {F : PrimitiveRoot N → ℂ} (hF : F ∈ rootAlgebra N) :
    (fun z => sumAt D N (F z)) ∈ rootAlgebra N := by
  have h : ∀ k, (fun z => summandAt D N k (F z)) ∈ rootAlgebra N := fun k => by
    have e : (fun z => summandAt D N k (F z)) =
        (∏ j, (fun z => qPochhammer (F z) ((D.term j).index N k).toNat) ^ (D.term j).sign) *
          ((-1) ^ signExponent D k * F ^ powerExponent D k) := by
      funext z
      simp [summandAt, Finset.prod_apply]
    rw [e]
    exact mul_mem (prod_mem fun j _ =>
        zpow_mem_rootAlgebra hN (qPochhammer_mem_rootAlgebra hF _) _)
      (mul_mem (zpow_mem_rootAlgebra hN (neg_mem (one_mem _)) _) (zpow_mem_rootAlgebra hN hF _))
  have e : (fun z => sumAt D N (F z)) = ∑ k ∈ D.indices N, fun z => summandAt D N k (F z) := by
    funext z
    simp [sumAt, Finset.sum_apply]
  rw [e]
  exact sum_mem fun k _ => h k

/-- The sum at the inverse root is in the algebra. -/
theorem sumAt_inv_mem_rootAlgebra (hN : 0 < N) :
    (fun z : PrimitiveRoot N => sumAt D N z.1⁻¹) ∈ rootAlgebra N :=
  sumAt_mem_rootAlgebra D hN (F := (fun z : PrimitiveRoot N => z.1)⁻¹)
    (inv_mem_rootAlgebra hN self_mem_rootAlgebra)

end VolumeConjecture.ModularityAux

end
