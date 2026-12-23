/-
The sums of small knots cleared of denominators, and their reductions modulo primes.
-/
import Canon.Other.Proofs.Lemmas.KnotPolynomial.Kashaev.RootSums
import Canon.VolumeConjecture.Modularity.Proofs.SummandRoots
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots

/-!
# Non-vanishing of a sum from its reduction modulo a prime

As `(q)_i (q⁻¹)_{N-1-i} = N`, a fixed power of `N` clears a q-Pochhammer sum of denominators: the
result is a polynomial in the root with integral coefficients, defined in every commutative ring.
If it is not zero at a root of the cyclotomic polynomial in some ring, for instance in `ℤ/p`, then
the sum is not zero at any primitive root.

## Main definitions

* `VolumeConjecture.ModularityAux.scaledSymbol`, `VolumeConjecture.ModularityAux.scaledSum`.

## Main results

* `VolumeConjecture.ModularityAux.scaledSum_eq_mul_sumAt`: the value at a primitive root.
* `VolumeConjecture.ModularityAux.sumAt_ne_zero_of_scaledSum`: the criterion.
-/

noncomputable section

open Finset Polynomial VolumeConjecture.Expansion

open Canon (qPochhammer map_qPochhammer)

namespace VolumeConjecture.ModularityAux

variable {n : ℕ} (D : DilogData n) {A B : Type*} [CommRing A] [CommRing B]

/-- The symbol `(q)_i ^ s` times `N ^ (-s)` if `s` is negative. -/
def scaledSymbol (N : ℕ) (q : A) (s : ℤ) (i : ℕ) : A :=
  if 0 ≤ s then qPochhammer q i ^ s.toNat
  else qPochhammer (q ^ (N - 1)) (N - 1 - i) ^ (-s).toNat

/-- The sum times the power of `N` that clears its denominators. -/
def scaledSum (N : ℕ) (q : A) : A :=
  ∑ k ∈ D.indices N,
    (∏ j, scaledSymbol N q (D.term j).sign ((D.term j).index N k).toNat) *
      ((-1) ^ (signExponent D k).natAbs * q ^ (powerExponent D k % N).toNat)

/-- The power of `N` that clears the denominators. -/
def denominatorExponent : ℕ :=
  ∑ j, (-(D.term j).sign).toNat

/-- Homomorphisms commute with the scaled symbols. -/
theorem map_scaledSymbol (f : A →+* B) (N : ℕ) (q : A) (s : ℤ) (i : ℕ) :
    f (scaledSymbol N q s i) = scaledSymbol N (f q) s i := by
  rw [scaledSymbol, scaledSymbol, apply_ite f, map_pow, map_pow, map_qPochhammer,
    map_qPochhammer, map_pow]

/-- Homomorphisms commute with the scaled sums. -/
theorem map_scaledSum (f : A →+* B) (N : ℕ) (q : A) :
    f (scaledSum D N q) = scaledSum D N (f q) := by
  simp [scaledSum, map_scaledSymbol]

variable {D} {N : ℕ} {z : ℂ}

/-- At a primitive root the scaled symbol is the symbol times a power of `N`. -/
theorem scaledSymbol_eq_mul_zpow (hz : IsPrimitiveRoot z N) {i : ℕ} (hi : i < N) (s : ℤ) :
    scaledSymbol N z s i = (N : ℂ) ^ (-s).toNat * qPochhammer z i ^ s := by
  have : NeZero N := ⟨by omega⟩
  rcases le_or_gt 0 s with hs | hs
  · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hs
    simp [scaledSymbol]
  · obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (neg_nonneg.2 hs.le)
    obtain rfl : s = -(k : ℤ) := by omega
    have hinv : z ^ (N - 1) = z⁻¹ := eq_inv_of_mul_eq_one_left <| by
      rw [← pow_succ, Nat.sub_add_cancel (by omega), hz.pow_eq_one]
    have h := Canon.Kashaev.qPochhammer_mul_inv hz (show N - 1 - i < N by omega)
    rw [show N - 1 - (N - 1 - i) = i by omega] at h
    rw [scaledSymbol, if_neg (not_le.2 hs), neg_neg, Int.toNat_natCast, hinv, zpow_neg,
      zpow_natCast, eq_mul_inv_iff_mul_eq₀ (pow_ne_zero _
        (Canon.Kashaev.qPochhammer_ne_zero hz hi)), ← mul_pow, mul_comm, h]

/-- At a primitive root the scaled sum is the sum times the power of `N`. -/
theorem scaledSum_eq_mul_sumAt (hN : 0 < N) (hz : IsPrimitiveRoot z N) :
    scaledSum D N z = (N : ℂ) ^ denominatorExponent D * sumAt D N z := by
  have : NeZero N := ⟨hN.ne'⟩
  rw [scaledSum, sumAt, mul_sum]
  refine sum_congr rfl fun k hk => ?_
  obtain ⟨-, hk⟩ := Finset.mem_filter.1 hk
  have hterm : ∀ j, scaledSymbol N z (D.term j).sign ((D.term j).index N k).toNat =
      (N : ℂ) ^ (-(D.term j).sign).toNat *
        qPochhammer z ((D.term j).index N k).toNat ^ (D.term j).sign := fun j =>
    scaledSymbol_eq_mul_zpow hz (by have := hk j; omega) _
  have hsign : ∀ t : ℤ, (-1 : ℂ) ^ t.natAbs = (-1 : ℂ) ^ t := fun t => by
    rcases Int.natAbs_eq t with h | h <;> conv_rhs => rw [h]
    · rw [zpow_natCast]
    · rw [zpow_neg, zpow_natCast, ← inv_pow, inv_neg, inv_one]
  have hpow : z ^ (powerExponent D k % N).toNat = z ^ powerExponent D k := by
    rw [← zpow_natCast, Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))]
    exact Canon.Kashaev.zpow_eq_zpow hz ⟨-(powerExponent D k / N), by
      rw [Int.emod_def]; ring⟩
  rw [summandAt, prod_congr rfl fun j _ => hterm j, prod_mul_distrib,
    prod_pow_eq_pow_sum, hsign, hpow, denominatorExponent]
  ring

/-- **The criterion**: a root of the cyclotomic polynomial in some ring at which the scaled sum is
not zero shows that the sum is not zero at any primitive root. -/
theorem sumAt_ne_zero_of_scaledSum (hN : 0 < N) (hz : IsPrimitiveRoot z N) {ω : A}
    (hω : (cyclotomic N A).IsRoot ω) (h : scaledSum D N ω ≠ 0) : sumAt D N z ≠ 0 := by
  intro h0
  have hev : ∀ {R : Type} [CommRing R] [Algebra ℤ R] (x : R),
      aeval x (scaledSum D N (X : ℤ[X])) = scaledSum D N x := fun x => by
    rw [← AlgHom.coe_toRingHom, map_scaledSum]
    simp
  have hdvd : cyclotomic N ℤ ∣ scaledSum D N (X : ℤ[X]) := by
    rw [cyclotomic_eq_minpoly hz hN]
    refine minpoly.isIntegrallyClosed_dvd (hz.isIntegral hN) ?_
    rw [hev, scaledSum_eq_mul_sumAt hN hz, h0, mul_zero]
  refine h ?_
  obtain ⟨g, hg⟩ := hdvd
  have e := congrArg (eval₂ (Int.castRingHom A) ω) hg
  have h2 : eval₂ (Int.castRingHom A) ω (cyclotomic N ℤ) = 0 := by
    rw [← eval_map, map_cyclotomic]
    exact hω
  rw [eval₂_mul, h2, zero_mul, ← coe_eval₂RingHom, map_scaledSum, coe_eval₂RingHom,
    eval₂_X] at e
  exact e

end VolumeConjecture.ModularityAux

end
