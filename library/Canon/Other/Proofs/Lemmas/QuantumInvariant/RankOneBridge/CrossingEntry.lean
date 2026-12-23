import Canon.Other.Proofs.Lemmas.KnotPolynomial.QHolonomicity.StateSumGrowth
import Canon.Other.Proofs.Lemmas.QuantumGroup.RankOne.RCoefficient

/-!
# Integral entries of a crossing of two `sl₂` colours

In the bases `F^(a) v` of divided lowerings from the highest weights the R-matrix of `sl₂` and its
inverse have entries that are Laurent polynomials in `A`, `q = A²`, whatever the parameter. The
entries of a negative crossing invert those of a positive one, and, for `A` of infinite order, they
are the entries `transitionEntry` of the bracket state sum in labels counted from the lowest
weight, up to a factorial in each label.

## Main results

* `Canon.RankOneBridge.sum_crossingEntry_true_mul_false`
* `Canon.RankOneBridge.crossingEntry_mul_gauge`
-/

noncomputable section

open Finset

namespace Canon.RankOneBridge

variable {R S : Type*} [CommRing R] [CommRing S] (A : Rˣ)

/-- The coefficient of `E^(k) ⊗ F^(k)` at a crossing: that of the R-matrix of `q = A²` at a
positive one, that of its inverse at a negative one. -/
def crossingCoeff (pos : Bool) (k : ℕ) : R :=
  if pos then rankOneRCoeff (A ^ 2) k else rankOneRCoeffInv (A ^ 2) k

/-- The power of `A` at a crossing from the labels `(u, l)` of the upper and lower strand to
`(u', l')`: the product of the weights before it at a positive crossing, minus that of the
weights after it at a negative one. -/
def cartanExponent (pos : Bool) (N M u l u' l' : ℕ) : ℤ :=
  if pos then ((N : ℤ) - 2 * u) * ((M : ℤ) - 2 * l)
  else -(((N : ℤ) - 2 * u') * ((M : ℤ) - 2 * l'))

/-- The entry of a crossing of an upper strand of highest weight `N` and a lower one of highest
weight `M` from the labels `(u, l)` to `(u', l')`, labels counting divided lowerings from the
highest weight. -/
def crossingEntry (pos : Bool) (N M u l u' l' : ℕ) : R :=
  if u ≤ u' ∧ u + l = u' + l' then
    crossingCoeff A pos (u' - u) * ((A ^ cartanExponent pos N M u l u' l' : Rˣ) : R) *
      (qBinom (A ^ 2) (N - u) (u' - u) * qBinom (A ^ 2) l (u' - u))
  else 0

/-- The entries commute with ring maps. -/
theorem map_crossingEntry (φ : R →+* S) (pos : Bool) (N M u l u' l' : ℕ) :
    φ (crossingEntry A pos N M u l u' l') =
      crossingEntry (Units.map φ.toMonoidHom A) pos N M u l u' l' := by
  have hc : ∀ q : Rˣ, φ (rankOneRCoeff q (u' - u)) =
      rankOneRCoeff (Units.map φ.toMonoidHom q) (u' - u) := fun q => by
    simp [rankOneRCoeff, map_qFactorial, map_pow, map_sub]
  have hp : ∀ (q : Rˣ) (e : ℤ), φ ((q ^ e : Rˣ) : R) =
      (((Units.map φ.toMonoidHom q) ^ e : Sˣ) : S) := fun q e => by
    rw [← map_zpow]; rfl
  have hq : ∀ (q : Rˣ) (n k : ℕ), φ (qBinom q n k) = qBinom (Units.map φ.toMonoidHom q) n k :=
    fun q => map_qBinom q φ
  rw [crossingEntry, crossingEntry, apply_ite φ, map_zero]
  refine if_congr Iff.rfl ?_ rfl
  rw [map_mul, map_mul, map_mul, hp, hq, hq, map_pow, crossingCoeff, crossingCoeff, apply_ite φ,
    hc, rankOneRCoeffInv, rankOneRCoeffInv, map_mul, map_mul, hp, hc, map_pow φ, map_neg, map_one,
    map_pow (Units.map φ.toMonoidHom)]

variable {K : Type*} [Field K]

/-- `[p, t] [p - t, n - t] = [p, n] [n, t]`. -/
theorem qBinom_mul_qBinom_sub [CharZero K] (q : Kˣ) {p n t : ℕ} (ht : t ≤ n) :
    qBinom q p t * qBinom q (p - t) (n - t) = qBinom q p n * qBinom q n t := by
  rcases le_or_gt n p with hp | hp
  · have h := qBinom_mul_qBinom_add q (M := p - t) (t := n - t) t (by omega)
    rw [show p - t + t = p by omega, show t + (n - t) = n by omega, qBinom_symm q ht] at h
    linear_combination -h
  · rw [qBinom_eq_zero_of_lt q hp, zero_mul]
    rcases lt_or_ge p t with h | h
    · rw [qBinom_eq_zero_of_lt q h, zero_mul]
    · rw [qBinom_eq_zero_of_lt q (show p - t < n - t by omega), mul_zero]

/-- The entries of a negative crossing invert those of a positive one. -/
theorem sum_crossingEntry_true_mul_false [CharZero K] (A : Kˣ) {N M u l z z' : ℕ} (hl : l ≤ M)
    (hz : z ≤ N) :
    ∑ a ∈ range (N + 1), ∑ b ∈ range (M + 1),
        crossingEntry A true N M u l a b * crossingEntry A false N M a b z z' =
      if z = u ∧ z' = l then 1 else 0 := by
  by_cases hs : u ≤ z ∧ u + l = z + z'
  swap
  · rw [if_neg (fun h => hs (by omega))]
    refine sum_eq_zero fun a _ => sum_eq_zero fun b _ => ?_
    by_cases h : u ≤ a ∧ u + l = a + b
    · rw [show crossingEntry A false N M a b z z' = 0 from if_neg (by omega), mul_zero]
    · rw [show crossingEntry A true N M u l a b = 0 from if_neg h, zero_mul]
  obtain ⟨hu, hsum⟩ := hs
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hu
  set f : ℕ → K := fun a => ∑ b ∈ range (M + 1),
    crossingEntry A true N M u l a b * crossingEntry A false N M a b (u + n) z'
  show ∑ a ∈ range (N + 1), f a = _
  rw [← sum_subset (s₁ := Ico u (u + n + 1)) (fun a ha => by
      simp only [mem_Ico, mem_range] at ha ⊢; omega) fun a _ ha => sum_eq_zero fun b _ => by
      simp only [mem_Ico] at ha
      by_cases h : u ≤ a
      · rw [show crossingEntry A false N M a b (u + n) z' = 0 from if_neg (by omega), mul_zero]
      · rw [show crossingEntry A true N M u l a b = 0 from if_neg (by omega), zero_mul],
    sum_Ico_eq_sum_range, show u + n + 1 - u = n + 1 by omega]
  set e : K := ((A ^ cartanExponent true N M u l (u + n) z' : Kˣ) : K) *
    ((A ^ cartanExponent false N M u l (u + n) z' : Kˣ) : K) *
    (qBinom (A ^ 2) (N - u) n * qBinom (A ^ 2) l n) with he
  have hterm : ∀ t ∈ range (n + 1), f (u + t) =
      e * (rankOneRCoeff (A ^ 2) (n - (n - t)) * rankOneRCoeffInv (A ^ 2) (n - t) *
        qBinom (A ^ 2) n (n - t) * qBinom (A ^ 2) n (n - t)) := by
    intro t ht
    have ht' : t ≤ n := mem_range_succ_iff.1 ht
    simp only [f]
    rw [sum_eq_single (l - t)]
    · rw [crossingEntry, crossingEntry]
      by_cases htl : t ≤ l
      · rw [if_pos (by omega), if_pos (by omega), he, qBinom_symm _ ht', Nat.sub_sub_self ht',
          show u + t - u = t by omega, show u + n - (u + t) = n - t by omega,
          show N - (u + t) = N - u - t by omega]
        simp only [crossingCoeff, cartanExponent, Bool.false_eq_true, if_true, if_false]
        linear_combination (rankOneRCoeff (A ^ 2) t * rankOneRCoeffInv (A ^ 2) (n - t) *
          ((A ^ (((N : ℤ) - 2 * u) * ((M : ℤ) - 2 * l)) : Kˣ) : K) *
          ((A ^ (-(((N : ℤ) - 2 * ((u + n : ℕ) : ℤ)) * ((M : ℤ) - 2 * z'))) : Kˣ) : K)) *
          (qBinom (A ^ 2) l t * qBinom (A ^ 2) (l - t) (n - t) *
            qBinom_mul_qBinom_sub (A ^ 2) (p := N - u) ht' +
            qBinom (A ^ 2) (N - u) n * qBinom (A ^ 2) n t *
              qBinom_mul_qBinom_sub (A ^ 2) (p := l) ht')
      · rw [if_neg (by omega), zero_mul, he,
          qBinom_eq_zero_of_lt _ (show l < n by omega)]
        ring
    · intro b _ hb
      rw [show crossingEntry A true N M u l (u + t) b = 0 from if_neg (by omega), zero_mul]
    · intro h
      exact absurd (mem_range.2 (by omega)) h
  rw [sum_congr rfl hterm, ← mul_sum]
  refine (congrArg (e * ·) (sum_range_reflect (fun t => rankOneRCoeff (A ^ 2) (n - t) *
    rankOneRCoeffInv (A ^ 2) t * qBinom (A ^ 2) n t * qBinom (A ^ 2) n t) (n + 1))).trans ?_
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · obtain rfl : z' = l := by omega
    simp [he, rankOneRCoeffInv, cartanExponent, mul_inv_cancel₀, zpow_ne_zero]
  · rw [sum_rankOneRCoeff_mul_inv _ hn, mul_zero, if_neg (by omega)]

section Gauge

open QHolonomicity

/-- The coefficient of the R-matrix as `A^(k(k-1)) (A² - A⁻²)^k [k]!`. -/
theorem rankOneRCoeff_eq (A : Kˣ) : ∀ k : ℕ, rankOneRCoeff (A ^ 2) k =
    ((A ^ ((k : ℤ) * (k - 1)) : Kˣ) : K) * raisingScalar A true ^ k * qFactorial (A ^ 2) k
  | 0 => by simp [qFactorial_zero]
  | k + 1 => by
    have g := sub_inv_mul_qNat (A ^ 2) (k + 1)
    rw [show ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 by push_cast; ring] at g
    rw [rankOneRCoeff_succ, rankOneRCoeff_eq A k, qFactorial_succ, ← g,
      pow_succ (raisingScalar A true),
      show ((k + 1 : ℕ) : ℤ) * ((k + 1 : ℕ) - 1) = (k : ℤ) * (k - 1) + 2 * k by push_cast; ring,
      zpow_add, Units.val_mul, show (A ^ 2) ^ (k : ℤ) = A ^ (2 * (k : ℤ)) by
        rw [zpow_mul]; rfl]
    simp only [raisingScalar, quantumUnit, if_true]
    ring

/-- The coefficient at a crossing as `± A^(± k(k-1)) (A² - A⁻²)^k [k]!`. -/
theorem crossingCoeff_eq (A : Kˣ) (pos : Bool) (k : ℕ) : crossingCoeff A pos k =
    ((A ^ ((if pos then 1 else -1 : ℤ) * ((k : ℤ) * (k - 1))) : Kˣ) : K) *
      raisingScalar A pos ^ k * qFactorial (A ^ 2) k := by
  cases pos
  swap
  · simp [crossingCoeff, rankOneRCoeff_eq]
  have hneg : raisingScalar A false = -1 * raisingScalar A true := by
    simp [raisingScalar]
  simp only [crossingCoeff, Bool.false_eq_true, if_false, rankOneRCoeffInv, rankOneRCoeff_eq,
    hneg, mul_pow]
  have he : (((A ^ 2) ^ (-((k : ℤ) * ((k : ℤ) - 1))) : Kˣ) : K) *
      ((A ^ ((k : ℤ) * ((k : ℤ) - 1)) : Kˣ) : K) =
        ((A ^ ((-1 : ℤ) * ((k : ℤ) * (k - 1))) : Kˣ) : K) := by
    rw [show (A ^ 2) = A ^ (2 : ℤ) from rfl, ← zpow_mul, ← Units.val_mul, ← zpow_add]
    congr 2
    ring
  linear_combination ((-1 : K) ^ k * raisingScalar A true ^ k * qFactorial (A ^ 2) k) * he

variable {A : Kˣ}

/-- For `A` of infinite order an entry is `transitionEntry` in labels from the lowest weight, up
to a factorial in each label. -/
theorem crossingEntry_mul_gauge (hA : ∀ k : ℤ, A ^ k = 1 → k = 0) (pos : Bool) {N M : ℕ}
    (u u' : Fin (N + 1)) (l l' : Fin (M + 1)) :
    crossingEntry A pos N M u l u' l' *
        (qFactorial (quantumUnit A) u' * qFactorial (quantumUnit A) l') =
      qFactorial (quantumUnit A) u * qFactorial (quantumUnit A) l *
        transitionEntry A pos N M (u.rev : ℕ) (l.rev : ℕ) (u'.rev : ℕ) (l'.rev : ℕ) := by
  have hrev : ∀ {n : ℕ} (x : Fin (n + 1)), (x.rev : ℕ) = n - x := fun x => by simp [Fin.val_rev]
  have hu' := u'.isLt
  have hl := l.isLt
  by_cases h : (u : ℕ) ≤ u' ∧ (u : ℕ) + l = u' + l'
  swap
  · have h0 : transitionEntry A pos N M (u.rev : ℕ) (l.rev : ℕ) (u'.rev : ℕ) (l'.rev : ℕ) = 0 := by
      rw [transitionEntry]
      split_ifs
      · by_contra hne
        have := range_of_irreducibleEntry_ne_zero A hne
        simp only [hrev] at *
        omega
      · rfl
    rw [crossingEntry, if_neg h, h0, zero_mul, mul_zero]
  obtain ⟨hle, hsum⟩ := h
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hle
  have hl' : (l : ℕ) = l' + k := by omega
  rw [crossingEntry, if_pos ⟨hle, hsum⟩, transitionEntry,
    if_pos (by simp only [hrev]; omega),
    show ((u.rev : ℕ) : ℤ) - (u'.rev : ℕ) = (k : ℕ) by simp only [hrev]; omega,
    irreducibleEntry_natCast A (by simp only [hrev]; omega) (by simp only [hrev]; omega)
      (by simp only [hrev]; omega)]
  rw [show (u' : ℕ) - u = k by omega, hrev u, hrev l,
    show N - (u : ℕ) - k = N - u' by omega, show N - (N - (u : ℕ)) + k = u' by omega,
    show N - (N - (u : ℕ)) = u by omega]
  have hexp : entryExponent pos (N : ℤ) M (N - u : ℕ) (M - l : ℕ) k =
      cartanExponent pos N M u l u' l' + (if pos then 1 else -1 : ℤ) * ((k : ℤ) * (k - 1)) := by
    rw [Nat.cast_sub (show (u : ℕ) ≤ N by omega), Nat.cast_sub (show (l : ℕ) ≤ M by omega)]
    cases pos <;>
      simp only [entryExponent, cartanExponent, Bool.false_eq_true, if_true, if_false, hk, hl',
        Nat.cast_add] <;> ring
  rw [hexp, zpow_add, Units.val_mul, crossingCoeff_eq]
  have hF := qFactorial_quantumUnit_ne_zero hA
  have b1 := qBinom_mul_qFactorial (quantumUnit A) k (N - u')
  rw [show k + (N - (u' : ℕ)) = N - u by omega] at b1
  have b2 := qBinom_mul_qFactorial (quantumUnit A) k l'
  rw [show k + (l' : ℕ) = l by omega] at b2
  rw [← b1, ← b2]
  have := hF k; have := hF (N - u'); have := hF (u : ℕ)
  field_simp

end Gauge

end Canon.RankOneBridge

end
