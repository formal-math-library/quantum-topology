/-
Tests for Möbius inversion with Adams operations.
-/
import Canon.KnotsQuivers.AdamsExponential
import Canon.Published2.Plethystic.MoebiusSum

/-!
# Tests for `Published2.Plethystic.moebiusSum`

* For operations with `ψ₁ = id` and `ψₛ ψₜ = ψₛₜ` the sum is the two-sided inverse of the sum of
  `ψₛ(b (g / s))` over the divisors `s` of `g`.
* From the coefficients of the logarithm of the plethystic exponential of a power series it recovers
  the coefficients of that series.
* The values at `1` and at a prime; the number of words of length `6` that are no powers.
-/

namespace Published2.PlethysticSanity

open Finset Published2.Plethystic
open scoped ArithmeticFunction.Moebius

variable {A : Type*} [CommRing A]

/-- Sums over the ways to write `g` as a product of three factors. -/
private theorem sum_assoc (F : ℕ → ℕ → ℕ → A) (g : ℕ) :
    ∑ p ∈ g.divisorsAntidiagonal, ∑ q ∈ p.2.divisorsAntidiagonal, F p.1 q.1 q.2 =
      ∑ p ∈ g.divisorsAntidiagonal, ∑ q ∈ p.1.divisorsAntidiagonal, F q.1 q.2 p.2 := by
  rw [sum_sigma', sum_sigma']
  refine sum_nbij' (fun x => ⟨(x.1.1 * x.2.1, x.2.2), (x.1.1, x.2.1)⟩)
    (fun x => ⟨(x.2.1, x.2.2 * x.1.2), (x.2.2, x.1.2)⟩) ?_ ?_ ?_ ?_ ?_ <;>
  aesop (add simp mul_assoc)

/-- The Möbius function sums to zero over the divisors of a number greater than one. -/
private theorem sum_moebius (u : ℕ) :
    ∑ q ∈ u.divisorsAntidiagonal, (μ q.1 : A) = if u = 1 then 1 else 0 := by
  have h := DFunLike.congr_fun (ArithmeticFunction.coe_moebius_mul_coe_zeta (R := A)) u
  rw [ArithmeticFunction.mul_apply, ArithmeticFunction.one_apply] at h
  rw [← h]
  refine sum_congr rfl fun q hq => ?_
  have h2 : q.2 ≠ 0 := fun h0 => by simp [h0, eq_comm] at hq
  simp [h2]

variable {ψ : ℕ → A →+* A}

/-- The part of a sum over three factors in which two of them have the product one. -/
private theorem sum_moebius_mul (h1 : ψ 1 = RingHom.id A) (b : ℕ → A) {g : ℕ} (hg : g ≠ 0) :
    ∑ p ∈ g.divisorsAntidiagonal, (∑ q ∈ p.1.divisorsAntidiagonal, (μ q.1 : A)) * ψ p.1 (b p.2) =
      b g := by
  rw [sum_eq_single (1, g)]
  · simp [h1]
  · rintro ⟨u, k⟩ hp hne
    have hu : u ≠ 1 := by
      rintro rfl
      simp_all
    rw [sum_moebius, if_neg hu, zero_mul]
  · intro h
    simp [hg] at h

/-- The sum undoes the sum over divisors. -/
theorem moebiusSum_sum_divisors (h1 : ψ 1 = RingHom.id A)
    (hmul : ∀ s t, (ψ s).comp (ψ t) = ψ (s * t)) (b : ℕ → A) {g : ℕ} (hg : g ≠ 0) :
    moebiusSum ψ (fun n => ∑ s ∈ n.divisors, ψ s (b (n / s))) g = b g := by
  unfold moebiusSum
  rw [← Nat.sum_divisorsAntidiagonal fun s m => (μ s : A) * ψ s (∑ t ∈ m.divisors, ψ t (b (m / t)))]
  simp_rw [← Nat.sum_divisorsAntidiagonal fun t k => ψ t (b k), map_sum, mul_sum]
  rw [sum_assoc fun s t k => (μ s : A) * ψ s (ψ t (b k)), ← sum_moebius_mul h1 b hg]
  refine sum_congr rfl fun p _ => ?_
  rw [sum_mul]
  refine sum_congr rfl fun q hq => ?_
  rw [← (Nat.mem_divisorsAntidiagonal.1 hq).1, ← hmul, RingHom.comp_apply]

/-- The sum over divisors undoes the sum. -/
theorem sum_divisors_moebiusSum (h1 : ψ 1 = RingHom.id A)
    (hmul : ∀ s t, (ψ s).comp (ψ t) = ψ (s * t)) (r : ℕ → A) {g : ℕ} (hg : g ≠ 0) :
    ∑ s ∈ g.divisors, ψ s (moebiusSum ψ r (g / s)) = r g := by
  unfold moebiusSum
  rw [← Nat.sum_divisorsAntidiagonal fun s m => ψ s (∑ t ∈ m.divisors, (μ t : A) * ψ t (r (m / t)))]
  simp_rw [← Nat.sum_divisorsAntidiagonal fun t k => (μ t : A) * ψ t (r k), map_sum, map_mul,
    map_intCast]
  rw [sum_assoc fun s t k => (μ t : A) * ψ s (ψ t (r k)), ← sum_moebius_mul h1 r hg]
  refine sum_congr rfl fun p _ => ?_
  rw [(Nat.sum_divisorsAntidiagonal fun i _ => (μ i : A)).trans
    (Nat.sum_divisorsAntidiagonal' fun _ j => (μ j : A)).symm, sum_mul]
  refine sum_congr rfl fun q hq => ?_
  rw [← (Nat.mem_divisorsAntidiagonal.1 hq).1, ← hmul, RingHom.comp_apply]

/-- The value at a prime. -/
theorem moebiusSum_prime (r : ℕ → A) {p : ℕ} (hp : p.Prime) :
    moebiusSum ψ r p = ψ 1 (r p) - ψ p (r 1) := by
  unfold moebiusSum
  rw [hp.sum_divisors]
  simp [ArithmeticFunction.moebius_apply_prime hp, Nat.div_self hp.pos]
  ring

/-- Of the `64` words of length `6` in two letters, `54` are no powers of a shorter word. -/
theorem moebiusSum_two_pow_six :
    moebiusSum (fun _ => RingHom.id ℤ) (fun n => 2 ^ n) 6 = 54 := by
  decide +kernel

open KnotsQuivers in
/-- Let `f` be a power series in one variable without constant term over a field of characteristic
zero.  The logarithm of its plethystic exponential is `KnotsQuivers.adamsSum ψ f`, with coefficients
`L g`, and from `r g = g L g` the sum recovers the coefficients of `f`. -/
theorem moebiusSum_adamsSum {K : Type*} [Field K] [CharZero K] {ψ : ℕ → K →+* K}
    (h1 : ψ 1 = RingHom.id K) (hmul : ∀ s t, (ψ s).comp (ψ t) = ψ (s * t))
    (f : MvPowerSeries Unit K) {g : ℕ} (hg : g ≠ 0) :
    moebiusSum ψ (fun n => n * MvPowerSeries.coeff (Finsupp.single () n) (adamsSum ψ f)) g =
      g * MvPowerSeries.coeff (Finsupp.single () g) f := by
  rw [← moebiusSum_sum_divisors h1 hmul
    (fun n => n * MvPowerSeries.coeff (Finsupp.single () n) f) hg]
  congr 1
  funext n
  show (n : K) * adamsSum ψ f (Finsupp.single () n) = _
  unfold adamsSum
  refine (congrArg ((n : K) * ·) (sum_congr (s₂ := n.divisors) ?_ fun s _ => rfl)).trans ?_
  · ext s
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · simp only [Finsupp.degree_single, mem_filter, mem_Icc, forall_const, Finsupp.single_eq_same,
        Nat.mem_divisors]
      exact ⟨fun h => ⟨h.2, hn.ne'⟩, fun h => ⟨⟨Nat.pos_of_dvd_of_pos h.1 hn,
        Nat.le_of_dvd hn h.1⟩, h.1⟩⟩
  · rw [mul_sum]
    refine sum_congr rfl fun s hs => ?_
    have hs0 : (s : K) ≠ 0 := Nat.cast_ne_zero.2 (Nat.pos_of_mem_divisors hs).ne'
    rw [Finsupp.mapRange_single, map_mul, map_natCast, Nat.cast_div (Nat.dvd_of_mem_divisors hs) hs0]
    ring

end Published2.PlethysticSanity
