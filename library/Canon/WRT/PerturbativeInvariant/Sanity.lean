import Canon.Lemmas.Kirby.SurgeryLensSpace
import Canon.Lemmas.FurtherNotions.LensSeries.LensSpace
import Canon.Lemmas.FurtherNotions.LensSeries.LevelOne
import Canon.Lemmas.WRT.RationalOhtsukiCongruence
import Canon.Manifold.OrientedDiffeomorphic.Sanity
import Canon.Manifold3.LensSpace.Sanity
import Canon.Manifold3.RationalHomologySphere.Sanity
import Canon.WRT.PSUInvariant.Sanity
import Canon.WRT.OhtsukiSeries
import Canon.WRT.PerturbativeInvariant

/-!
# Tests for the Ohtsuki series and the perturbative `PSU(n)` invariants

That the series exist is a theorem, so the tests are on the congruences and on what they force.

* Congruences: integers are congruent modulo `ζ - 1` exactly when `p` divides their difference;
  `(p + 1) / 2` is congruent to the constant `1 / 2`.
* The one series with the congruences of the roots `exp (2 π i / p)` themselves is `q`, and the
  later terms of a series do not count.
* Lens spaces: for every `n` the surgery formula of the `PSU(n)` invariant at `p`, on the unknot
  with framing `f`, times the sign `(f/p) ^ (n - 1)`, expands as
  `q ^ (-n (n² - 1) s(1, f) / 2) ∏ ([i / f] / [i]) ^ (n - i)`, the product over `0 < i < n`: the
  value in the source for `L(f, 1)`.  So every perturbative `PSU(n)` series of the manifold given by
  this surgery is this one, and with one value at each large prime it is a series;
  `FurtherNotions.isPerturbativePSUSeries_lens_iff` proves this with no hypothesis.  For `f = 3` it
  begins with `1/3 - (q - 1)/18` if `n = 2` and with `1/27 - 2 (q - 1)/81` if `n = 3`.
* At `p = n + 1` the invariant of every manifold given by surgery has the one value `1`.  So the
  constant series `1` has the congruences of the 3-sphere, while for the manifold given by surgery
  on the unknot with framing `2`, where `h = 2`, the constant series `-1` has the congruence and `1`
  has not, for `n = 2` at `p = 3` and for `n = 4` at `p = 5`: the Legendre symbol is there.
* An Ohtsuki series is a perturbative `SO(3)` series.  The series `∑ (q - 1) ^ i / (2 i + 3)`,
  whose denominators catch every large prime in the range of Ohtsuki, is an Ohtsuki series of no
  manifold.  A series of either kind is determined by the manifold: there is at most one.  The
  congruences at infinitely many primes characterise the Ohtsuki series.
* Where `1` is the one value at all large primes, as Kirby's theorem gives for the 3-sphere, the
  series of both kinds is the constant `1`, and there is no other.  With no hypothesis: a
  perturbative `PSU(n)` series of the 3-sphere is the constant `1`.
* Off rational homology spheres and for `n < 2` there is no series; both notions pass along
  diffeomorphisms that keep the orientation.
-/

namespace WRT

open scoped Manifold ContDiff
open QuantumGroup QuantumInvariant CartanDatum

namespace PerturbativeInvariantSanity

open Manifold3 RationalHomologySphereSanity
open FurtherNotions.LensSeries (lensSeries mul_prod_eq_iff)

/-! ### The congruence -/

section Congruence

variable {p : ℕ} {ζ : ℂ}

/-- Two integers are congruent modulo `ζ - 1` exactly when `p` divides their difference. -/
theorem isCongruentToPartialSum_one_iff (hp : p.Prime) (hζ : IsPrimitiveRoot ζ p) (t a : ℤ) :
    IsCongruentToPartialSum p ζ t (PowerSeries.C (a : ℚ)) 1 ↔ (p : ℤ) ∣ t - a := by
  have hp' : Prime (p : ℤ) := Nat.prime_iff_prime_int.1 hp
  constructor
  · rintro ⟨-, m, hm, c, hc, h⟩
    refine (hp'.dvd_or_dvd ?_).resolve_left hm
    refine CyclotomicAdic.natCast_dvd_of_eq_sub_one_mul hp one_ne_zero (by simpa using hζ) hc
      (a := m * (t - a)) ?_
    simpa using h
  · rintro ⟨d, hd⟩
    obtain ⟨v, hv, hpv⟩ := CyclotomicAdic.exists_natCast_eq_sub_one_mul (A := ℂ) hp one_ne_zero
      (CyclotomicAdic.aeval_cyclotomic_eq_zero (pow_pos hp.pos 1) (by simpa using hζ))
    refine ⟨fun i hi => ?_, 1, hp'.not_dvd_one, d • v, Subalgebra.zsmul_mem _ hv _, ?_⟩
    · obtain rfl : i = 0 := by omega
      simp [hp.ne_one]
    · have h : (t : ℂ) - a = (p : ℂ) * d := by exact_mod_cast congrArg (Int.cast : ℤ → ℂ) hd
      simp [zsmul_eq_mul]
      linear_combination h + (d : ℂ) * hpv

/-- The number `(p + 1) / 2` is congruent to the constant series `1 / 2`. -/
theorem isCongruentToPartialSum_half (hp : p.Prime) (ho : Odd p) (hζ : IsPrimitiveRoot ζ p) :
    IsCongruentToPartialSum p ζ ((p + 1) / 2 : ℕ) (PowerSeries.C (1 / 2 : ℚ)) 1 := by
  obtain ⟨v, hv, hpv⟩ := CyclotomicAdic.exists_natCast_eq_sub_one_mul (A := ℂ) hp one_ne_zero
    (CyclotomicAdic.aeval_cyclotomic_eq_zero (pow_pos hp.pos 1) (by simpa using hζ))
  have h2 : ¬ p ∣ 2 := fun h => by
    have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 h
    subst this
    exact absurd ho (by decide)
  refine ⟨fun i hi => ?_, 2, by exact_mod_cast h2, v, hv, ?_⟩
  · obtain rfl : i = 0 := by omega
    simpa using h2
  · obtain ⟨j, rfl⟩ := ho
    rw [show (2 * j + 1 + 1) / 2 = j + 1 by omega]
    push_cast at hpv
    simp
    linear_combination hpv

end Congruence

/-! ### The expansion of a given value -/

/-- The constant series `1` is the expansion of the value `1` of a manifold with `h = 1`. -/
theorem isExpansion_one {n p : ℕ} (hp : p.Prime) (k : ℕ) :
    IsCongruentAtPrime.IsExpansion n p 1 1 (PowerSeries.C 1) k := by
  refine ⟨fun i _ => ?_, 1, (Nat.prime_iff_prime_int.1 hp).not_dvd_one,
    if k = 0 then 1 else 0, ?_, ?_⟩
  · rcases i with _ | i <;> simp [hp.ne_one]
  · split_ifs
    exacts [one_mem _, zero_mem _]
  · rcases k with _ | k
    · simp
    · simp [Finset.sum_range_succ']

/-- The congruences are those of the variable `q - 1` at the root `exp (2 π i / p)`: the one series
with the congruences of these roots themselves is `q = 1 + (q - 1)`, in the range of Ohtsuki and in
every degree. -/
theorem isExpansion_root_iff (x : PowerSeries ℚ) :
    ((IsRationalOhtsukiSeries.HoldsInRange fun p =>
        IsCongruentAtPrime.IsExpansion 2 p 1 (Complex.exp (2 * Real.pi * Complex.I / p)) x) ↔
      x = PowerSeries.C 1 + PowerSeries.X) ∧
    ((IsPerturbativePSUSeries.HoldsInEachDegree fun p =>
        IsCongruentAtPrime.IsExpansion 2 p 1 (Complex.exp (2 * Real.pi * Complex.I / p)) x) ↔
      x = PowerSeries.C 1 + PowerSeries.X) := by
  have hr : ∀ {p : ℕ}, p.Prime → ∀ k, IsCongruentAtPrime.IsExpansion 2 p 1
      (Complex.exp (2 * Real.pi * Complex.I / p)) (PowerSeries.C 1 + PowerSeries.X) k := by
    intro p hp k
    have := Fact.mk hp
    have h := (CyclotomicAdic.isCongr_partialSum (p := p) (N := k + 2)
      (ζ := Complex.exp (2 * Real.pi * Complex.I / p)) (F := PowerSeries.C 1 + PowerSeries.X)
      fun i _ => by
        rcases i with _ | _ | i <;>
          simp [CyclotomicAdic.IsPIntegral, PowerSeries.coeff_X, hp.ne_one]).mono
      (Nat.le_add_right k 2)
    have e : CyclotomicAdic.partialSum (Complex.exp (2 * Real.pi * Complex.I / p)) (k + 2)
        (PowerSeries.C 1 + PowerSeries.X) = Complex.exp (2 * Real.pi * Complex.I / p) := by
      simp [CyclotomicAdic.partialSum, Finset.sum_range_succ', PowerSeries.coeff_X]
    rw [e] at h
    rw [IsCongruentAtPrime.IsExpansion, Nat.cast_one, jacobiSym.one_left, Int.cast_one, one_pow,
      one_mul]
    exact h.exists_congruence
  have hu : (∀ k N : ℕ, ∃ p, N < p ∧ p.Prime ∧ IsCongruentAtPrime.IsExpansion 2 p 1
      (Complex.exp (2 * Real.pi * Complex.I / p)) x (k + 1)) → x = PowerSeries.C 1 + PowerSeries.X
      := fun h => by
    refine PowerSeries.ext (congrFun (CyclotomicAdic.ratSeq_ext
      (a := fun i => PowerSeries.coeff i x)
      (b := fun i => PowerSeries.coeff i (PowerSeries.C 1 + PowerSeries.X)) fun k N => ?_))
    obtain ⟨p, hN, hp, hc⟩ := h k N
    exact ⟨p, hN, hp, _, _, Complex.isPrimitiveRoot_exp p hp.ne_zero, hc.2, (hr hp (k + 1)).2⟩
  refine ⟨⟨fun ⟨P, hP⟩ => hu fun k N => ?_, fun h => ⟨0, fun p hp _ _ => h ▸ hr hp _⟩⟩,
    fun h => hu fun k N => ?_, fun h k => ⟨0, fun p hp _ _ => h ▸ hr hp _⟩⟩
  · obtain ⟨p, hle, hp⟩ := Nat.exists_infinite_primes (max (max P N) (2 * k + 3) + 1)
    obtain ⟨hd, hc⟩ := hP p hp (hp.odd_of_ne_two (by omega)) (by omega)
    exact ⟨p, by omega, hp, fun i hi => hd i (by omega), CyclotomicAdic.exists_congruence_of_le hp
      (fun i => PowerSeries.coeff i x) (by omega) (fun i _ hi => hd i hi) hc⟩
  · obtain ⟨P, hP⟩ := h k
    obtain ⟨p, hle, hp⟩ := Nat.exists_infinite_primes (max (max P N) 2 + 1)
    exact ⟨p, by omega, hp, hP p hp (hp.odd_of_ne_two (by omega)) (by omega)⟩

/-- Only the terms of the sum count.  The value `1` has the expansion `1 + (q - 1) ^ j / p` to `k`
terms for every `j ≥ k`, although `p` divides a denominator. -/
theorem isExpansion_later_terms :
    (IsRationalOhtsukiSeries.HoldsInRange fun p k => ∀ j ≥ k,
      IsCongruentAtPrime.IsExpansion 2 p 1 1
        (PowerSeries.C 1 + PowerSeries.C (1 / p : ℚ) * PowerSeries.X ^ j) k) ∧
    IsPerturbativePSUSeries.HoldsInEachDegree fun p k => ∀ j ≥ k,
      IsCongruentAtPrime.IsExpansion 2 p 1 1
        (PowerSeries.C 1 + PowerSeries.C (1 / p : ℚ) * PowerSeries.X ^ j) k := by
  have key : ∀ {p : ℕ}, p.Prime → ∀ k, ∀ j ≥ k, IsCongruentAtPrime.IsExpansion 2 p 1 1
      (PowerSeries.C 1 + PowerSeries.C (1 / p : ℚ) * PowerSeries.X ^ j) k := by
    intro p hp k j hj
    have hi : ∀ i < k, PowerSeries.coeff i
        (PowerSeries.C 1 + PowerSeries.C (1 / p : ℚ) * PowerSeries.X ^ j) =
          PowerSeries.coeff i (PowerSeries.C (1 : ℚ)) := fun i hi => by
      rw [map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow, if_neg (by omega), mul_zero,
        add_zero]
    obtain ⟨hd, m, hm, c, hc, e⟩ := isExpansion_one (n := 2) hp k
    refine ⟨fun i h => hi i h ▸ hd i h, m, hm, c, hc, ?_⟩
    rw [← e, Finset.sum_congr rfl fun i h => by rw [hi i (Finset.mem_range.1 h)]]
  exact ⟨⟨0, fun p hp _ _ => key hp _⟩, fun k => ⟨0, fun p hp _ _ => key hp _⟩⟩

/-- **Lens spaces.** Let `n ≥ 2`, and let `p > n` be a prime that does not divide `f`.  The surgery
formula of the quantum `PSU(n)` invariant at `p`, on the unknot with framing `f`, in every module
and on every closed braid, has to `p - 2` terms the expansion
`q ^ (-n (n² - 1) s(1, f) / 2) ∏ ([i / f] / [i]) ^ (n - i)`, the product over `0 < i < n`, where
`s(1, f)` is the Dedekind sum and
`[r] = (q ^ (r / 2) - q ^ (-r / 2)) / (q ^ (1 / 2) - q ^ (-1 / 2))`. -/
theorem isExpansion_unknot {n p f k : ℕ} (hp : p.Prime) (hn : 2 ≤ n) (hnp : n < p) (hf : ¬ p ∣ f)
    (hk : k ≤ p - 2) {N : ℕ}
    {ρ : Uq (RatFunc ℂ) (Lie.ratParam ^ (typeA (n - 1)).index)
      (RootDatum.rootLattice (typeA (n - 1))) →ₐ[RatFunc ℂ] Matrix (Fin N) (Fin N) (RatFunc ℂ)}
    {col : Fin N → Fin (n - 1) → ℤ} {w₀ : List (Fin (n - 1))}
    (h : Lie.IsLevelValue.IsModule (typeA (n - 1)) (p - n) ρ col w₀) {b : ℕ}
    {w : List (Fin (b - 1) × Bool)} {e : Fin 1 → ReshetikhinTuraev.Component w}
    (hw : Braid.IsFramedClosure w (⟨Knot.unknot.toSphere, fun _ => f⟩ :
      Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) e)
    {x : PowerSeries ℚ}
    (hx : x * ∏ i ∈ Finset.Ico 1 n, (PowerSeries.binomialSeries ℚ (i / 2 : ℚ) -
        PowerSeries.binomialSeries ℚ (-i / 2 : ℚ)) ^ (n - i) =
      PowerSeries.binomialSeries ℚ (-(n * (n ^ 2 - 1) * dedekindSum 1 f / 2)) *
        ∏ i ∈ Finset.Ico 1 n, (PowerSeries.binomialSeries ℚ (i / f / 2 : ℚ) -
          PowerSeries.binomialSeries ℚ (-i / f / 2 : ℚ)) ^ (n - i)) :
    IsCongruentAtPrime.IsExpansion n p f
      (Lie.IsLevelValue.formula (typeA (n - 1)) (p - n) (IsPSUValue.rootWeights n) ρ col
        (braiding (typeA (n - 1)) Lie.ratParam ρ ρ w₀) w) x k := by
  have := Fact.mk hp
  have hf0 : f ≠ 0 := fun h => hf (h ▸ dvd_zero p)
  obtain rfl := (mul_prod_eq_iff n hf0).1 hx
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  exact ((FurtherNotions.LensSeries.isCongr_formula_unknot (by omega) hnp h hw hf).mono
    hk).exists_congruence

/-- The value `-q - q²` at `p = 5` of a manifold with `h = 3` given by surgery on the unknot
with framing `3` expands as `1/3 - (q - 1)/18` and not as `1/3 + (q - 1)/18`: the root and the
sign are read as they stand. -/
theorem isExpansion_five_lens :
    IsCongruentAtPrime.IsExpansion 2 5 3
        (-Complex.exp (2 * Real.pi * Complex.I / (5 : ℕ)) -
          Complex.exp (2 * Real.pi * Complex.I / (5 : ℕ)) ^ 2)
        (PowerSeries.C (1 / 3) + PowerSeries.C (-1 / 18) * PowerSeries.X) 2 ∧
      ¬ IsCongruentAtPrime.IsExpansion 2 5 3
        (-Complex.exp (2 * Real.pi * Complex.I / (5 : ℕ)) -
          Complex.exp (2 * Real.pi * Complex.I / (5 : ℕ)) ^ 2)
        (PowerSeries.C (1 / 3) + PowerSeries.C (1 / 18) * PowerSeries.X) 2 := by
  have hj : jacobiSym ((3 : ℕ) : ℤ) 5 = -1 := by norm_num [jacobiSym]
  have hx := Complex.isPrimitiveRoot_exp 5 (by norm_num)
  have hsum := hx.geom_sum_eq_zero (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at hsum
  have hxm : Complex.exp (2 * Real.pi * Complex.I / (5 : ℕ)) ∈
      Algebra.adjoin ℤ {Complex.exp (2 * Real.pi * Complex.I / (5 : ℕ))} :=
    Algebra.subset_adjoin rfl
  generalize hζ : Complex.exp (2 * Real.pi * Complex.I / (5 : ℕ)) = x at hsum hxm hx
  have hxk : ∀ k, x ^ k ∈ Algebra.adjoin ℤ {x} := fun k => Subalgebra.pow_mem _ hxm k
  have hpos : IsCongruentAtPrime.IsExpansion 2 5 3 (-x - x ^ 2)
      (PowerSeries.C (1 / 3) + PowerSeries.C (-1 / 18) * PowerSeries.X) 2 := by
    refine ⟨fun i hi => ?_, 18, by norm_num, -14 - 15 * x - 4 * x ^ 2 + x ^ 3, ?_, ?_⟩
    · interval_cases i <;> norm_num
    · rw [hζ]
      exact add_mem (sub_mem (sub_mem (neg_mem (natCast_mem _ 14))
        (mul_mem (natCast_mem _ 15) hxm)) (mul_mem (natCast_mem _ 4) (hxk 2))) (hxk 3)
    · rw [hj, hζ]
      simp [Finset.sum_range_succ]
      linear_combination 6 * hsum - hx.pow_eq_one
  refine ⟨hpos, ?_⟩
  rintro ⟨-, m, hm, c₂, hc₂, e₂⟩
  obtain ⟨-, m', hm', c₁, hc₁, e₁⟩ := hpos
  rw [hζ] at hc₁ hc₂ e₁ e₂
  simp [Finset.sum_range_succ] at e₁ e₂
  have h1 : x - 1 ≠ 0 := sub_ne_zero.2 (hx.ne_one (by norm_num))
  refine (Nat.prime_iff_prime_int.1 Nat.prime_five).not_dvd_mul hm hm' ?_
  refine CyclotomicAdic.natCast_dvd_of_eq_sub_one_mul Nat.prime_five one_ne_zero
    (by simpa using hx) (a := m * m')
    (Subalgebra.zsmul_mem _
      (sub_mem (Subalgebra.zsmul_mem _ hc₁ m) (Subalgebra.zsmul_mem _ hc₂ m')) 9)
    (mul_left_cancel₀ h1 ?_)
  simp only [zsmul_eq_mul]
  push_cast
  linear_combination 9 * (m : ℂ) * e₁ - 9 * (m' : ℂ) * e₂

/-! ### The primes and the numbers of terms -/

/-- The range of Ohtsuki at an odd prime `p` has `(p - 1) / 2` terms, and large primes count. -/
theorem holdsInRange_two_mul_add_one :
    IsRationalOhtsukiSeries.HoldsInRange fun p k => 2 * k + 1 = p :=
  ⟨0, fun p _ ho _ => by
    obtain ⟨j, rfl⟩ := ho
    omega⟩

/-- A property that fails for the large primes does not hold in the range of Ohtsuki. -/
theorem not_holdsInRange_lt {N : ℕ} :
    ¬ IsRationalOhtsukiSeries.HoldsInRange fun p _ => p < N := by
  rintro ⟨P, h⟩
  obtain ⟨p, hle, hp⟩ := Nat.exists_infinite_primes (max (max P N) 2 + 1)
  exact absurd (h p hp (hp.odd_of_ne_two (by omega)) (by omega)) (by omega)

/-- In every degree the number of terms is smaller than the large primes: the bound may depend on
the degree. -/
theorem holdsInEachDegree_lt_prime :
    IsPerturbativePSUSeries.HoldsInEachDegree fun p j => j < p :=
  fun k => ⟨k + 1, fun _ _ _ h => h⟩

/-- Every degree is asked, that of the constant term too, and one of them failing is enough. -/
theorem not_holdsInEachDegree_ne (k : ℕ) :
    ¬ IsPerturbativePSUSeries.HoldsInEachDegree fun _ j => j ≠ k + 1 := by
  intro h
  obtain ⟨P, hP⟩ := h k
  obtain ⟨p, hle, hp⟩ := Nat.exists_infinite_primes (max P 2 + 1)
  exact hP p hp (hp.odd_of_ne_two (by omega)) (by omega) rfl

/-! ### The primes `p = n + 1` -/

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}

/-- At `r = n + 1` the only colour is the trivial one: a manifold given by surgery along a closed
braid has the one value `1`. -/
theorem isPSUValue_succ_iff {n b : ℕ} (hn : 2 ≤ n) {w : List (Fin (b - 1) × Bool)}
    (h : Braid.IsClosureSurgery w M o) (z : ℂ) : IsPSUValue n (n + 1) M o z ↔ z = 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hk : m + 1 + 1 - (m + 1) = 1 := by omega
  have hL : ∀ μ ∈ (typeA m).levelWeights 1, μ ∈ IsPSUValue.rootWeights (m + 1) → μ = 0 :=
    fun μ => FurtherNotions.LensSeries.eq_zero_of_mem_rootWeights (by omega)
  have h1 : ∀ {N : ℕ} {ρ : Uq (RatFunc ℂ) (Lie.ratParam ^ (typeA m).index)
      (RootDatum.rootLattice (typeA m)) →ₐ[RatFunc ℂ] Matrix (Fin N) (Fin N) (RatFunc ℂ)}
      {col : Fin N → Fin m → ℤ} {w₀ : List (Fin m)},
      Lie.IsLevelValue.IsModule (typeA m) 1 ρ col w₀ → ∀ {b : ℕ} (w : List (Fin (b - 1) × Bool)),
        Lie.IsLevelValue.formula (typeA m) 1 (IsPSUValue.rootWeights (m + 1)) ρ col
          (braiding (typeA m) Lie.ratParam ρ ρ w₀) w = 1 :=
    fun hρ _ w => FurtherNotions.LensSeries.formula_eq_one hρ
      ((mem_levelWeights_typeA_iff (by omega)).2 ⟨fun _ => le_rfl, by simp⟩) hL w
  constructor
  · rintro ⟨-, -, -, -, -, N, ρ, col, w₀, b, v, hρ, -, -, rfl⟩
    rw [hk] at hρ ⊢
    exact h1 hρ v
  · rintro rfl
    have hsimp : (typeA m).IsSimple := isSimple_typeA (by omega)
    obtain ⟨N, ρ, col, w₀, hρ⟩ := Lie.exists_isModule_of_isSimple hsimp 1
    refine ⟨hn, Nat.lt_succ_self _, ?_⟩
    rw [hk]
    exact ⟨hsimp, Nat.one_pos,
      fun i => AddSubgroup.subset_closure (Set.mem_range_self i), N, ρ, col, w₀, b, w, hρ,
      Or.inr fun μ hμ hμL hμ0 => absurd (hL μ hμ hμL) hμ0, h, (h1 hρ w).symm⟩

/-- At a prime `p = n + 1` the constant series `1` has all congruences of the 3-sphere, and the
constant `2` has not even the first. -/
theorem isCongruentAtPrime_succ_sphere {n : ℕ} (hn : 2 ≤ n) (hp : (n + 1).Prime) :
    (∀ k, IsCongruentAtPrime n (n + 1) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
      (Manifold.sphereOrientation 3) (PowerSeries.C 1) k) ∧
      ¬ IsCongruentAtPrime n (n + 1) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
        (Manifold.sphereOrientation 3) (PowerSeries.C 2) 1 := by
  have hiff := isPSUValue_succ_iff hn Braid.isClosureSurgery_nil_sphere
  have h1 : firstHomologyOrder (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) = 1 :=
    isRationalHomologySphere_sphere.2
  refine ⟨fun k => ⟨1, hiff, h1.symm ▸ isExpansion_one hp k⟩, ?_⟩
  rintro ⟨t, ht, hc⟩
  obtain rfl := (ht 1).1 ((hiff 1).2 rfl)
  rw [IsCongruentAtPrime.IsExpansion, h1, Nat.cast_one, jacobiSym.one_left, Int.cast_one, one_pow,
    one_mul] at hc
  have := (isCongruentToPartialSum_one_iff hp (Complex.isPrimitiveRoot_exp _ hp.ne_zero) 1 2).1
    (by simpa using hc)
  exact absurd (Int.eq_one_of_dvd_one (by omega) (dvd_neg.1 this)) (by omega)

/-! ### The two notions -/

/-- A congruence of many terms gives those of fewer terms. -/
theorem isCongruentAtPrime_of_le {n p : ℕ} (hp : p.Prime) {x : PowerSeries ℚ} {j k : ℕ}
    (hjk : j ≤ k) (h : IsCongruentAtPrime n p M o x k) : IsCongruentAtPrime n p M o x j := by
  obtain ⟨t, ht, hden, hc⟩ := h
  exact ⟨t, ht, fun i hi => hden i (hi.trans_le hjk),
    CyclotomicAdic.exists_congruence_of_le hp (fun i => PowerSeries.coeff i x) hjk
      (fun i _ hi => hden i hi) hc⟩

/-- An Ohtsuki series is a perturbative `SO(3)` series. -/
theorem IsRationalOhtsukiSeries.isPerturbativePSUSeries {x : PowerSeries ℚ}
    (h : IsRationalOhtsukiSeries M o x) : IsPerturbativePSUSeries 2 M o x := by
  obtain ⟨hM, P, hP⟩ := h
  exact ⟨hM, fun k => ⟨max P (2 * k + 3), fun p hp ho hlt =>
    isCongruentAtPrime_of_le hp (by omega) (hP p hp ho (by omega))⟩⟩

/-- The series `∑ (q - 1) ^ i / (2 i + 3)` is an Ohtsuki series of no manifold: the prime
`p = 2 i + 3` divides a denominator in the range `i ≤ (p - 3) / 2`. -/
theorem not_isRationalOhtsukiSeries_oddReciprocals :
    ¬ IsRationalOhtsukiSeries M o (PowerSeries.mk fun i => (1 / (2 * i + 3) : ℚ)) := by
  rintro ⟨-, P, hP⟩
  obtain ⟨p, hle, hp⟩ := Nat.exists_infinite_primes (max P 3 + 1)
  obtain ⟨j, hj⟩ := hp.odd_of_ne_two (by omega)
  obtain ⟨t, -, hden, -⟩ := hP p hp ⟨j, hj⟩ (by omega)
  refine hden (j - 1) (by omega) ?_
  have h : ((2 : ℚ) * ((j - 1 : ℕ) : ℚ) + 3) = (p : ℚ) := by
    rw [hj, Nat.cast_sub (by omega)]
    push_cast
    ring
  rw [PowerSeries.coeff_mk, h, one_div, Rat.inv_natCast_den_of_pos hp.pos]

/-- A perturbative series is determined by the manifold: there is at most one. -/
theorem isPerturbativePSUSeries_eq {n : ℕ} {x y : PowerSeries ℚ}
    (hx : IsPerturbativePSUSeries n M o x) (hy : IsPerturbativePSUSeries n M o y) : x = y := by
  refine PowerSeries.ext (congrFun (CyclotomicAdic.ratSeq_ext
    (a := fun i => PowerSeries.coeff i x) (b := fun i => PowerSeries.coeff i y) fun k N => ?_))
  obtain ⟨P, hP⟩ := hx.2 k
  obtain ⟨Q, hQ⟩ := hy.2 k
  obtain ⟨p, hle, hp⟩ := Nat.exists_infinite_primes (max (max P Q) (max N 2) + 1)
  have ho := hp.odd_of_ne_two (by omega)
  obtain ⟨t, ht, -, h1⟩ := hP p hp ho (by omega)
  obtain ⟨s, hs, -, h2⟩ := hQ p hp ho (by omega)
  obtain rfl : s = t := (ht s).1 ((hs s).2 rfl)
  exact ⟨p, by omega, hp, _, _, Complex.isPrimitiveRoot_exp p hp.ne_zero, h1, h2⟩

/-- An Ohtsuki series is determined by the manifold: there is at most one. -/
theorem isRationalOhtsukiSeries_eq {x y : PowerSeries ℚ}
    (hx : IsRationalOhtsukiSeries M o x) (hy : IsRationalOhtsukiSeries M o y) : x = y :=
  isPerturbativePSUSeries_eq (IsRationalOhtsukiSeries.isPerturbativePSUSeries hx)
    (IsRationalOhtsukiSeries.isPerturbativePSUSeries hy)

/-- Infinitely many primes characterise the series.  Where `(M, o)` has an Ohtsuki series, a
series is the one as soon as it has the congruences at infinitely many primes, be it those of
every degree or those in the range of Ohtsuki. -/
theorem isRationalOhtsukiSeries_iff_of_infinitely_many_primes {x y : PowerSeries ℚ}
    (hy : IsRationalOhtsukiSeries M o y) :
    (IsRationalOhtsukiSeries M o x ↔
        ∀ k N : ℕ, ∃ p, N < p ∧ p.Prime ∧ IsCongruentAtPrime 2 p M o x (k + 1)) ∧
      (IsRationalOhtsukiSeries M o x ↔
        ∀ N : ℕ, ∃ p, N < p ∧ p.Prime ∧ IsCongruentAtPrime 2 p M o x ((p - 1) / 2)) := by
  have h1 : IsRationalOhtsukiSeries M o x →
      ∀ N : ℕ, ∃ p, N < p ∧ p.Prime ∧ IsCongruentAtPrime 2 p M o x ((p - 1) / 2) := by
    rintro ⟨-, P, hP⟩ N
    obtain ⟨p, hle, hp⟩ := Nat.exists_infinite_primes (max (max P N) 2 + 1)
    exact ⟨p, by omega, hp, hP p hp (hp.odd_of_ne_two (by omega)) (by omega)⟩
  have h2 : (∀ N : ℕ, ∃ p, N < p ∧ p.Prime ∧ IsCongruentAtPrime 2 p M o x ((p - 1) / 2)) →
      ∀ k N : ℕ, ∃ p, N < p ∧ p.Prime ∧ IsCongruentAtPrime 2 p M o x (k + 1) := by
    intro h k N
    obtain ⟨p, hlt, hp, hc⟩ := h (max N (2 * k + 3))
    exact ⟨p, by omega, hp, isCongruentAtPrime_of_le hp (by omega) hc⟩
  have h3 : (∀ k N : ℕ, ∃ p, N < p ∧ p.Prime ∧ IsCongruentAtPrime 2 p M o x (k + 1)) →
      IsRationalOhtsukiSeries M o x := by
    intro h
    obtain ⟨-, P, hP⟩ := id hy
    suffices x = y from this ▸ hy
    refine PowerSeries.ext (congrFun (CyclotomicAdic.ratSeq_ext
      (a := fun i => PowerSeries.coeff i x) (b := fun i => PowerSeries.coeff i y) fun k N => ?_))
    obtain ⟨p, hlt, hp, t, ht, -, h1⟩ := h k (max (max P N) (2 * k + 3))
    obtain ⟨s, hs, -, h2⟩ := isCongruentAtPrime_of_le (j := k + 1) hp (by omega)
      (hP p hp (hp.odd_of_ne_two (by omega)) (by omega))
    obtain rfl : s = t := (ht s).1 ((hs s).2 rfl)
    exact ⟨p, by omega, hp, _, _, Complex.isPrimitiveRoot_exp p hp.ne_zero, h1, h2⟩
  exact ⟨⟨fun h => h2 (h1 h), h3⟩, h1, fun h => h3 (h2 h)⟩

/-- Where `1` is at all large primes the one value, as Kirby's theorem gives for the 3-sphere,
the constant `1` is the one perturbative series, and for `n = 2` the one Ohtsuki series. -/
theorem isPerturbativePSUSeries_one_of_iff {n : ℕ} (hM : IsRationalHomologySphere (𝓡 3) M)
    (h1 : firstHomologyOrder M = 1)
    (hv : ∃ P : ℕ, ∀ p : ℕ, p.Prime → Odd p → P < p → ∀ s, IsPSUValue n p M o s ↔ s = 1)
    (x : PowerSeries ℚ) :
    (IsPerturbativePSUSeries n M o x ↔ x = PowerSeries.C 1) ∧
      (n = 2 → (IsRationalOhtsukiSeries M o x ↔ x = PowerSeries.C 1)) := by
  obtain ⟨P, hP⟩ := hv
  have h : ∀ p : ℕ, p.Prime → Odd p → P < p →
      ∀ k, IsCongruentAtPrime n p M o (PowerSeries.C 1) k := fun p hp ho hlt k =>
    ⟨1, hP p hp ho hlt, by rw [h1]; exact isExpansion_one hp _⟩
  refine ⟨⟨fun hx => isPerturbativePSUSeries_eq hx ⟨hM, fun k => ⟨P, fun p hp ho hlt =>
    h p hp ho hlt _⟩⟩, fun hx => hx ▸ ⟨hM, fun k => ⟨P, fun p hp ho hlt => h p hp ho hlt _⟩⟩⟩, ?_⟩
  rintro rfl
  exact ⟨fun hx => isRationalOhtsukiSeries_eq hx ⟨hM, P, fun p hp ho hlt => h p hp ho hlt _⟩,
    fun hx => hx ▸ ⟨hM, P, fun p hp ho hlt => h p hp ho hlt _⟩⟩

/-- The constant term of a perturbative series is determined: `1` and `2` are not both series of
one manifold. -/
theorem not_isPerturbativePSUSeries_one_and_two {n : ℕ} :
    ¬ (IsPerturbativePSUSeries n M o (PowerSeries.C 1) ∧
      IsPerturbativePSUSeries n M o (PowerSeries.C 2)) := by
  rintro ⟨⟨-, h1⟩, -, h2⟩
  obtain ⟨P, hP⟩ := h1 0
  obtain ⟨Q, hQ⟩ := h2 0
  obtain ⟨p, hle, hp⟩ := Nat.exists_infinite_primes (max (max P Q) 2 + 1)
  have ho := hp.odd_of_ne_two (by omega)
  obtain ⟨t, ht, -, m₁, hm₁, c₁, hc₁, e₁⟩ := hP p hp ho (by omega)
  obtain ⟨s, hs, -, m₂, hm₂, c₂, hc₂, e₂⟩ := hQ p hp ho (by omega)
  by_cases hv : IsPSUValue n p M o t
  · obtain rfl := (hs t).1 hv
    have hp' : Prime (p : ℤ) := Nat.prime_iff_prime_int.1 hp
    refine hp'.not_dvd_mul hm₁ hm₂ (CyclotomicAdic.natCast_dvd_of_eq_sub_one_mul hp one_ne_zero
      (by simpa using Complex.isPrimitiveRoot_exp p hp.ne_zero)
      (Subalgebra.sub_mem _ (Subalgebra.zsmul_mem _ hc₁ m₂) (Subalgebra.zsmul_mem _ hc₂ m₁)) ?_)
    simp [zsmul_eq_mul] at e₁ e₂ ⊢
    linear_combination (m₂ : ℂ) * e₁ - (m₁ : ℂ) * e₂
  · exact hv ((ht t).2 rfl)

/-- The two constants are not both perturbative `SO(3)` series of the 3-sphere. -/
theorem not_isPerturbativePSUSeries_one_and_two_sphere :
    ¬ (IsPerturbativePSUSeries 2 (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
        (Manifold.sphereOrientation 3) (PowerSeries.C 1) ∧
      IsPerturbativePSUSeries 2 (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
        (Manifold.sphereOrientation 3) (PowerSeries.C 2)) :=
  not_isPerturbativePSUSeries_one_and_two

/-- The series with the denominators `2 i + 3` is not an Ohtsuki series of the 3-sphere. -/
theorem not_isRationalOhtsukiSeries_oddReciprocals_sphere :
    ¬ IsRationalOhtsukiSeries (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
      (Manifold.sphereOrientation 3) (PowerSeries.mk fun i => (1 / (2 * i + 3) : ℚ)) :=
  not_isRationalOhtsukiSeries_oddReciprocals

/-- A manifold that is not a rational homology sphere, as `S¹ × S²`, has no series of either
kind. -/
theorem not_isPerturbativePSUSeries_of_not_isRationalHomologySphere
    (h : ¬ IsRationalHomologySphere (𝓡 3) M) {n : ℕ} {x : PowerSeries ℚ} :
    ¬ IsPerturbativePSUSeries n M o x ∧ ¬ IsRationalOhtsukiSeries M o x :=
  ⟨fun hx => h hx.1, fun hx => h hx.1⟩

/-- For `n < 2` there is no series. -/
theorem not_isPerturbativePSUSeries_of_lt_two {n : ℕ} (hn : n < 2) {x : PowerSeries ℚ} :
    ¬ IsPerturbativePSUSeries n M o x := by
  rintro ⟨-, h⟩
  obtain ⟨P, hP⟩ := h 0
  obtain ⟨p, hle, hp⟩ := Nat.exists_infinite_primes (max P 2 + 1)
  obtain ⟨t, ht, -⟩ := hP p hp (hp.odd_of_ne_two (by omega)) (by omega)
  exact absurd ((ht t).2 rfl).1 (by omega)

/-- The two notions pass along diffeomorphisms that keep the orientation. -/
theorem isPerturbativePSUSeries_of_diffeomorphic {M M' : BordismB.ClosedOrientedManifold 3}
    (hd : M.orientation.Diffeomorphic M'.orientation) {n : ℕ} {x : PowerSeries ℚ} :
    (IsPerturbativePSUSeries n M.carrier M.orientation x →
        IsPerturbativePSUSeries n M'.carrier M'.orientation x) ∧
      (IsRationalOhtsukiSeries M.carrier M.orientation x →
        IsRationalOhtsukiSeries M'.carrier M'.orientation x) := by
  obtain ⟨f, hf⟩ := hd
  have hr : IsRationalHomologySphere (𝓡 3) M.carrier →
      IsRationalHomologySphere (𝓡 3) M'.carrier ∧
        firstHomologyOrder M'.carrier = firstHomologyOrder M.carrier := fun h => by
    have he := (firstHomologyOrder_eq_of_homeomorph f.toHomeomorph).symm
    have := h.2.2.2.2.1
    have : ConnectedSpace M'.carrier :=
      f.toHomeomorph.surjective.connectedSpace f.toHomeomorph.continuous
    exact ⟨⟨by simp, inferInstance, inferInstance, inferInstance, inferInstance,
      Nat.finite_of_card_ne_zero (show firstHomologyOrder M'.carrier ≠ 0 by
        rw [he]; exact (firstHomologyOrder_pos h).ne')⟩, he⟩
  have hv : ∀ {m p : ℕ} (t : ℂ),
      IsPSUValue m p M'.carrier M'.orientation t ↔ IsPSUValue m p M.carrier M.orientation t :=
    fun t => ⟨fun h => PSUInvariantSanity.isPSUValue_of_diffeomorphic h
      (Manifold.Orientation.Diffeomorphic.symm ⟨f, hf⟩),
      fun h => PSUInvariantSanity.isPSUValue_of_diffeomorphic h ⟨f, hf⟩⟩
  refine ⟨?_, ?_⟩
  · rintro ⟨hM, h⟩
    refine ⟨(hr hM).1, fun k => ?_⟩
    obtain ⟨P, hP⟩ := h k
    refine ⟨P, fun p hp ho hlt => ?_⟩
    obtain ⟨t, ht, hc⟩ := hP p hp ho hlt
    exact ⟨t, fun s => (hv s).trans (ht s), by rw [(hr hM).2]; exact hc⟩
  · rintro ⟨hM, P, h⟩
    refine ⟨(hr hM).1, P, fun p hp ho hlt => ?_⟩
    obtain ⟨t, ht, hc⟩ := h p hp ho hlt
    exact ⟨t, fun s => (hv s).trans (ht s), by rw [(hr hM).2]; exact hc⟩

/-! ### The series of the 3-sphere and of lens spaces -/

/-- A perturbative `PSU(n)` series of the 3-sphere is the constant `1`, for every `n`. -/
theorem eq_one_of_isPerturbativePSUSeries_sphere {n : ℕ} {x : PowerSeries ℚ}
    (h : IsPerturbativePSUSeries n (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
      (Manifold.sphereOrientation 3) x) : x = PowerSeries.C 1 := by
  refine PowerSeries.ext (congrFun (CyclotomicAdic.ratSeq_ext
    (a := fun i => PowerSeries.coeff i x) (b := fun i =>
      PowerSeries.coeff i (PowerSeries.C (1 : ℚ)))
    fun k N => ?_))
  obtain ⟨P, hP⟩ := h.2 k
  obtain ⟨p, hle, hp⟩ := Nat.exists_infinite_primes (max P (max N 2) + 1)
  obtain ⟨t, ht, hc⟩ := hP p hp (hp.odd_of_ne_two (by omega)) (by omega)
  obtain ⟨hn, hlt, hsimp, hk, hsub, N', ρ, col, w₀, -, -, hρ, hmod, -, -⟩ := (ht t).2 rfl
  obtain rfl : 1 = t := (ht 1).1 ⟨hn, hlt, hsimp, hk, hsub, N', ρ, col, w₀, 0, [], hρ, hmod,
    Braid.isClosureSurgery_nil_sphere, (Lie.levelFormula_nil_zero _).symm⟩
  rw [IsCongruentAtPrime.IsExpansion, isRationalHomologySphere_sphere.2, Nat.cast_one,
    jacobiSym.one_left, Int.cast_one, one_pow, one_mul] at hc
  obtain ⟨-, h2⟩ := isExpansion_one (n := n) hp (k + 1)
  rw [Nat.cast_one, jacobiSym.one_left, Int.cast_one, one_pow, one_mul] at h2
  exact ⟨p, by omega, hp, _, _, Complex.isPrimitiveRoot_exp p hp.ne_zero, hc.2, h2⟩

/-- An Ohtsuki series of the 3-sphere is the constant `1`. -/
theorem eq_one_of_isRationalOhtsukiSeries_sphere {x : PowerSeries ℚ}
    (h : IsRationalOhtsukiSeries (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
      (Manifold.sphereOrientation 3) x) : x = PowerSeries.C 1 :=
  eq_one_of_isPerturbativePSUSeries_sphere (IsRationalOhtsukiSeries.isPerturbativePSUSeries h)

/-- Surgery on the unknot with framing `f > 0` gives a rational homology sphere with `h = f`. -/
theorem isRationalHomologySphere_lens {f : ℕ} (hf : 0 < f) {M : BordismB.ClosedOrientedManifold 3}
    (hM : Kirby.IsSurgery (⟨Knot.unknot.toSphere, fun _ => f⟩ :
      Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
      M.carrier M.orientation) :
    IsRationalHomologySphere (𝓡 3) M.carrier ∧ firstHomologyOrder M.carrier = f := by
  rw [← Knot.SphereTube.greatCircle_eq_unknot_toSphere] at hM
  obtain ⟨g⟩ := Kirby.IsSurgery.nonempty_homeomorph_lensSpace_natAbs
    (Int.natCast_ne_zero.2 hf.ne') hM
  rw [Int.natAbs_natCast] at g
  have h : firstHomologyOrder M.carrier = f :=
    (firstHomologyOrder_eq_of_homeomorph g).symm.trans
      (firstHomologyOrder_lensSpace f hf 1 isCoprime_one_right)
  have : ConnectedSpace (LensSpace f 1) := LensSpace.Sanity.connectedSpace _ 1
  have : ConnectedSpace M.carrier := g.surjective.connectedSpace g.continuous
  exact ⟨⟨by simp, inferInstance, inferInstance, inferInstance, inferInstance,
    Nat.finite_of_card_ne_zero (show firstHomologyOrder M.carrier ≠ 0 by omega)⟩, h⟩

/-- **The series of lens spaces.** A series is a perturbative `PSU(n)` series of the surgery on the
unknot with framing `f > 0` exactly if it is
`q ^ (-n (n² - 1) s(1, f) / 2) ∏ ([i / f] / [i]) ^ (n - i)`, the product over `0 < i < n`, where
`[r] = (q ^ (r / 2) - q ^ (-r / 2)) / (q ^ (1 / 2) - q ^ (-1 / 2))`, and the quantum invariant has
one value at every large prime. -/
theorem isPerturbativePSUSeries_lens {n f : ℕ} (hf : 0 < f) {M : BordismB.ClosedOrientedManifold 3}
    (hM : Kirby.IsSurgery (⟨Knot.unknot.toSphere, fun _ => f⟩ :
      Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
      M.carrier M.orientation) (x : PowerSeries ℚ) :
    IsPerturbativePSUSeries n M.carrier M.orientation x ↔
      (x * ∏ i ∈ Finset.Ico 1 n, (PowerSeries.binomialSeries ℚ (i / 2 : ℚ) -
          PowerSeries.binomialSeries ℚ (-i / 2 : ℚ)) ^ (n - i) =
        PowerSeries.binomialSeries ℚ (-(n * (n ^ 2 - 1) * dedekindSum 1 f / 2)) *
          ∏ i ∈ Finset.Ico 1 n, (PowerSeries.binomialSeries ℚ (i / f / 2 : ℚ) -
            PowerSeries.binomialSeries ℚ (-i / f / 2 : ℚ)) ^ (n - i)) ∧
      ∃ P : ℕ, ∀ p : ℕ, p.Prime → Odd p → P < p →
        ∃ t : ℂ, ∀ s, IsPSUValue n p M.carrier M.orientation s ↔ s = t := by
  obtain ⟨hR, hh⟩ := isRationalHomologySphere_lens hf hM
  rw [mul_prod_eq_iff n hf.ne']
  refine ⟨fun hx => ⟨FurtherNotions.LensSeries.eq_lensSeries hM hf hh hx, ?_⟩, ?_⟩
  · obtain ⟨P, hP⟩ := hx.2 0
    exact ⟨P, fun p hp ho hlt => (hP p hp ho hlt).imp fun _ h => h.1⟩
  · rintro ⟨rfl, P, hP⟩
    refine ⟨hR, fun k => ⟨max P (max f (k + 3)), fun p hp ho hlt => ?_⟩⟩
    obtain ⟨t, ht⟩ := hP p hp ho (by omega)
    exact ⟨t, ht,
      FurtherNotions.LensSeries.isExpansion_of_isSurgery hM hf hh hp (by omega) (by omega) ht⟩

/-- The Ohtsuki series of these manifolds is
`q ^ (-3 s(1, f)) (q ^ (1 / 2f) - q ^ (-1 / 2f)) / (q ^ (1 / 2) - q ^ (-1 / 2))`. -/
theorem isRationalOhtsukiSeries_lens {f : ℕ} (hf : 0 < f) {M : BordismB.ClosedOrientedManifold 3}
    (hM : Kirby.IsSurgery (⟨Knot.unknot.toSphere, fun _ => f⟩ :
      Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
      M.carrier M.orientation) (x : PowerSeries ℚ) :
    IsRationalOhtsukiSeries M.carrier M.orientation x ↔
      (x * (PowerSeries.binomialSeries ℚ (1 / 2 : ℚ) - PowerSeries.binomialSeries ℚ (-1 / 2 : ℚ)) =
        PowerSeries.binomialSeries ℚ (-3 * dedekindSum 1 f) *
          (PowerSeries.binomialSeries ℚ (1 / f / 2 : ℚ) -
            PowerSeries.binomialSeries ℚ (-1 / f / 2 : ℚ))) ∧
      ∃ P : ℕ, ∀ p : ℕ, p.Prime → Odd p → P < p →
        ∃ t : ℂ, ∀ s, IsPSUValue 2 p M.carrier M.orientation s ↔ s = t := by
  obtain ⟨hR, hh⟩ := isRationalHomologySphere_lens hf hM
  have h := mul_prod_eq_iff 2 hf.ne' (x := x)
  rw [Nat.Ico_succ_singleton, Finset.prod_singleton, Finset.prod_singleton, pow_one, pow_one,
    show -(((2 : ℕ) : ℚ) * (((2 : ℕ) : ℚ) ^ 2 - 1) * dedekindSum 1 f / 2) = -3 * dedekindSum 1 f by
      push_cast; ring, Nat.cast_one] at h
  rw [h]
  refine ⟨fun hx => ⟨FurtherNotions.LensSeries.eq_lensSeries hM hf hh
    (IsRationalOhtsukiSeries.isPerturbativePSUSeries hx), ?_⟩, ?_⟩
  · obtain ⟨-, P, hP⟩ := hx
    exact ⟨P, fun p hp ho hlt => (hP p hp ho hlt).imp fun _ h => h.1⟩
  · rintro ⟨rfl, P, hP⟩
    refine ⟨hR, max P f, fun p hp ho hlt => ?_⟩
    obtain ⟨t, ht⟩ := hP p hp ho (by omega)
    have h2 := hp.two_le
    exact ⟨t, ht, FurtherNotions.LensSeries.isExpansion_of_isSurgery hM hf hh hp (by omega)
      (by obtain ⟨j, rfl⟩ := ho; omega) ht⟩

/-- The rational homology sphere with `h = 2` given by surgery on the unknot with framing `2` has
for `n = 2` at `p = 3` and for `n = 4` at `p = 5` the congruence of the constant series `-1` and not
that of `1`, as `(2/3) = (2/5) = -1`.  Its perturbative `PSU(n)` series begin with
`2 ^ (-n (n - 1) / 2)`, which is `-1` modulo these primes. -/
theorem exists_isCongruentAtPrime_projectiveSpace :
    ∃ M : BordismB.ClosedOrientedManifold 3,
      Kirby.IsSurgery (⟨Knot.unknot.toSphere, fun _ => 2⟩ :
          Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
        M.carrier M.orientation ∧
      IsRationalHomologySphere (𝓡 3) M.carrier ∧ firstHomologyOrder M.carrier = 2 ∧
        (∀ n, n = 2 ∨ n = 4 →
          IsCongruentAtPrime n (n + 1) M.carrier M.orientation (PowerSeries.C (-1)) 1 ∧
            ¬ IsCongruentAtPrime n (n + 1) M.carrier M.orientation (PowerSeries.C 1) 1) ∧
        ∀ n x, IsPerturbativePSUSeries n M.carrier M.orientation x →
          PowerSeries.constantCoeff x = ((2 : ℚ) ^ (n * (n - 1) / 2))⁻¹ := by
  obtain ⟨M, hM⟩ := Kirby.exists_closedOrientedManifold_isSurgery
    (⟨Knot.unknot, fun _ => (2 : ℕ)⟩ : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1)
  obtain ⟨b, w, e, hw⟩ := Braid.exists_isFramedClosure_of_link
    (⟨Knot.unknot.toSphere, fun _ => (2 : ℕ)⟩ :
      Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
  obtain ⟨hR, h2⟩ := isRationalHomologySphere_lens two_pos (M := M) hM
  refine ⟨M, hM, hR, h2, fun n hn => ?_, fun n x hx => ?_⟩
  · have hp : (n + 1).Prime := by rcases hn with rfl | rfl <;> norm_num
    have hiff := isPSUValue_succ_iff (M := M.carrier) (o := M.orientation) (w := w)
      (n := n) (by omega) ⟨1, _, e, hw, hM⟩
    have hJ : (jacobiSym (2 : ℕ) (n + 1 : ℕ) : ℂ) ^ (n - 1) * 1 = -1 := by
      rcases hn with rfl | rfl <;> norm_num [jacobiSym]
    have hone := isCongruentToPartialSum_one_iff hp (Complex.isPrimitiveRoot_exp _ hp.ne_zero) (-1)
    refine ⟨⟨1, hiff, ?_⟩, ?_⟩
    · rw [IsCongruentAtPrime.IsExpansion, h2, hJ]
      simpa using (hone (-1)).2 (by simp)
    · rintro ⟨t, ht, hc⟩
      obtain rfl := (ht 1).1 ((hiff 1).2 rfl)
      rw [IsCongruentAtPrime.IsExpansion, h2, hJ] at hc
      have := (hone 1).1 (by simpa using hc)
      rcases hn with rfl | rfl <;> norm_num at this
  · rw [FurtherNotions.LensSeries.eq_lensSeries hM two_pos h2 hx,
      FurtherNotions.LensSeries.constantCoeff_lensSeries, Nat.cast_ofNat]

/-- The lens space with `h = 3`, with the orientation that surgery on the unknot with framing `3`
gives it.  For `n = 2` a series of either kind begins with `1/3 - (q - 1)/18`, for `n = 3` a
perturbative series begins with `1/27 - 2 (q - 1)/81`, and the constant `1` is a series for no
`n`. -/
theorem exists_series_lens_three :
    ∃ M : BordismB.ClosedOrientedManifold 3,
      Kirby.IsSurgery (⟨Knot.unknot.toSphere, fun _ => 3⟩ :
          Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
        M.carrier M.orientation ∧
      IsRationalHomologySphere (𝓡 3) M.carrier ∧ firstHomologyOrder M.carrier = 3 ∧
        (∀ x, IsPerturbativePSUSeries 2 M.carrier M.orientation x ∨
            IsRationalOhtsukiSeries M.carrier M.orientation x →
          PowerSeries.constantCoeff x = 1 / 3 ∧ PowerSeries.coeff 1 x = -1 / 18) ∧
        (∀ x, IsPerturbativePSUSeries 3 M.carrier M.orientation x →
          PowerSeries.constantCoeff x = 1 / 27 ∧ PowerSeries.coeff 1 x = -2 / 81) ∧
        (∀ n, ¬ IsPerturbativePSUSeries n M.carrier M.orientation (PowerSeries.C 1)) ∧
        ¬ IsRationalOhtsukiSeries M.carrier M.orientation (PowerSeries.C 1) := by
  obtain ⟨M, hM⟩ := Kirby.exists_closedOrientedManifold_isSurgery
    (⟨Knot.unknot, fun _ => (3 : ℕ)⟩ : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1)
  obtain ⟨hR, h3⟩ := isRationalHomologySphere_lens three_pos (M := M) hM
  have hs : ∀ n x, IsPerturbativePSUSeries n M.carrier M.orientation x → x = lensSeries n 3 :=
    fun n x => FurtherNotions.LensSeries.eq_lensSeries hM three_pos h3
  have hc := fun n => FurtherNotions.LensSeries.coeff_one_lensSeries n three_ne_zero
  have h0 : ∀ n, ¬ IsPerturbativePSUSeries n M.carrier M.orientation (PowerSeries.C 1) := by
    intro n hx
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by
      have : ¬ n < 2 := fun hn => not_isPerturbativePSUSeries_of_lt_two hn hx
      omega⟩
    have h1 := congrArg PowerSeries.constantCoeff (hs _ _ hx)
    rw [PowerSeries.constantCoeff_C, FurtherNotions.LensSeries.constantCoeff_lensSeries, eq_comm,
      inv_eq_one] at h1
    have h2 := (Nat.pow_eq_one.1 (by exact_mod_cast h1)).resolve_left (by norm_num)
    exact absurd h2 (Nat.div_pos (Nat.mul_le_mul (show 2 ≤ m + 2 by omega)
      (show 1 ≤ m + 2 - 1 by omega)) two_pos).ne'
  refine ⟨M, hM, hR, h3, fun x hx => ?_, fun x hx => ?_, h0,
    fun hx => h0 2 (IsRationalOhtsukiSeries.isPerturbativePSUSeries hx)⟩
  · rw [hs 2 x (hx.elim id IsRationalOhtsukiSeries.isPerturbativePSUSeries),
      FurtherNotions.LensSeries.constantCoeff_lensSeries, hc]
    norm_num
  · rw [hs 3 x hx, FurtherNotions.LensSeries.constantCoeff_lensSeries, hc]
    norm_num

/-! ### The series of integral homology spheres -/

/-- A series that converges to `t` at `ζ` has all its congruences. -/
theorem isCongruentToPartialSum_of_hasAdicValue {p : ℕ} {ζ t : ℂ} (hp : p.Prime)
    {x : PowerSeries ℤ} (h : IsOhtsukiSeries.HasAdicValue x ζ t) (k : ℕ) :
    IsCongruentToPartialSum p ζ t (x.map (Int.castRingHom ℚ)) k := by
  obtain ⟨c, hc, e⟩ := h k
  refine ⟨fun i _ => by simp [hp.ne_one], 1, (Nat.prime_iff_prime_int.1 hp).not_dvd_one, c, hc, ?_⟩
  simpa using e

/-- For an integral homology sphere whose invariant of level `p` is, at all large primes, the
one value of the `SO(3)` invariant (Kirby and Melvin), an Ohtsuki series with integer
coefficients is an Ohtsuki series here. -/
theorem isRationalOhtsukiSeries_of_isOhtsukiSeries {x : PowerSeries ℤ}
    (hx : IsOhtsukiSeries M o x)
    (hKM : ∃ P : ℕ, ∀ p : ℕ, p.Prime → Odd p → P < p → ∀ A : ℂˣ,
      (A : ℂ) = Complex.exp (2 * Real.pi * Complex.I / (4 * p)) →
        ∀ t, IsValue p A M o t → ∀ s, IsPSUValue 2 p M o s ↔ s = t) :
    IsRationalOhtsukiSeries M o (x.map (Int.castRingHom ℚ)) := by
  obtain ⟨⟨h1, h2, h3, h4, h5, h6⟩, hi⟩ := hx
  obtain ⟨P, hP⟩ := hKM
  refine ⟨⟨h1, h2, h3, h4, h5, inferInstance⟩, P, fun p hp ho hlt => ?_⟩
  let A : ℂˣ := Units.mk0 (Complex.exp (2 * Real.pi * Complex.I / (4 * p)))
    (Complex.exp_ne_zero _)
  have hA : IsPrimitiveRoot (A : ℂ) (4 * p ^ 1) := by
    simpa [A] using Complex.isPrimitiveRoot_exp (4 * p) (mul_ne_zero (by norm_num) hp.ne_zero)
  obtain ⟨t, ht, hc⟩ := hi p 1 A hp ho one_ne_zero hA
  rw [pow_one] at ht
  have h4p : (A : ℂ) ^ 4 = Complex.exp (2 * Real.pi * Complex.I / p) := by
    have : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hp.ne_zero
    simp only [A, Units.val_mk0, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    field_simp
  have hh : firstHomologyOrder M = 1 := Nat.card_unique
  refine ⟨t, hP p hp ho hlt A rfl t ht, ?_⟩
  rw [h4p] at hc
  simpa [IsCongruentAtPrime.IsExpansion, hh] using
    isCongruentToPartialSum_of_hasAdicValue hp hc ((p - 1) / 2)

end PerturbativeInvariantSanity

end WRT
