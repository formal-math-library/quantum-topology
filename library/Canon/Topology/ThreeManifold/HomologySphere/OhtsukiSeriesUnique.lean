import Canon.Topology.ThreeManifold.HomologySphere.UnifiedInvariant
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval

noncomputable section

namespace PowerSeries

/-- For `ζ ∈ ℂ` a primitive `p`-th root of unity, `p` prime, an integer `N` that is `(ζ - 1) y`
with `y ∈ ℤ[ζ]` is a multiple of `p`: the integers of the ideal `(ζ - 1)` of `ℤ[ζ]` lie in `p ℤ`.
Writing `y = P(ζ)`, `P ∈ ℤ[X]`, the polynomial `N - (X - 1) P` vanishes at `ζ`, so the cyclotomic
polynomial `Φ_p` divides it in `ℤ[X]`; at `X = 1` this reads `N = Φ_p(1) R(1) = p R(1)`. -/
theorem prime_dvd_of_intCast_eq_sub_one_mul {p : ℕ} (hp : p.Prime) {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ p) {N : ℤ} {y : ℂ} (hy : y ∈ Algebra.adjoin ℤ {ζ})
    (h : (N : ℂ) = (ζ - 1) * y) : (p : ℤ) ∣ N := by
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hy
  obtain ⟨P, rfl⟩ := hy
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at h
  have hQ : Polynomial.aeval ζ (Polynomial.C N - (Polynomial.X - 1) * P) = 0 := by
    rw [map_sub, Polynomial.aeval_C, map_mul, map_sub, Polynomial.aeval_X, map_one, eq_intCast]
    linear_combination h
  obtain ⟨R, hR⟩ := (Polynomial.cyclotomic_eq_minpoly hζ hp.pos).symm ▸
    minpoly.isIntegrallyClosed_dvd (hζ.isIntegral hp.pos) hQ
  have : Fact p.Prime := ⟨hp⟩
  have he := congrArg (Polynomial.eval 1) hR
  simp only [Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_X,
    Polynomial.eval_one, sub_self, zero_mul, sub_zero,
    Polynomial.eval_one_cyclotomic_prime] at he
  exact ⟨_, he⟩

/-- Sufficiency of infinitely many primes: if `F` is an Ohtsuki series of `τ`, and `G` satisfies
Ohtsuki's congruences `m (τ(ζ) - Σ_{i ≤ n} μ_i (ζ - 1)^i) ∈ (ζ - 1)^{n+1} ℤ[ζ]`, `p ∤ m`, for
every `n` at one `ζ` of order `p` for infinitely many primes `p` (the `μ_i` the coefficients of
`G`), then `F = G`. Were the first differing coefficients `λ_k ≠ μ_k`, the two congruences at
`n = k` would put the integer `m m' (λ_k - μ_k) den` into `(ζ - 1) ℤ[ζ]`, hence into `p ℤ`, for
primes `p` beyond its absolute value. -/
theorem IsOhtsukiSeries.eq_of_frequently {F G : ℚ⟦X⟧} {τ : CommGroup.torsion ℂˣ → ℂ}
    (hF : F.IsOhtsukiSeries τ)
    (hG : ∀ n N : ℕ, ∃ p : ℕ, N ≤ p ∧ p.Prime ∧ ∃ ζ : CommGroup.torsion ℂˣ,
      orderOf (ζ : ℂˣ) = p ∧ ∃ m : ℤ, ¬ (p : ℤ) ∣ m ∧ ∃ x ∈ Algebra.adjoin ℤ {((ζ : ℂˣ) : ℂ)},
        (m : ℂ) * (τ ζ - ∑ i ∈ Finset.range (n + 1),
          ((PowerSeries.coeff i G : ℚ) : ℂ) * (((ζ : ℂˣ) : ℂ) - 1) ^ i) =
        (((ζ : ℂˣ) : ℂ) - 1) ^ (n + 1) * x) :
    F = G := by
  ext k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  obtain ⟨c, hc⟩ : ∃ c : ℚ, c = PowerSeries.coeff k F - PowerSeries.coeff k G := ⟨_, rfl⟩
  obtain ⟨p₀, hp₀⟩ := hF k
  obtain ⟨p, hpN, hp, ζ, hζ, m₂, hm₂, x₂, hx₂, he₂⟩ := hG k (p₀ + 3 + c.num.natAbs)
  obtain ⟨m₁, hm₁, x₁, hx₁, he₁⟩ := hp₀ p hp (by omega) (by omega) ζ hζ
  have hprim : IsPrimitiveRoot ((ζ : ℂˣ) : ℂ) p :=
    hζ ▸ IsPrimitiveRoot.coe_units_iff.2 (IsPrimitiveRoot.orderOf _)
  have hw : ((ζ : ℂˣ) : ℂ) - 1 ≠ 0 := by
    intro h0
    have h1 : (ζ : ℂˣ) = 1 := Units.ext (by simpa [sub_eq_zero] using h0)
    rw [h1, orderOf_one] at hζ
    have := hp.two_le
    omega
  have hlow : ∑ i ∈ Finset.range k,
      ((PowerSeries.coeff i F : ℚ) : ℂ) * (((ζ : ℂˣ) : ℂ) - 1) ^ i =
      ∑ i ∈ Finset.range k, ((PowerSeries.coeff i G : ℚ) : ℂ) * (((ζ : ℂˣ) : ℂ) - 1) ^ i :=
    Finset.sum_congr rfl fun i hi => by rw [ih i (Finset.mem_range.1 hi)]
  rw [Finset.sum_range_succ, hlow] at he₁
  rw [Finset.sum_range_succ] at he₂
  have hden : (((PowerSeries.coeff k F - PowerSeries.coeff k G : ℚ)) : ℂ) * (c.den : ℂ) =
      (c.num : ℂ) := by
    rw [← hc]
    exact_mod_cast Rat.mul_den_eq_num c
  push_cast at hden
  have h1 : (((ζ : ℂˣ) : ℂ) - 1) ^ k * ((m₁ : ℂ) * m₂ * c.num) =
      (((ζ : ℂˣ) : ℂ) - 1) ^ k * ((((ζ : ℂˣ) : ℂ) - 1) *
        ((c.den : ℂ) * ((m₁ : ℂ) * x₂ - (m₂ : ℂ) * x₁))) := by
    linear_combination (-(((ζ : ℂˣ) : ℂ) - 1) ^ k * m₁ * m₂) * hden +
      ((c.den : ℂ) * m₁) * he₂ - ((c.den : ℂ) * m₂) * he₁
  have h2 : ((m₁ * m₂ * c.num : ℤ) : ℂ) = (((ζ : ℂˣ) : ℂ) - 1) *
      ((c.den : ℂ) * ((m₁ : ℂ) * x₂ - (m₂ : ℂ) * x₁)) := by
    push_cast
    exact mul_left_cancel₀ (pow_ne_zero k hw) h1
  have hy : (c.den : ℂ) * ((m₁ : ℂ) * x₂ - (m₂ : ℂ) * x₁) ∈
      Algebra.adjoin ℤ {((ζ : ℂˣ) : ℂ)} :=
    Subalgebra.mul_mem _ (Subalgebra.natCast_mem _ _) (Subalgebra.sub_mem _
      (Subalgebra.mul_mem _ (Subalgebra.intCast_mem _ _) hx₂)
      (Subalgebra.mul_mem _ (Subalgebra.intCast_mem _ _) hx₁))
  have hdvd := prime_dvd_of_intCast_eq_sub_one_mul hp hprim hy h2
  have hpi := Nat.prime_iff_prime_int.1 hp
  have hnum : (p : ℤ) ∣ c.num := by
    rcases hpi.dvd_or_dvd hdvd with h | h
    · rcases hpi.dvd_or_dvd h with h | h
      · exact absurd h hm₁
      · exact absurd h hm₂
    · exact h
  have h0 : c.num = 0 := by
    by_contra hne
    have := Int.natAbs_le_of_dvd_ne_zero hnum hne
    rw [Int.natAbs_natCast] at this
    omega
  exact sub_eq_zero.1 (hc ▸ Rat.num_eq_zero.1 h0)

/-- Uniqueness of the Ohtsuki series: two series `F, G ∈ ℚ[[q - 1]]` that are both Ohtsuki series
of the same function `τ` on the roots of unity are equal. In particular Ohtsuki's `τ^O(M)`, the
Ohtsuki series of the WRT function of `M = S³_L`, is a single series once it exists. The ground
is `(ζ - 1) ∩ ℤ_(p) = p ℤ_(p)`: the congruences of `F` and `G` at large primes `p` force their
coefficients to agree one after another. -/
theorem IsOhtsukiSeries_unique {F G : ℚ⟦X⟧} {τ : CommGroup.torsion ℂˣ → ℂ}
    (hF : F.IsOhtsukiSeries τ) (hG : G.IsOhtsukiSeries τ) : F = G :=
  hF.eq_of_frequently fun n N => by
    obtain ⟨p₀, hp₀⟩ := hG n
    obtain ⟨p, hpN, hp⟩ := Nat.exists_infinite_primes (N + p₀ + 3)
    have hμ := Complex.isPrimitiveRoot_exp p hp.ne_zero
    have hμu := IsPrimitiveRoot.isUnit_unit hp.ne_zero hμ
    exact ⟨p, by omega, hp, ⟨_, hμu.isOfFinOrder hp.ne_zero⟩, hμu.eq_orderOf.symm,
      hp₀ p hp (by omega) (by omega) ⟨_, hμu.isOfFinOrder hp.ne_zero⟩ hμu.eq_orderOf.symm⟩

/-- Habiro's characterisation (12.4) gives Ohtsuki's. Habiro defines `τ^O(M) ∈ ℤ[[q - 1]]` by
`ev_ζ(τ^O(M)) = τ_ζ(M)` in `ℤ_p[ζ] = lim ℤ[ζ]/((ζ - 1)^n)` at every `ζ` of odd prime power order
`p^e`. For `G ∈ ℤ[[q - 1]]` the tail `Σ_{i > n} μ_i (ζ - 1)^i` lies in `(ζ - 1)^{n+1}`, so this
reads `τ(ζ) - Σ_{i ≤ n} μ_i (ζ - 1)^i ∈ (ζ - 1)^{n+1} ℤ[ζ]` for every `n`, the hypothesis here.
Such a `G`, read in `ℚ[[q - 1]]`, is an Ohtsuki series of `τ` (with `m = 1`, at every odd prime).
The converse at the WRT function is the theorem of Lawrence and Rozansky, not proved here. -/
theorem isOhtsukiSeries_of_habiro {G : ℤ⟦X⟧} {τ : CommGroup.torsion ℂˣ → ℂ}
    (h : ∀ ζ : CommGroup.torsion ℂˣ, ∀ p e : ℕ, p.Prime → p ≠ 2 →
      orderOf (ζ : ℂˣ) = p ^ (e + 1) → ∀ n : ℕ, ∃ x ∈ Algebra.adjoin ℤ {((ζ : ℂˣ) : ℂ)},
        τ ζ - ∑ i ∈ Finset.range (n + 1),
          ((PowerSeries.coeff i G : ℤ) : ℂ) * (((ζ : ℂˣ) : ℂ) - 1) ^ i =
        (((ζ : ℂˣ) : ℂ) - 1) ^ (n + 1) * x) :
    (G.map (Int.castRingHom ℚ)).IsOhtsukiSeries τ := by
  intro n
  refine ⟨0, fun p hp hp2 _ ζ hζ => ⟨1, fun h1 => hp.one_lt.ne' ?_, ?_⟩⟩
  · exact_mod_cast Int.eq_one_of_dvd_one (by positivity) h1
  · obtain ⟨x, hx, he⟩ := h ζ p 0 hp hp2 (by rw [hζ, zero_add, pow_one]) n
    refine ⟨x, hx, ?_⟩
    simp only [PowerSeries.coeff_map, eq_intCast, Rat.cast_intCast, Int.cast_one, one_mul]
    exact he

/-- A series `G ∈ ℤ[[q - 1]]` with Habiro's property (12.4) for `τ` is the Ohtsuki series of `τ`:
any Ohtsuki series `F` of `τ` equals `G` read in `ℚ[[q - 1]]`. So where Habiro's `τ^O(M)` exists,
Ohtsuki's `τ^O(M)` is that same series. -/
theorem IsOhtsukiSeries.eq_map_of_habiro {F : ℚ⟦X⟧} {G : ℤ⟦X⟧} {τ : CommGroup.torsion ℂˣ → ℂ}
    (hF : F.IsOhtsukiSeries τ)
    (h : ∀ ζ : CommGroup.torsion ℂˣ, ∀ p e : ℕ, p.Prime → p ≠ 2 →
      orderOf (ζ : ℂˣ) = p ^ (e + 1) → ∀ n : ℕ, ∃ x ∈ Algebra.adjoin ℤ {((ζ : ℂˣ) : ℂ)},
        τ ζ - ∑ i ∈ Finset.range (n + 1),
          ((PowerSeries.coeff i G : ℤ) : ℂ) * (((ζ : ℂˣ) : ℂ) - 1) ^ i =
        (((ζ : ℂˣ) : ℂ) - 1) ^ (n + 1) * x) :
    F = G.map (Int.castRingHom ℚ) :=
  IsOhtsukiSeries_unique hF (isOhtsukiSeries_of_habiro h)

end PowerSeries
