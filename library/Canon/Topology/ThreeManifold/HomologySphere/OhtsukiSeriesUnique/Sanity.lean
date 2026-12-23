import Canon.Topology.ThreeManifold.HomologySphere.OhtsukiSeriesUnique

noncomputable section

namespace OhtsukiSeriesUniqueSanity

/-- No prime divides `1` in `ℤ`. -/
theorem prime_not_dvd_one {p : ℕ} (hp : p.Prime) : ¬ (p : ℤ) ∣ 1 := fun h =>
  hp.one_lt.ne' (by exact_mod_cast Int.eq_one_of_dvd_one (by positivity) h)

/-- The constant function `1` has Ohtsuki series `1`. -/
theorem one_isOhtsukiSeries_one : (1 : PowerSeries ℚ).IsOhtsukiSeries fun _ => 1 := by
  intro n
  refine ⟨0, fun p hp _ _ ζ _ => ⟨1, prime_not_dvd_one hp, 0, zero_mem _, ?_⟩⟩
  simp [Finset.sum_range_succ', PowerSeries.coeff_one]

/-- The function `q : ζ ↦ ζ` has Ohtsuki series `1 + (q - 1)`. -/
theorem one_add_X_isOhtsukiSeries_id :
    (1 + PowerSeries.X : PowerSeries ℚ).IsOhtsukiSeries fun ζ => ((ζ : ℂˣ) : ℂ) := by
  intro n
  refine ⟨0, fun p hp _ _ ζ _ => ⟨1, prime_not_dvd_one hp, ?_⟩⟩
  rcases n with _ | k
  · exact ⟨1, one_mem _, by simp⟩
  · refine ⟨0, zero_mem _, ?_⟩
    simp [Finset.sum_range_succ', PowerSeries.coeff_one, PowerSeries.coeff_X]

/-- The Ohtsuki series of the constant function `1` (the WRT function of `S³`) is `1` and no other
series: any `F` with `F.IsOhtsukiSeries (fun _ => 1)` is `1`. -/
theorem eq_one_of_isOhtsukiSeries_one {F : PowerSeries ℚ} (hF : F.IsOhtsukiSeries fun _ => 1) :
    F = 1 :=
  PowerSeries.IsOhtsukiSeries_unique hF one_isOhtsukiSeries_one

/-- The Ohtsuki series of `q : ζ ↦ ζ` is `1 + (q - 1)` and no other series; in particular it is
not `1`, the series of the constant `1`. -/
theorem eq_one_add_X_of_isOhtsukiSeries_id {F : PowerSeries ℚ}
    (hF : F.IsOhtsukiSeries fun ζ => ((ζ : ℂˣ) : ℂ)) : F = 1 + PowerSeries.X ∧ F ≠ 1 := by
  have h := PowerSeries.IsOhtsukiSeries_unique hF one_add_X_isOhtsukiSeries_id
  refine ⟨h, fun h1 => ?_⟩
  have h2 := congrArg (PowerSeries.coeff 1) (h.symm.trans h1)
  simp [PowerSeries.coeff_one, PowerSeries.coeff_X] at h2

/-- The arithmetic lemma refuses a unit: at a primitive `p`-th root of unity `ζ`, the integer `1`
is not `(ζ - 1) y` for any `y ∈ ℤ[ζ]`, since `p ∤ 1`. -/
theorem one_ne_sub_one_mul {p : ℕ} (hp : p.Prime) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ p) {y : ℂ}
    (hy : y ∈ Algebra.adjoin ℤ {ζ}) : (1 : ℂ) ≠ (ζ - 1) * y := fun h =>
  prime_not_dvd_one hp
    (PowerSeries.prime_dvd_of_intCast_eq_sub_one_mul hp hζ hy (by exact_mod_cast h))

/-- Habiro's property (12.4) for the constant `1` and the integral series `1` gives Ohtsuki's:
`1 ∈ ℤ[[q - 1]]`, read in `ℚ[[q - 1]]`, is the Ohtsuki series of the constant `1`. -/
theorem habiro_one_isOhtsukiSeries_one :
    ((1 : PowerSeries ℤ).map (Int.castRingHom ℚ)).IsOhtsukiSeries fun _ => 1 :=
  PowerSeries.isOhtsukiSeries_of_habiro fun _ _ _ _ _ _ _ =>
    ⟨0, zero_mem _, by simp [PowerSeries.coeff_one]⟩

/-- Habiro's (12.4) is strictly stronger than Ohtsuki's form on an arbitrary function: for
`τ(ζ) = 1 + (ζ - 1)^{ord ζ}`, whose Ohtsuki series is `1`, the integral series `1` fails (12.4) at
`ζ = exp(2πi/3)` and `n = 3`: `(ζ - 1)^3 ∈ (ζ - 1)^4 ℤ[ζ]` would make `ζ - 1` a unit of `ℤ[ζ]`,
and `1 ∈ (ζ - 1) ℤ[ζ]` would give `3 ∣ 1`. -/
theorem not_habiro_one_add_sub_one_pow_orderOf :
    ¬ ∀ ζ : CommGroup.torsion ℂˣ, ∀ p e : ℕ, p.Prime → p ≠ 2 →
      orderOf (ζ : ℂˣ) = p ^ (e + 1) → ∀ n : ℕ, ∃ x ∈ Algebra.adjoin ℤ {((ζ : ℂˣ) : ℂ)},
        (1 + (((ζ : ℂˣ) : ℂ) - 1) ^ orderOf (ζ : ℂˣ)) - ∑ i ∈ Finset.range (n + 1),
          ((PowerSeries.coeff i (1 : PowerSeries ℤ) : ℤ) : ℂ) * (((ζ : ℂˣ) : ℂ) - 1) ^ i =
        (((ζ : ℂˣ) : ℂ) - 1) ^ (n + 1) * x := by
  intro h
  have hμ := Complex.isPrimitiveRoot_exp 3 (by norm_num)
  have hμu := IsPrimitiveRoot.isUnit_unit (by norm_num) hμ
  obtain ⟨x, hx, he⟩ := h ⟨_, hμu.isOfFinOrder (by norm_num)⟩ 3 0 Nat.prime_three (by norm_num)
    (by rw [zero_add, pow_one]; exact hμu.eq_orderOf.symm) 3
  generalize hζ : (⟨_, hμu.isOfFinOrder (by norm_num)⟩ : CommGroup.torsion ℂˣ) = ζ at hx he
  have ho : orderOf (ζ : ℂˣ) = 3 := hζ ▸ hμu.eq_orderOf.symm
  have hprim : IsPrimitiveRoot ((ζ : ℂˣ) : ℂ) 3 :=
    ho ▸ IsPrimitiveRoot.coe_units_iff.2 (IsPrimitiveRoot.orderOf _)
  have hw : ((ζ : ℂˣ) : ℂ) - 1 ≠ 0 := sub_ne_zero.2 (hprim.ne_one (by norm_num))
  have hs : ∑ i ∈ Finset.range (3 + 1),
      ((PowerSeries.coeff i (1 : PowerSeries ℤ) : ℤ) : ℂ) * (((ζ : ℂˣ) : ℂ) - 1) ^ i = 1 := by
    simp [PowerSeries.coeff_one]
  rw [hs, ho] at he
  have h0 : (((ζ : ℂˣ) : ℂ) - 1) ^ 3 * (1 - (((ζ : ℂˣ) : ℂ) - 1) * x) = 0 := by
    linear_combination he
  have h1 : ((1 : ℤ) : ℂ) = (((ζ : ℂˣ) : ℂ) - 1) * x := by
    have := (mul_eq_zero.1 h0).resolve_left (pow_ne_zero 3 hw)
    push_cast
    linear_combination this
  exact prime_not_dvd_one Nat.prime_three
    (PowerSeries.prime_dvd_of_intCast_eq_sub_one_mul Nat.prime_three hprim hx h1)

end OhtsukiSeriesUniqueSanity
