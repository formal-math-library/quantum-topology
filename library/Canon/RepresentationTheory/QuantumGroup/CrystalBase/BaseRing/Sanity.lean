import Canon.RepresentationTheory.QuantumGroup.CrystalBase.BaseRing

noncomputable section

namespace QuantumGroup.CrystalBaseRingSanity

open Polynomial IsDedekindDomain QuantumGroup

/-- `q ∈ A`: `q` has no pole at `q = 0` (it vanishes there). A reading of ⸤without pole⸥ at
`q = ∞` would fail here.
See more: Kashiwara, Saito, *Geometric construction of crystal bases*, §2.2, pdf p. 4.
Catalogue: qt-def-crystal-base-ring-a. -/
theorem X_mem : (RatFunc.X : RatFunc ℚ) ∈ crystalBaseRing ℚ := by
  rw [mem_crystalBaseRing_iff, valuation_X_eq_neg_one]
  exact le_of_lt (by decide)

/-- `q⁻¹ ∉ A`: `q⁻¹` has a pole at `q = 0`. A reading of `A` as the Laurent polynomials, or as
the functions without pole at `q = ∞`, would fail here.
See more: Kashiwara, Saito, *Geometric construction of crystal bases*, §2.2, pdf p. 4.
Catalogue: qt-def-crystal-base-ring-a. -/
theorem X_inv_not_mem : (RatFunc.X : RatFunc ℚ)⁻¹ ∉ crystalBaseRing ℚ := by
  rw [mem_crystalBaseRing_iff, map_inv₀, valuation_X_eq_neg_one, not_le]
  decide

/-- `1 + q ≠ 0` in `ℚ(q)`.

See more: Kashiwara, Saito, *Geometric construction of crystal bases*, §2.2, pdf p. 4.
Catalogue: qt-def-crystal-base-ring-a. -/
theorem one_add_X_ne_zero : (1 + RatFunc.X : RatFunc ℚ) ≠ 0 := by
  rw [← RatFunc.algebraMap_X, ← map_one (algebraMap ℚ[X] (RatFunc ℚ)), ← map_add]
  exact (map_ne_zero_iff _ (IsFractionRing.injective ℚ[X] (RatFunc ℚ))).mpr
    (by rw [add_comm]; simpa using (X_add_C_ne_zero (1 : ℚ)))

/-- `(1 + q)⁻¹ ∈ A`: its only pole is at `q = -1`.
See more: Kashiwara, Saito, *Geometric construction of crystal bases*, §2.2, pdf p. 4.
Catalogue: qt-def-crystal-base-ring-a. -/
theorem one_add_X_inv_mem : (1 + RatFunc.X : RatFunc ℚ)⁻¹ ∈ crystalBaseRing ℚ := by
  have h := div_mem_crystalBaseRing (1 : ℚ[X]) (1 + X) (by simp)
  simpa [RatFunc.algebraMap_X] using h

/-- `(1 + q)⁻¹` is the image of no polynomial: `A` is not `ℚ[q]`, which a reading of the source's
definition of `A` as a ring of polynomials would give.
See more: Kashiwara, Saito, *Geometric construction of crystal bases*, §2.2, pdf p. 4.
Catalogue: qt-def-crystal-base-ring-a. -/
theorem one_add_X_inv_not_polynomial (p : ℚ[X]) :
    algebraMap ℚ[X] (RatFunc ℚ) p ≠ (1 + RatFunc.X : RatFunc ℚ)⁻¹ := by
  intro h
  have h1 := one_add_X_ne_zero
  have h2 : algebraMap ℚ[X] (RatFunc ℚ) (p * (1 + X)) = algebraMap ℚ[X] (RatFunc ℚ) 1 := by
    rw [map_mul, map_add, map_one, RatFunc.algebraMap_X, h, inv_mul_cancel₀ h1]
  have h3 : p * (1 + X) = 1 := IsFractionRing.injective ℚ[X] (RatFunc ℚ) h2
  have hu : IsUnit (1 + X : ℚ[X]) := IsUnit.of_mul_eq_one p (by rw [mul_comm]; exact h3)
  have hd := natDegree_eq_zero_of_isUnit hu
  rw [add_comm, ← C_1, natDegree_X_add_C] at hd
  exact one_ne_zero hd

/-- `q⁻¹` is no quotient `p / r` of polynomials with `r(0) ≠ 0`: the pole of `q⁻¹` at `q = 0`
cannot be written away, by the characterization `mem_crystalBaseRing_iff_exists_div`.
See more: Kashiwara, Saito, *Geometric construction of crystal bases*, §2.2, pdf p. 4.
Catalogue: qt-def-crystal-base-ring-a. -/
theorem X_inv_not_div : ¬ ∃ p r : ℚ[X], r.eval 0 ≠ 0 ∧
    (RatFunc.X : RatFunc ℚ)⁻¹ = algebraMap ℚ[X] (RatFunc ℚ) p / algebraMap ℚ[X] (RatFunc ℚ) r :=
  fun h => X_inv_not_mem ((mem_crystalBaseRing_iff_exists_div _).mpr h)

/-- `(q³ + 1) / (q² - 2q + 5) ∈ A`: the denominator is `5` at `q = 0`.
See more: Kashiwara, Saito, *Geometric construction of crystal bases*, §2.2, pdf p. 4.
Catalogue: qt-def-crystal-base-ring-a. -/
theorem cubic_div_quadratic_mem :
    algebraMap ℚ[X] (RatFunc ℚ) (X ^ 3 + 1) / algebraMap ℚ[X] (RatFunc ℚ) (X ^ 2 - 2 * X + 5) ∈
      crystalBaseRing ℚ :=
  div_mem_crystalBaseRing _ _ (by norm_num)

/-- `q` is no unit of `A`: `A` is not a field, and `qA` is a proper ideal, so that `L / qL` of a
crystal base is not forced to vanish.
See more: Kashiwara, Saito, *Geometric construction of crystal bases*, §2.2, pdf p. 4.
Catalogue: qt-def-crystal-base-ring-a. -/
theorem X_not_isUnit : ¬ IsUnit (⟨RatFunc.X, X_mem⟩ : crystalBaseRing ℚ) := by
  rintro ⟨u, hu⟩
  have h2 : (RatFunc.X : RatFunc ℚ) *
      (((u⁻¹ : (crystalBaseRing ℚ)ˣ) : crystalBaseRing ℚ) : RatFunc ℚ) = 1 := by
    have h1 := congrArg Subtype.val u.mul_inv
    rw [Subring.coe_mul, hu] at h1
    exact h1
  apply X_inv_not_mem
  rw [← eq_inv_of_mul_eq_one_right h2]
  exact SetLike.coe_mem _

/-- `1 + q` is a unit of `A`: its inverse `(1 + q)⁻¹` has no pole at `q = 0`.
See more: Kashiwara, Saito, *Geometric construction of crystal bases*, §2.2, pdf p. 4.
Catalogue: qt-def-crystal-base-ring-a. -/
theorem one_add_X_isUnit :
    IsUnit (⟨1 + RatFunc.X, add_mem (one_mem _) X_mem⟩ : crystalBaseRing ℚ) := by
  refine isUnit_iff_exists_inv.mpr ⟨⟨_, one_add_X_inv_mem⟩, ?_⟩
  apply Subtype.ext
  simp only [Subring.coe_mul, Subring.coe_one]
  exact mul_inv_cancel₀ one_add_X_ne_zero

/-- Every `f ∈ A` is `c + q g` with `c ∈ ℚ` (the value `f(0)`) and `g ∈ A`: so `A = ℚ + qA`.
See more: Kashiwara, Saito, *Geometric construction of crystal bases*, §2.2, pdf p. 4.
Catalogue: qt-def-crystal-base-ring-a. -/
theorem eq_C_add_X_mul {f : RatFunc ℚ} (hf : f ∈ crystalBaseRing ℚ) :
    ∃ c : ℚ, ∃ g ∈ crystalBaseRing ℚ, f = RatFunc.C c + RatFunc.X * g := by
  obtain ⟨p, r, hr, rfl⟩ := exists_div_of_mem_crystalBaseRing hf
  obtain ⟨c, hc⟩ : ∃ c : ℚ, c = p.eval 0 / r.eval 0 := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : X ∣ p - C c * r := by
    rw [X_dvd_iff, coeff_zero_eq_eval_zero]
    simp [hc, div_mul_cancel₀ _ hr]
  refine ⟨c, _, div_mem_crystalBaseRing s r hr, ?_⟩
  have hr0 : algebraMap ℚ[X] (RatFunc ℚ) r ≠ 0 := by
    refine (map_ne_zero_iff _ (IsFractionRing.injective ℚ[X] (RatFunc ℚ))).mpr ?_
    rintro rfl
    simp at hr
  have hp : p = C c * r + X * s := by rw [← hs]; ring
  rw [hp, map_add, map_mul, map_mul, RatFunc.algebraMap_C, RatFunc.algebraMap_X]
  field_simp

/-- `A` is not all of `ℚ(q)`, and it is not `ℚ[q]`: both at once, from `q⁻¹ ∉ A` and
`(1 + q)⁻¹ ∈ A`.
See more: Kashiwara, Saito, *Geometric construction of crystal bases*, §2.2, pdf p. 4.
Catalogue: qt-def-crystal-base-ring-a. -/
theorem ne_top_and_ne_polynomials :
    crystalBaseRing ℚ ≠ ⊤ ∧
      ∃ f ∈ crystalBaseRing ℚ, ∀ p : ℚ[X], algebraMap ℚ[X] (RatFunc ℚ) p ≠ f :=
  ⟨fun h => X_inv_not_mem (h ▸ Subring.mem_top _),
    ⟨_, one_add_X_inv_mem, one_add_X_inv_not_polynomial⟩⟩

end QuantumGroup.CrystalBaseRingSanity
