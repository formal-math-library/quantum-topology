import Canon.Skein.Teichmuller.FockGoncharov.PositiveAtlas

noncomputable section

namespace PositiveAtlasFurtherChecks3

open CategoryTheory AlgebraicGeometry

local notation "𝕃" n:max => AddMonoidAlgebra ℚ (Fin n →₀ ℤ)

theorem coeff_one_nonneg (n : ℕ) (m : Fin n →₀ ℤ) : 0 ≤ (1 : 𝕃 n).coeff m := by
  rw [AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  split_ifs <;> norm_num

theorem coeff_mul_nonneg {n : ℕ} {a b : 𝕃 n} (ha : ∀ m, 0 ≤ a.coeff m)
    (hb : ∀ m, 0 ≤ b.coeff m) (m : Fin n →₀ ℤ) : 0 ≤ (a * b).coeff m := by
  classical
  rw [AddMonoidAlgebra.coeff_mul]
  unfold Finsupp.sum
  refine Finset.sum_nonneg fun m₁ _ => Finset.sum_nonneg fun m₂ _ => ?_
  dsimp only
  split_ifs
  · exact mul_nonneg (ha m₁) (hb m₂)
  · exact le_rfl

theorem single_add_one {n : ℕ} (a b : Fin n →₀ ℤ) :
    (AddMonoidAlgebra.single (a + b) (1 : ℚ) : 𝕃 n) =
      AddMonoidAlgebra.single a 1 * AddMonoidAlgebra.single b 1 := by
  rw [AddMonoidAlgebra.single_mul_single, mul_one]

section Fraction

variable {n : ℕ} {K : Type*} [CommRing K] (ρ : 𝕃 n →+* K)

theorem isPositiveFraction_one : IsPositiveFraction ρ 1 :=
  ⟨1, 1, one_ne_zero, one_ne_zero, coeff_one_nonneg n, coeff_one_nonneg n,
    by rw [map_one]; exact isUnit_one, by rw [one_mul]⟩

theorem isPositiveFraction_mul {f g : K} (hf : IsPositiveFraction ρ f)
    (hg : IsPositiveFraction ρ g) : IsPositiveFraction ρ (f * g) := by
  obtain ⟨a, b, ha, hb, hac, hbc, hu, hfab⟩ := hf
  obtain ⟨a', b', ha', hb', hac', hbc', hv, hgab⟩ := hg
  refine ⟨a * a', b * b', mul_ne_zero ha ha', mul_ne_zero hb hb', coeff_mul_nonneg hac hac',
    coeff_mul_nonneg hbc hbc', (map_mul ρ b b').symm ▸ hu.mul hv, ?_⟩
  rw [map_mul, map_mul, ← hfab, ← hgab]
  ring

theorem isPositiveFraction_of_mul_eq_one {f g : K} (hf : IsPositiveFraction ρ f)
    (hfg : f * g = 1) : IsPositiveFraction ρ g := by
  obtain ⟨a, b, ha, hb, hac, hbc, hu, hfab⟩ := hf
  refine ⟨b, a, hb, ha, hbc, hac, hfab ▸ (IsUnit.of_mul_eq_one g hfg).mul hu, ?_⟩
  rw [← hfab, ← mul_assoc, mul_comm g f, hfg, one_mul]

theorem exists_nat_mul_eq {q : ℚ} (hq : 0 ≤ q) {N : ℕ} (hN : q.den ∣ N) :
    ∃ k : ℕ, (N : ℚ) * q = k := by
  obtain ⟨c, rfl⟩ := hN
  refine ⟨c * q.num.toNat, ?_⟩
  have h1 : ((q.num.toNat : ℕ) : ℚ) = (q.num : ℚ) := by
    exact_mod_cast Int.toNat_of_nonneg (Rat.num_nonneg.mpr hq)
  rw [Nat.cast_mul, Nat.cast_mul, h1, ← Rat.mul_den_eq_num]
  ring

theorem isPositiveFraction_iff_exists_nat (f : K) :
    IsPositiveFraction ρ f ↔ ∃ a b : 𝕃 n, a ≠ 0 ∧ b ≠ 0 ∧ (∀ m, ∃ k : ℕ, a.coeff m = k) ∧
      (∀ m, ∃ k : ℕ, b.coeff m = k) ∧ IsUnit (ρ b) ∧ f * ρ b = ρ a := by
  classical
  constructor
  · rintro ⟨a, b, ha, hb, hac, hbc, hu, h⟩
    set N : ℕ := (∏ m ∈ a.coeff.support, (a.coeff m).den) *
      ∏ m ∈ b.coeff.support, (b.coeff m).den with hNdef
    have hN : N ≠ 0 := mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun m _ => Rat.den_ne_zero _)
      (Finset.prod_ne_zero_iff.mpr fun m _ => Rat.den_ne_zero _)
    have key : ∀ c : 𝕃 n, (∀ m, 0 ≤ c.coeff m) →
        (∀ m ∈ c.coeff.support, (c.coeff m).den ∣ N) → ∀ m, ∃ k : ℕ, (N • c).coeff m = k := by
      intro c hc hden m
      rw [AddMonoidAlgebra.coeff_smul_apply, nsmul_eq_mul]
      by_cases hm : m ∈ c.coeff.support
      · exact exists_nat_mul_eq (hc m) (hden m hm)
      · rw [Finsupp.notMem_support_iff.mp hm, mul_zero]
        exact ⟨0, Nat.cast_zero.symm⟩
    have hne : ∀ c : 𝕃 n, c ≠ 0 → N • c ≠ 0 := fun c hc => by
      rw [← Nat.cast_smul_eq_nsmul ℚ]
      exact smul_ne_zero (Nat.cast_ne_zero.mpr hN) hc
    refine ⟨N • a, N • b, hne a ha, hne b hb, key a hac fun m hm => ?_,
      key b hbc fun m hm => ?_, ?_, ?_⟩
    · exact Dvd.dvd.mul_right (Finset.dvd_prod_of_mem _ hm) _
    · exact Dvd.dvd.mul_left (Finset.dvd_prod_of_mem _ hm) _
    · rw [← Nat.cast_smul_eq_nsmul ℚ, ← algebraMap_smul (𝕃 n), smul_eq_mul, map_mul]
      exact (((Nat.cast_ne_zero.mpr hN).isUnit.map (algebraMap ℚ (𝕃 n))).map ρ).mul hu
    · rw [map_nsmul, map_nsmul, mul_smul_comm, h]
  · rintro ⟨a, b, ha, hb, hac, hbc, h⟩
    refine ⟨a, b, ha, hb, fun m => ?_, fun m => ?_, h⟩
    · obtain ⟨k, hk⟩ := hac m
      rw [hk]
      exact Nat.cast_nonneg k
    · obtain ⟨k, hk⟩ := hbc m
      rw [hk]
      exact Nat.cast_nonneg k

end Fraction

section Atlas

variable {X : Scheme.{0}} [IrreducibleSpace X] {n : ℕ}

theorem isPositiveFraction_coordinates_single (A : PositiveAtlas X n) (α β)
    (m : Fin n →₀ ℤ) :
    IsPositiveFraction (A.chart α).coordinates
      ((A.chart β).coordinates (AddMonoidAlgebra.single m 1)) := by
  have hinv : ∀ j : Fin n, IsPositiveFraction (A.chart α).coordinates
      ((A.chart β).coordinates (AddMonoidAlgebra.single (Finsupp.single j (-1)) 1)) := fun j =>
    isPositiveFraction_of_mul_eq_one _ (A.isPositiveFraction_coordinates α β j) (by
      rw [← map_mul, ← single_add_one, ← Finsupp.single_add, add_neg_cancel, Finsupp.single_zero,
        ← AddMonoidAlgebra.one_def, map_one])
  have hj : ∀ (j : Fin n) (k : ℤ), IsPositiveFraction (A.chart α).coordinates
      ((A.chart β).coordinates (AddMonoidAlgebra.single (Finsupp.single j k) 1)) := by
    intro j k
    induction k using Int.induction_on with
    | zero =>
      rw [Finsupp.single_zero, ← AddMonoidAlgebra.one_def, map_one]
      exact isPositiveFraction_one _
    | succ k ih =>
      rw [Finsupp.single_add, single_add_one, map_mul]
      exact isPositiveFraction_mul _ ih (A.isPositiveFraction_coordinates α β j)
    | pred k ih =>
      rw [sub_eq_add_neg, Finsupp.single_add, single_add_one, map_mul]
      exact isPositiveFraction_mul _ ih (hinv j)
  induction m using Finsupp.induction with
  | zero =>
    rw [← AddMonoidAlgebra.one_def, map_one]
    exact isPositiveFraction_one _
  | single_add j k m _ _ ih =>
    rw [single_add_one, map_mul]
    exact isPositiveFraction_mul _ (hj j k) ih

theorem ord_eq_zero_of_mem_basicOpen {g : 𝕃 n} {z : standardTorus n}
    (hz : z ∈ (standardTorus n).basicOpen ((Scheme.ΓSpecIso _).inv.hom g)) :
    Scheme.ord (algebraMap (𝕃 n) (standardTorus n).functionField g) z = 0 := by
  have : Nonempty ((standardTorus n).basicOpen ((Scheme.ΓSpecIso _).inv.hom g)) := ⟨⟨z, hz⟩⟩
  have hu : IsUnit ((standardTorus n).presheaf.map
      ((standardTorus n).basicOpen_le ((Scheme.ΓSpecIso _).inv.hom g)).hom.op
      ((Scheme.ΓSpecIso _).inv.hom g)) :=
    (standardTorus n).toRingedSpace.isUnit_res_basicOpen _
  have h := Scheme.ord_of_isUnit hu hz
  convert h using 2
  rw [Scheme.germToFunctionField, TopCat.Presheaf.germ_res_apply]
  rfl

end Atlas

end PositiveAtlasFurtherChecks3
