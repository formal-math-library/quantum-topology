import Canon.CategoryTheory.Monoidal.AlgebraObject.Braided
import Canon.RingTheory.FormalGroup.FormalAModule.Height
import Canon.RingTheory.FormalGroup.FormalAModule.LazardRing
import Canon.RingTheory.FormalGroup.Logarithm.Sanity
import Mathlib.Algebra.Field.ZMod
import Mathlib.RingTheory.MvPolynomial.Homogeneous

noncomputable section

open MvPolynomial FormalAModule

namespace FormalAModule.LazardRingSanity

/-- The Jacobian homomorphism sends the identity endomorphism to the identity matrix.
Catalogue: ht-def-jacobian-homomorphism-of-a-formal-group-law. -/
theorem jacobian_id {B : Type*} [CommRing B] {m : ℕ} (F : MvFormalGroup B m) :
    (MvFormalGroup.Hom.id F).jacobian = 1 := by
  ext i j
  by_cases h : i = j
  · subst h; simp [MvFormalGroup.Hom.jacobian, MvFormalGroup.Hom.id, MvPowerSeries.coeff_X]
  · simp only [MvFormalGroup.Hom.jacobian, MvFormalGroup.Hom.id, Matrix.of_apply,
      MvPowerSeries.coeff_X, Matrix.one_apply_ne h]
    exact if_neg fun e ↦ h (Finsupp.single_left_injective one_ne_zero e).symm

section Jacobian

open MvPowerSeries

variable {A : Type*} [CommRing A]

lemma coeff_single_mul_eq_zero {σ : Type*} {x y : MvPowerSeries σ A} (hx : x.constantCoeff = 0)
    (hy : y.constantCoeff = 0) (j : σ) : coeff (Finsupp.single j 1) (x * y) = 0 := by
  classical
  rw [MvPowerSeries.coeff_mul, Finsupp.antidiagonal_single, Finset.sum_map]
  refine Finset.sum_eq_zero fun p hp ↦ ?_
  rw [Finset.mem_antidiagonal] at hp
  rcases Nat.eq_zero_or_pos p.1 with h | h
  · simp [h, hx]
  · have : p.2 = 0 := by omega
    simp [this, hy]

lemma coeff_single_prod_eq_zero {σ τ : Type*} {a : σ → MvPowerSeries τ A}
    (ha : ∀ s, (a s).constantCoeff = 0) (d : σ →₀ ℕ) (hd : ∀ i, d ≠ Finsupp.single i 1)
    (j : τ) : coeff (Finsupp.single j 1) (d.prod fun s e ↦ a s ^ e) = 0 := by
  classical
  rcases eq_or_ne d 0 with rfl | h0
  · rw [Finsupp.prod_zero_index, MvPowerSeries.coeff_one, if_neg]
    exact Finsupp.single_ne_zero.2 one_ne_zero
  obtain ⟨s, hs⟩ := Finsupp.ne_iff.1 h0
  have hle : Finsupp.single s 1 ≤ d := Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 hs)
  have hd' : d - Finsupp.single s 1 ≠ 0 := fun h ↦
    hd s (le_antisymm (tsub_eq_zero_iff_le.1 h) hle)
  rw [← add_tsub_cancel_of_le hle, Finsupp.prod_add_index' (fun _ ↦ pow_zero _)
    (fun _ _ _ ↦ pow_add _ _ _), Finsupp.prod_single_index (by simp), pow_one]
  refine coeff_single_mul_eq_zero (ha s) ?_ j
  obtain ⟨t, ht⟩ := Finsupp.ne_iff.1 hd'
  rw [Finsupp.prod, map_prod]
  exact Finset.prod_eq_zero (Finsupp.mem_support_iff.2 ht) (by rw [map_pow, ha, zero_pow ht])

lemma coeff_single_subst {σ τ : Type*} [Fintype σ] {a : σ → MvPowerSeries τ A}
    (ha : ∀ s, (a s).constantCoeff = 0) (f : MvPowerSeries σ A) (j : τ) :
    coeff (Finsupp.single j 1) (f.subst a) =
      ∑ i, coeff (Finsupp.single i 1) f * coeff (Finsupp.single j 1) (a i) := by
  classical
  rw [coeff_subst (hasSubst_of_constantCoeff_zero ha),
    finsum_eq_sum_of_support_subset (s := Finset.univ.image fun i ↦ Finsupp.single i 1),
    Finset.sum_image fun _ _ _ _ h ↦ Finsupp.single_left_injective one_ne_zero h]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [smul_eq_mul]
    rw [Finsupp.prod_single_index (by simp), pow_one]
  · intro d hd
    by_contra h
    simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range, not_exists] at h
    exact hd (by
      simp only [coeff_single_prod_eq_zero ha d (fun i e ↦ h i e.symm) j, smul_zero])

/-- The Jacobian is contravariant in composition: `J(β ∘ α) = J(β) J(α)`.
Catalogue: ht-def-jacobian-homomorphism-of-a-formal-group-law. -/
theorem jacobian_comp {l m n : ℕ} {F : MvFormalGroup A l} {G : MvFormalGroup A m}
    {H : MvFormalGroup A n} (α : MvFormalGroup.Hom F G) (β : MvFormalGroup.Hom G H) :
    (α.comp β).jacobian = β.jacobian * α.jacobian := by
  ext k j
  simp only [MvFormalGroup.Hom.jacobian, MvFormalGroup.Hom.comp, Matrix.of_apply, Matrix.mul_apply]
  exact coeff_single_subst α.constantCoeff_eq_zero _ j

end Jacobian

/-- In the additive formal `A`-module `ρ(0) = 0` and `ρ(1) = X`.
Catalogue: ht-def-additive-formal-a-module. -/
theorem additive_smul_zero_one (A B : Type*) [CommRing A] [CommRing B] [Algebra A B] :
    (additive A B).smul 0 = 0 ∧ (additive A B).smul 1 = PowerSeries.X := by
  simp [additive]

/-- The additive formal `A`-module has law `𝔾_a` and linear `ρ(a)`: no `X²` term.
Catalogue: ht-def-additive-formal-a-module. -/
theorem additive_law_coeff_two (A B : Type*) [CommRing A] [CommRing B] [Algebra A B] :
    (additive A B).law.toFormalGroup = FormalGroup.𝔾ₐ ∧
      ∀ a, PowerSeries.coeff 2 ((additive A B).smul a) = 0 :=
  ⟨rfl, fun a ↦ by simp [additive, PowerSeries.coeff_X]⟩

section ArtinHasse

variable {A : Type*} [CommRing A] (p : ℕ) [Fact p.Prime] [CharP A p]

/-- `y_1(a) = T_1(a^p - a)`.
Catalogue: ht-con-artin-hasse-like-power-series-a-t-x-giving-nontrivial-formal. -/
theorem artinHasseCoeff_one (a : A) :
    artinHasseCoeff p a 1 = X ⟨1, Nat.one_pos⟩ * (C a ^ p - C a) := by
  simp [artinHasseCoeff]
  ring

/-- If `a^p = a` (e.g. `a` in the prime field) then `y_n(a) = 0` for all `n ≥ 1`.
Catalogue: ht-con-artin-hasse-like-power-series-a-t-x-giving-nontrivial-formal. -/
theorem artinHasseCoeff_succ_eq_zero {a : A} (ha : a ^ p = a) (n : ℕ) :
    artinHasseCoeff p a (n + 1) = 0 := by
  have hpow : ∀ k, a ^ p ^ k = a := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, pow_mul, ih, ha]
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rw [artinHasseCoeff, Fin.sum_univ_castSucc]
    have h (i : Fin n) : X ⟨(Fin.castSucc i : ℕ) + 1, Nat.succ_pos _⟩ *
        artinHasseCoeff p a (n - (Fin.castSucc i : ℕ)) ^ p ^ ((Fin.castSucc i : ℕ) + 1) =
          (0 : MvPolynomial ℕ+ A) := by
      have hi : n - (i : ℕ) = (n - i - 1) + 1 := by omega
      rw [Fin.val_castSucc, hi, ih _ (by omega),
        zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero), mul_zero]
    simp only [h, Finset.sum_const_zero, zero_add, Fin.val_last, Nat.sub_self]
    rw [artinHasseCoeff, ← map_pow, hpow, sub_self]

/-- If `a^p = a` then `ρ(a, T)(X) = aX`: on the prime field the structure is the additive one.
Catalogue: ht-con-artin-hasse-like-power-series-a-t-x-giving-nontrivial-formal. -/
theorem artinHasseSeries_eq_of_pow_eq {a : A} (ha : a ^ p = a) :
    artinHasseSeries p a = ((C a : MvPolynomial ℕ+ A) • PowerSeries.X) := by
  ext k
  simp only [artinHasseSeries, PowerSeries.coeff_mk, PowerSeries.coeff_smul, PowerSeries.coeff_X,
    smul_eq_mul]
  by_cases hk : k = 1
  · subst hk; simp [Nat.log_one_right, artinHasseCoeff]
  · rw [if_neg hk, mul_zero]
    split_ifs with h
    · rcases Nat.eq_zero_or_pos (Nat.log p k) with h0 | h0
      · exact absurd (by rw [← h, h0, pow_zero]) hk
      · obtain ⟨m, hm⟩ : ∃ m, Nat.log p k = m + 1 := ⟨Nat.log p k - 1, by omega⟩
        rw [hm, artinHasseCoeff_succ_eq_zero p ha m]
    · rfl

/-- Non-instance: `ρ(a, T)(X)` has no `X³` term for `p = 2` (only `X^{p^n}` occur).
Catalogue: ht-con-artin-hasse-like-power-series-a-t-x-giving-nontrivial-formal. -/
theorem coeff_three_artinHasseSeries_two (a : ZMod 2) :
    PowerSeries.coeff 3 (artinHasseSeries 2 a) = 0 := by
  have : Nat.log 2 3 = 1 := Nat.log_eq_of_pow_le_of_lt_pow (by norm_num) (by norm_num)
  simp [artinHasseSeries, this]

end ArtinHasse

/-- Degenerate: `D⁰ = D¹ = 0` in any graded algebra (no factors of degree in `(0, n)`).
Catalogue: ht-def-decomposables-submodule-of-la. -/
theorem decomposables_zero_one {A L : Type*} [CommRing A] [CommRing L] [Algebra A L]
    (𝒜 : ℕ → Submodule A L) :
    GradedAlgebra.decomposables 𝒜 0 = ⊥ ∧ GradedAlgebra.decomposables 𝒜 1 = ⊥ := by
  constructor <;>
  · refine Submodule.span_eq_bot.2 fun z ⟨i, j, hi, hj, hij, _⟩ ↦ ?_
    exact absurd hij (by omega)

/-- In `A[x]` graded by degree, `x²` is decomposable in degree `2`.
Catalogue: ht-def-decomposables-submodule-of-la. -/
theorem X_mul_X_mem_decomposables (A : Type*) [CommRing A] :
    (⟨X 0 * X 0, (isHomogeneous_X A 0).mul (isHomogeneous_X A 0)⟩ :
      homogeneousSubmodule (Fin 1) A 2) ∈
        GradedAlgebra.decomposables (homogeneousSubmodule (Fin 1) A) 2 :=
  Submodule.subset_span ⟨1, 1, by norm_num, by norm_num, rfl, X 0, isHomogeneous_X A 0, X 0,
    isHomogeneous_X A 0, rfl⟩

/-- Non-instance: the generator `x` of `A[x]` (`A ≠ 0`) is not decomposable in degree `1`.
Catalogue: ht-def-decomposables-submodule-of-la. -/
theorem X_not_mem_decomposables_one (A : Type*) [CommRing A] [Nontrivial A] :
    (⟨X 0, isHomogeneous_X A 0⟩ : homogeneousSubmodule (Fin 1) A 1) ∉
      GradedAlgebra.decomposables (homogeneousSubmodule (Fin 1) A) 1 := by
  rw [(decomposables_zero_one _).2, Submodule.mem_bot]
  intro h
  exact X_ne_zero (0 : Fin 1) (congrArg Subtype.val h)

open DirectSum in
/-- Agreement: for a graded algebra, `GradedAlgebra.decomposables 𝒜 n`, pushed into `L`, is the
`GradedRing.decomposablesIn 𝒜 n` (`Canon.CategoryTheory.Monoidal.AlgebraObject.Braided`).
Catalogue: ht-def-decomposables-submodule-of-la. -/
theorem decomposables_eq_decomposablesIn {A L : Type*} [CommRing A] [CommRing L] [Algebra A L]
    (𝒜 : ℕ → Submodule A L) [GradedAlgebra 𝒜] (n : ℕ) :
    (GradedAlgebra.decomposables 𝒜 n).map (𝒜 n).subtype = GradedRing.decomposablesIn 𝒜 n := by
  classical
  apply le_antisymm
  · rw [GradedAlgebra.decomposables, Submodule.map_span_le]
    rintro z ⟨i, j, hi, hj, hij, x, hx, y, hy, hz⟩
    exact ⟨Submodule.subset_span ⟨x, HomogeneousIdeal.mem_irrelevant_of_mem 𝒜 (by omega) hx,
      y, HomogeneousIdeal.mem_irrelevant_of_mem 𝒜 (by omega) hy, hz.symm⟩, z.2⟩
  · rintro z ⟨hz, hzn⟩
    have key : ∀ w ∈ GradedRing.decomposables 𝒜, ((decompose 𝒜 w n : 𝒜 n) : L) ∈
        (GradedAlgebra.decomposables 𝒜 n).map (𝒜 n).subtype := by
      intro w hw
      induction hw using Submodule.span_induction with
      | mem w hw =>
        obtain ⟨a, ha, b, hb, rfl⟩ := hw
        rw [decompose_mul, coe_mul_apply_eq_sum_antidiagonal]
        refine Submodule.sum_mem _ fun ij hij ↦ ?_
        rw [Finset.mem_antidiagonal] at hij
        rcases Nat.eq_zero_or_pos ij.1 with h1 | h1
        · rw [h1, show (decompose 𝒜 a 0 : L) = 0 from ha, zero_mul]; exact zero_mem _
        rcases Nat.eq_zero_or_pos ij.2 with h2 | h2
        · rw [h2, show (decompose 𝒜 b 0 : L) = 0 from hb, mul_zero]; exact zero_mem _
        exact ⟨⟨_, hij ▸ SetLike.mul_mem_graded (decompose 𝒜 a ij.1).2
            (decompose 𝒜 b ij.2).2⟩, Submodule.subset_span ⟨ij.1, ij.2, by omega, by omega, hij,
            _, (decompose 𝒜 a ij.1).2, _, (decompose 𝒜 b ij.2).2, rfl⟩, rfl⟩
      | zero => simp
      | add x y _ _ hx hy =>
        rw [decompose_add, DirectSum.add_apply, Submodule.coe_add]; exact add_mem hx hy
      | smul r x _ hx =>
        rw [decompose_smul, DirectSum.smul_apply, Submodule.coe_smul]
        exact Submodule.smul_mem _ r hx
    simpa [decompose_of_mem_same 𝒜 hzn] using key z hz

section Log

variable {R : Type*} [CommRing R]

/-- `f` intertwines `f⁻¹(g(f(X)))` with `g`: `f(ρ(X)) = g(f(X))`.
Catalogue: ht-con-explicit-universal-formal-a-module-for-a-a-field-of-characte. -/
theorem subst_logConj {f g : PowerSeries R} (h0 : f.constantCoeff = 0)
    (hu : IsUnit (PowerSeries.coeff 1 f)) (hg : g.constantCoeff = 0) :
    f.subst (f.logConj g) = g.subst f := by
  have hs : PowerSeries.HasSubst (g.subst f) :=
    PowerSeries.HasSubst.of_constantCoeff_zero' (PowerSeries.constantCoeff_subst_eq_zero h0 g hg)
  rw [PowerSeries.logConj, dif_pos hu,
    ← PowerSeries.subst_comp_subst_apply (PowerSeries.HasSubst.substInvOfIsUnit f hu) hs,
    PowerSeries.subst_substInvOfIsUnit_right f h0 hu, PowerSeries.subst_X hs]

/-- `ρ(1) = f⁻¹(f(X)) = X`.
Catalogue: ht-con-explicit-universal-formal-a-module-for-a-a-field-of-characte. -/
theorem logConj_X {f : PowerSeries R} (h0 : f.constantCoeff = 0)
    (hu : IsUnit (PowerSeries.coeff 1 f)) : f.logConj PowerSeries.X = PowerSeries.X := by
  rw [PowerSeries.logConj, dif_pos hu,
    PowerSeries.subst_X (PowerSeries.HasSubst.of_constantCoeff_zero' h0),
    PowerSeries.subst_substInvOfIsUnit_left f h0 hu]

end Log

section Generic

variable (A : Type*) [CommRing A]

/-- The generic logarithm is `X + z_2X² + ⋯`: no constant term, linear coefficient `1`, `z_2`.
Catalogue: ht-con-explicit-universal-formal-a-module-for-a-a-field-of-characte. -/
theorem coeff_genericLog :
    PowerSeries.coeff 0 (genericLog A) = 0 ∧ PowerSeries.coeff 1 (genericLog A) = 1 ∧
      PowerSeries.coeff 2 (genericLog A) = X ⟨2, le_rfl⟩ := by
  simp [genericLog]

lemma genericLog_h0 : (genericLog A).constantCoeff = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]; exact (coeff_genericLog A).1

lemma genericLog_hu : IsUnit (PowerSeries.coeff 1 (genericLog A)) := by
  rw [(coeff_genericLog A).2.1]; exact isUnit_one

end Generic

/-- Char `0`: the generic logarithm carries `F^u_A` to `𝔾_a`.
Catalogue: ht-con-explicit-universal-formal-a-module-for-a-a-field-of-characte. -/
theorem universalCharZero_law (A : Type*) [Field A] [CharZero A] :
    (genericLog A).subst (universalCharZero A).1.toFormalGroup.toPowerSeries =
      (genericLog A).subst (MvPowerSeries.X 0 : MvPowerSeries (Fin 2) _) +
        (genericLog A).subst (MvPowerSeries.X 1 : MvPowerSeries (Fin 2) _) :=
  (FormalGroup.Sanity.isLogarithm_ofLogarithm _ (genericLog_h0 A) (coeff_genericLog A).2.1).2.2

/-- Char `0`: `f(ρ(a)(X)) = a f(X)`.
Catalogue: ht-con-explicit-universal-formal-a-module-for-a-a-field-of-characte. -/
theorem universalCharZero_smul (A : Type*) [Field A] [CharZero A] (a : A) :
    (genericLog A).subst ((universalCharZero A).2 a) = a • genericLog A := by
  simp only [universalCharZero]
  rw [subst_logConj (genericLog_h0 A) (genericLog_hu A) (by simp),
    PowerSeries.subst_smul (PowerSeries.HasSubst.of_constantCoeff_zero' (genericLog_h0 A)),
    PowerSeries.subst_X (PowerSeries.HasSubst.of_constantCoeff_zero' (genericLog_h0 A))]

/-- Infinite residue field: the generic logarithm carries `F` to `𝔾_a`.
Catalogue: ht-con-universal-formal-a-module-for-a-discrete-valuation-ring-with. -/
theorem universalInfiniteResidue_law (A : Type*) [CommRing A] [IsDomain A]
    [IsDiscreteValuationRing A] [Infinite (IsLocalRing.ResidueField A)] :
    (genericLog A).subst (universalInfiniteResidue A).1.toFormalGroup.toPowerSeries =
      (genericLog A).subst (MvPowerSeries.X 0 : MvPowerSeries (Fin 2) _) +
        (genericLog A).subst (MvPowerSeries.X 1 : MvPowerSeries (Fin 2) _) :=
  (FormalGroup.Sanity.isLogarithm_ofLogarithm _ (genericLog_h0 A) (coeff_genericLog A).2.1).2.2

/-- Infinite residue field: `f(ρ_F(a)(X)) = a f(X)`.
Catalogue: ht-con-universal-formal-a-module-for-a-discrete-valuation-ring-with. -/
theorem universalInfiniteResidue_smul (A : Type*) [CommRing A] [IsDomain A]
    [IsDiscreteValuationRing A] [Infinite (IsLocalRing.ResidueField A)] (a : A) :
    (genericLog A).subst ((universalInfiniteResidue A).2 a) = a • genericLog A := by
  simp only [universalInfiniteResidue]
  rw [subst_logConj (genericLog_h0 A) (genericLog_hu A) (by simp),
    PowerSeries.subst_smul (PowerSeries.HasSubst.of_constantCoeff_zero' (genericLog_h0 A)),
    PowerSeries.subst_X (PowerSeries.HasSubst.of_constantCoeff_zero' (genericLog_h0 A))]

/-- Infinite residue field, degenerate case: `ρ_F(1) = f⁻¹(f(X)) = X`.
Catalogue: ht-con-universal-formal-a-module-for-a-discrete-valuation-ring-with. -/
theorem universalInfiniteResidue_one (A : Type*) [CommRing A] [IsDomain A]
    [IsDiscreteValuationRing A] [Infinite (IsLocalRing.ResidueField A)] :
    (universalInfiniteResidue A).2 1 = PowerSeries.X := by
  simp only [universalInfiniteResidue, one_smul]
  exact logConj_X (genericLog_h0 A) (genericLog_hu A)

section CharP

variable (A : Type*) [Field A] (p : ℕ) [Fact p.Prime] [CharP A p]

omit [Fact p.Prime] [CharP A p] in
lemma charPLog_h0 : (charPLog A p).constantCoeff = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, charPLog, PowerSeries.coeff_mk]; simp

omit [Fact p.Prime] [CharP A p] in
lemma charPLog_hu : IsUnit (PowerSeries.coeff 1 (charPLog A p)) := by
  rw [charPLog, PowerSeries.coeff_mk]; simp

/-- Char `p`: `f` carries `F = f⁻¹(f(X) + f(Y))` to `𝔾_a`, and `f` has no `X^p` term.
Catalogue: ht-con-universal-formal-a-module-for-a-a-field-of-characteristic-p. -/
theorem universalCharP_law :
    (charPLog A p).subst (universalCharP A p).1.toFormalGroup.toPowerSeries =
        (charPLog A p).subst (MvPowerSeries.X 0 : MvPowerSeries (Fin 2) _) +
          (charPLog A p).subst (MvPowerSeries.X 1 : MvPowerSeries (Fin 2) _) ∧
      PowerSeries.coeff p (charPLog A p) = 0 :=
  ⟨(FormalGroup.Sanity.isLogarithm_ofLogarithm _ (charPLog_h0 A p)
    (by rw [charPLog, PowerSeries.coeff_mk]; simp)).2.2, by
    rw [charPLog, PowerSeries.coeff_mk, dif_neg (fun h ↦ h.2.2 1 (pow_one p)),
      if_neg (Fact.out : p.Prime).one_lt.ne']⟩

/-- Char `p`: `f(ρ(a)(X)) = (ψ_*ρ(a, T))(f(X))`.
Catalogue: ht-con-universal-formal-a-module-for-a-a-field-of-characteristic-p. -/
theorem universalCharP_smul (a : A) :
    (charPLog A p).subst ((universalCharP A p).2 a) =
      ((artinHasseSeries p a).map (charPPsi A p).toRingHom).subst (charPLog A p) := by
  simp only [universalCharP]
  refine subst_logConj (charPLog_h0 A p) (charPLog_hu A p) ?_
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map, artinHasseSeries,
    PowerSeries.coeff_mk, Nat.log_zero_right, pow_zero, if_neg one_ne_zero, map_zero]

/-- Char `p`: `ρ(1) = X`.
Catalogue: ht-con-universal-formal-a-module-for-a-a-field-of-characteristic-p. -/
theorem universalCharP_one : (universalCharP A p).2 1 = PowerSeries.X := by
  simp only [universalCharP]
  rw [artinHasseSeries_eq_of_pow_eq p (one_pow p), map_one, one_smul, PowerSeries.map_X]
  exact logConj_X (charPLog_h0 A p) (charPLog_hu A p)

omit [Fact p.Prime] [CharP A p] in
/-- `ψ(T_1) = z_p` when `p` is not a power of `q = #A` (e.g. `A` infinite).
Catalogue: ht-con-universal-formal-a-module-for-a-a-field-of-characteristic-p. -/
theorem charPPsi_X_one [Fact p.Prime] (h : ∀ k, Nat.card A ^ k ≠ p) :
    charPPsi A p (X 1) = X ⟨p, (Fact.out : p.Prime).two_le, h⟩ := by
  rw [charPPsi, aeval_X, PNat.one_coe, pow_one,
    dif_pos ⟨(Fact.out : p.Prime).two_le, h⟩]

end CharP

/-- Degenerate: over the prime field `A = 𝔽_p` (`q = p`) `ψ` kills every `T_i`.
Catalogue: ht-con-universal-formal-a-module-for-a-a-field-of-characteristic-p. -/
theorem charPPsi_zmod (p : ℕ) [Fact p.Prime] (i : ℕ+) : charPPsi (ZMod p) p (X i) = 0 := by
  rw [charPPsi, aeval_X, dif_neg]
  rintro ⟨-, h⟩
  exact h i (by rw [Nat.card_zmod])

section FunctionalEquation

variable {R L : Type*} [CommRing R] [CommRing L] [Algebra R L] (σ : L →+* L) {q : ℕ} (hq : 1 < q)
  (s : ℕ+ → L) (g : PowerSeries R)

/-- `d_1 = b_1` (no `q^i` divides `1`). -/
lemma go_one : PowerSeries.functionalEquationSeries.go σ q s g hq 1 =
    algebraMap R L (PowerSeries.coeff 1 g) := by
  rw [PowerSeries.functionalEquationSeries.go]
  simp [Nat.dvd_one, hq.ne']

/-- `d_q = b_q + s_1 σ(d_1)`. -/
lemma go_self : PowerSeries.functionalEquationSeries.go σ q s g hq q =
    algebraMap R L (PowerSeries.coeff q g) +
      s 1 * σ (PowerSeries.functionalEquationSeries.go σ q s g hq 1) := by
  obtain ⟨n, rfl⟩ : ∃ n, q = n + 1 := ⟨q - 1, by omega⟩
  rw [PowerSeries.functionalEquationSeries.go, Finset.sum_eq_single 0]
  · simp [Nat.div_self (Nat.succ_pos n)]
    rfl
  · intro i _ hi
    rw [if_neg]
    intro hdvd
    have h2 : (n + 1) ^ 2 ≤ (n + 1) ^ (i + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    have h3 := Nat.le_of_dvd (by omega) hdvd
    nlinarith
  · intro h; simp at h

end FunctionalEquation

section DVR

attribute [local instance] MvPolynomial.algebraMvPolynomial

variable (A K : Type*) [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [Finite (IsLocalRing.ResidueField A)] [Field K] [Algebra A K] [IsFractionRing A K] (π : A)

omit [IsFractionRing A K] in
/-- `c_0 = 0` and `c_1 = 1`: `f^S_A ≡ X` modulo degree `2`.
Catalogue: ht-con-universal-formal-a-module-for-a-discrete-valuation-ring-with-2. -/
theorem coeff_dvrLog_zero_one :
    PowerSeries.coeff 0 (dvrLog A K π) = 0 ∧ PowerSeries.coeff 1 (dvrLog A K π) = 1 := by
  have hq : 1 < Nat.card (IsLocalRing.ResidueField A) := Finite.one_lt_card
  simp only [dvrLog, PowerSeries.functionalEquationSeries, PowerSeries.coeff_mk]
  refine ⟨by rw [PowerSeries.functionalEquationSeries.go], ?_⟩
  rw [PowerSeries.functionalEquationSeries.go]
  simp [dvrSeed, Nat.dvd_one, hq.ne']

omit [IsFractionRing A K] in
/-- `c_q = π⁻¹ S_q`: the `S_q X^q` term is removed and replaced by `π⁻¹ S_q σ_* f(X^q)`.
Catalogue: ht-con-universal-formal-a-module-for-a-discrete-valuation-ring-with-2. -/
theorem coeff_dvrLog_card :
    PowerSeries.coeff (Nat.card (IsLocalRing.ResidueField A)) (dvrLog A K π) =
      C (algebraMap A K π)⁻¹ * X ⟨Nat.card (IsLocalRing.ResidueField A), Finite.one_lt_card⟩ := by
  have hq : 1 < Nat.card (IsLocalRing.ResidueField A) := Finite.one_lt_card
  have hlog : Nat.log (Nat.card (IsLocalRing.ResidueField A))
      (Nat.card (IsLocalRing.ResidueField A)) = 1 := by simpa using Nat.log_pow hq 1
  simp only [dvrLog, PowerSeries.functionalEquationSeries, PowerSeries.coeff_mk]
  rw [go_self, go_one]
  simp [dvrSeed, hq.ne', hlog]

/-- DVR, finite residue field: `f^S_A` carries `F^S_A` to `𝔾_a` (with `c = π⁻¹`).
Catalogue: ht-con-universal-formal-a-module-for-a-discrete-valuation-ring-with-2. -/
theorem universalDVR_law :
    (dvrLog A K π).subst (universalDVR A K π).1.toFormalGroup.toPowerSeries =
      (dvrLog A K π).subst (MvPowerSeries.X 0 : MvPowerSeries (Fin 2) _) +
        (dvrLog A K π).subst (MvPowerSeries.X 1 : MvPowerSeries (Fin 2) _) :=
  (FormalGroup.Sanity.isLogarithm_ofLogarithm _
    (by rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]; exact (coeff_dvrLog_zero_one A K π).1)
    (coeff_dvrLog_zero_one A K π).2).2.2

/-- DVR, finite residue field: `ρ^S_A(1) = X`.
Catalogue: ht-con-universal-formal-a-module-for-a-discrete-valuation-ring-with-2. -/
theorem universalDVR_one : (universalDVR A K π).2 1 = PowerSeries.X := by
  have h := coeff_dvrLog_zero_one A K π
  simp only [universalDVR, map_one, one_smul]
  exact logConj_X (by rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]; exact h.1)
    (by rw [h.2]; exact isUnit_one)

end DVR

end FormalAModule.LazardRingSanity
