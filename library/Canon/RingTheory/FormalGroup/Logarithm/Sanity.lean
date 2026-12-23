import Canon.RingTheory.FormalGroup.Logarithm
import Mathlib.Algebra.Module.LocalizedModule.Basic
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Nat.Factorization.PrimePow
import Mathlib.Data.Nat.Factors
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.Tactic.NormNum.Prime

noncomputable section

namespace FormalGroup.Sanity

open FormalGroup MvPowerSeries
open scoped TensorProduct

/-- `ℤ` is a characteristic zero (torsion-free) ring and `ℤ/n` for `n ≥ 2` is not.
Catalogue: ht-def-characteristic-zero-ring-torsion-free-ring. -/
theorem isAddTorsionFree_int_not_zmod (n : ℕ) (hn : 2 ≤ n) :
    IsAddTorsionFree ℤ ∧ ¬ IsAddTorsionFree (ZMod n) := by
  refine ⟨inferInstance, fun h ↦ ?_⟩
  have h1 : (1 : ZMod n) = 0 :=
    h.nsmul_right_injective (n := n) (by omega) (by simp [nsmul_eq_mul])
  have : Fact (1 < n) := ⟨by omega⟩
  exact one_ne_zero h1

/-- Characterisation: `A` is torsion-free iff `A → ℚ ⊗[ℤ] A` is injective (the source's definition
of a characteristic zero ring), since `ℚ ⊗[ℤ] A` is the localisation of `A` at the nonzero integers.
Catalogue: ht-def-characteristic-zero-ring-torsion-free-ring. -/
theorem isAddTorsionFree_iff_injective_includeRight (A : Type*) [CommRing A] :
    IsAddTorsionFree A ↔
      Function.Injective (Algebra.TensorProduct.includeRight : A →ₐ[ℤ] ℚ ⊗[ℤ] A) := by
  have hL : IsLocalizedModule (nonZeroDivisors ℤ) (TensorProduct.mk ℤ ℚ A 1) :=
    (isLocalizedModule_iff_isBaseChange (nonZeroDivisors ℤ) ℚ _).mpr
      (TensorProduct.isBaseChange ℤ A ℚ)
  have he (a b : A) : (Algebra.TensorProduct.includeRight : A →ₐ[ℤ] ℚ ⊗[ℤ] A) a =
      Algebra.TensorProduct.includeRight b ↔ ∃ c : nonZeroDivisors ℤ, c • a = c • b :=
    IsLocalizedModule.eq_iff_exists (nonZeroDivisors ℤ) (TensorProduct.mk ℤ ℚ A 1)
  refine ⟨fun _ a b hab ↦ ?_, fun h ↦ ⟨fun n hn a b hab ↦ h ((he a b).mpr ?_)⟩⟩
  · obtain ⟨⟨c, hc⟩, hcab⟩ := (he a b).mp hab
    exact zsmul_right_injective (nonZeroDivisors.ne_zero hc) hcab
  · refine ⟨⟨n, mem_nonZeroDivisors_of_ne_zero (by exact_mod_cast hn)⟩, ?_⟩
    simpa [Submonoid.smul_def, natCast_zsmul] using hab

/-- `p^s ∣ i₁ ⋯ i_s` when `p` divides every entry. -/
theorem pow_length_dvd_prod (p : ℕ) : ∀ l : List ℕ, (∀ x ∈ l, p ∣ x) → p ^ l.length ∣ l.prod
  | [], _ => by simp
  | x :: l, h => by
    rw [List.length_cons, pow_succ, List.prod_cons, mul_comm]
    exact mul_dvd_mul (h x (by simp)) (pow_length_dvd_prod p l (fun y hy => h y (by simp [hy])))

open Classical in
/-- A family of integers, for a head `i = p^k` the `φ(p^s)`-th power of the product of the
later entries prime to `p`, otherwise the product of the later entries. -/
noncomputable def witnessN : List ℕ → ℤ
  | [] => 1
  | i :: l =>
    if IsPrimePow i then
      ((l.filter fun x => ¬ i.minFac ∣ x).prod : ℤ) ^ Nat.totient (i.minFac ^ (l.length + 1))
    else (l.prod : ℤ)

/-- Characterisation: choices exist (the laws of (5.2.1) are consistent).
Catalogue: ht-def-choice-of-the-integers-n-i-1-i-s. -/
theorem nonempty_hazewinkelChoice : Nonempty HazewinkelChoice := by
  refine ⟨⟨witnessN, ?_, ?_, ?_⟩⟩
  · intro i _
    by_cases h : IsPrimePow i <;> simp [witnessN, h]
  · intro l p r hl hp hr hpow
    rcases l with _ | ⟨i, t⟩
    · have : r = 0 := by simpa using hr
      subst this
      simp only [pow_zero, Nat.cast_one]
      exact Int.modEq_one
    rcases r with _ | r
    · simp only [pow_zero, Nat.cast_one]
      exact Int.modEq_one
    obtain ⟨k, hk⟩ := hpow i (by simp)
    have hi2 : 2 ≤ i := hl i (by simp)
    have hk0 : k ≠ 0 := by rintro rfl; simp at hk; omega
    have hpp : IsPrimePow i := by rw [hk]; exact hp.isPrimePow.pow hk0
    have hmin : i.minFac = p := by rw [hk]; exact hp.pow_minFac hk0
    rw [witnessN, if_pos hpp, hmin]
    have hcop : Nat.Coprime (t.filter fun x => ¬ p ∣ x).prod (p ^ (t.length + 1)) := by
      apply Nat.Coprime.pow_right
      rw [Nat.coprime_list_prod_left_iff]
      intro x hx
      have hx' : ¬ p ∣ x := by simpa using (List.mem_filter.mp hx).2
      exact Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd hp).mpr hx')
    have key := Int.natCast_modEq_iff.mpr (Nat.ModEq.pow_totient hcop)
    push_cast at key ⊢
    exact key.of_dvd (pow_dvd_pow _ (by simpa using hr))
  · intro i t p r hall hp hr hni hpow
    rw [Int.modEq_zero_iff_dvd]
    have hi2 : 2 ≤ i := hall i (by simp)
    have hdvd : p ^ r ∣ (t.take r).prod := by
      have := pow_length_dvd_prod p (t.take r) (fun x hx => by
        obtain ⟨k, hk⟩ := hpow x hx
        have hx2 : 2 ≤ x := hall x (List.mem_cons_of_mem _ (List.mem_of_mem_take hx))
        have hk0 : k ≠ 0 := by rintro rfl; simp at hk; omega
        rw [hk]; exact dvd_pow_self p hk0)
      rwa [List.length_take, min_eq_left hr] at this
    by_cases hpp : IsPrimePow i
    · rw [witnessN, if_pos hpp]
      have hq : i.minFac ≠ p := by
        intro hq; apply hni
        exact ⟨_, by rw [← hq]; exact hpp.minFac_pow_factorization_eq.symm⟩
      have hqp : (i.minFac).Prime := Nat.minFac_prime (by omega)
      have h1 : (t.take r).filter (fun x => ¬ i.minFac ∣ x) = t.take r := by
        rw [List.filter_eq_self]
        intro x hx
        obtain ⟨k, hk⟩ := hpow x hx
        have hnd : ¬ i.minFac ∣ x := by
          intro hdx
          rw [hk] at hdx
          exact hq ((Nat.prime_dvd_prime_iff_eq hqp hp).mp (hqp.dvd_of_dvd_pow hdx))
        simpa using hnd
      have hsub : List.Sublist (t.take r) (t.filter (fun x => ¬ i.minFac ∣ x)) := by
        rw [← h1]; exact (List.take_sublist r t).filter _
      have hφ : Nat.totient (i.minFac ^ (t.length + 1)) ≠ 0 :=
        (Nat.totient_pos.mpr (pow_pos (Nat.minFac_pos i) _)).ne'
      exact_mod_cast hdvd.trans (hsub.prod_dvd_prod.trans (dvd_pow_self _ hφ))
    · rw [witnessN, if_neg hpp]
      exact_mod_cast hdvd.trans (List.take_sublist r t).prod_dvd_prod

/-- Non-instance: `n ≡ 1` is not a choice, since `n(2, 3) ≡ 0 mod 3`.
Catalogue: ht-def-choice-of-the-integers-n-i-1-i-s. -/
theorem not_hazewinkelChoice_const_one : ¬ ∃ χ : HazewinkelChoice, χ.n = fun _ ↦ 1 := by
  rintro ⟨χ, hχ⟩
  have h := χ.modEq_zero 2 [3] 3 1 (by simp) Nat.prime_three (by simp)
    (by rintro ⟨k, hk⟩; rcases k with _ | k
        · simp at hk
        · rw [pow_succ] at hk; omega)
    (fun x hx ↦ ⟨1, by simp_all⟩)
  simp [hχ, Int.ModEq] at h

/-- Non-instance: `n(i₁) = 1`, `n = 0` on longer sequences is not a choice, since
`n(2, 2) ≡ 1 mod 2`.
Catalogue: ht-def-choice-of-the-integers-n-i-1-i-s. -/
theorem not_hazewinkelChoice_singleton_indicator :
    ¬ ∃ χ : HazewinkelChoice, χ.n = fun l ↦ if l.length = 1 then 1 else 0 := by
  rintro ⟨χ, hχ⟩
  have h := χ.modEq_one [2, 2] 2 1 (by simp) Nat.prime_two (by simp)
    (fun x hx ↦ ⟨1, by simp_all⟩)
  simp [hχ, Int.ModEq] at h

/-- `v(2) = 2`. -/
theorem primePowerBase_two : Nat.primePowerBase 2 = 2 := by
  rw [Nat.primePowerBase, if_pos Nat.prime_two.isPrimePow, Nat.prime_two.minFac_eq]

/-- `v(3) = 3`. -/
theorem primePowerBase_three : Nat.primePowerBase 3 = 3 := by
  rw [Nat.primePowerBase, if_pos Nat.prime_three.isPrimePow, Nat.prime_three.minFac_eq]

/-- The coefficient of the sequence `(4)` is `n(4)/v(4) = 1/2`, with `v(4) = 2` (not `4`).
Catalogue: ht-con-universal-formal-group-law-3. -/
theorem seqCoeff_four (χ : HazewinkelChoice) : χ.seqCoeff [4] = 1 / 2 := by
  have hv : Nat.primePowerBase 4 = 2 := by
    rw [Nat.primePowerBase, if_pos ⟨2, 2, Nat.prime_two.prime, two_pos, by norm_num⟩]
    norm_num
  simp [HazewinkelChoice.seqCoeff, χ.n_singleton 4 (by norm_num), hv]

/-- The monomial of `(2, 3)` is `U_{i₁} U_{i₂}^{i₁} = U₂ U₃²` (not `U₂³ U₃`).
Catalogue: ht-con-universal-formal-group-law-3. -/
theorem hazewinkelMonomial_two_three :
    hazewinkelMonomial [2, 3] =
      MvPolynomial.X ⟨2, le_rfl⟩ * MvPolynomial.X ⟨3, by norm_num⟩ ^ 2 := by
  simp [hazewinkelMonomial, MvPolynomial.expand_X]

/-- `m₂(U) = U₂/2`, the coefficient of `X²` in `f_U(X)` (so `F_U(X, Y) = X + Y - U₂XY + ⋯`).
Catalogue: ht-con-universal-formal-group-law-3. -/
theorem coeff_two_hazewinkelLog (χ : HazewinkelChoice) :
    PowerSeries.coeff 2 (hazewinkelLog χ) = (1 / 2 : ℚ) • MvPolynomial.X ⟨2, le_rfl⟩ := by
  have hS : {l : List ℕ | (∀ i ∈ l, 2 ≤ i) ∧ l.prod = 2} = {[2]} := by
    ext l
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    refine ⟨fun ⟨hl, hp⟩ ↦ ?_, by rintro rfl; simp⟩
    match l, hl, hp with
    | [], _, hp => simp at hp
    | [a], _, hp => simp only [List.prod_cons, List.prod_nil, mul_one] at hp; rw [hp]
    | a :: b :: t, hl, hp =>
      have ha := hl a (by simp)
      have hb := hl b (by simp)
      have ht : 1 ≤ t.prod := Nat.one_le_iff_ne_zero.mpr fun h ↦ by
        have := hl 0 (by simp [List.prod_eq_zero_iff.mp h]); omega
      have := Nat.mul_le_mul ha (Nat.mul_le_mul hb ht)
      simp only [List.prod_cons] at hp
      omega
  rw [hazewinkelLog, PowerSeries.coeff_mk, hS, finsum_mem_singleton]
  simp [HazewinkelChoice.seqCoeff, hazewinkelMonomial, χ.n_singleton 2 le_rfl, primePowerBase_two]

/-- Characterisation: the series of the law of `f` is `f⁻¹(f(X) + f(Y))` (the inverse of the
inverse used by the transport is `f` again).
Catalogue: ht-con-formal-group-law-associated-to-a-logarithm. -/
theorem ofLogarithm_toPowerSeries {B : Type*} [CommRing B] (f : PowerSeries B)
    (h0 : f.constantCoeff = 0) (h1 : PowerSeries.coeff 1 f = 1)
    (hu : IsUnit (PowerSeries.coeff 1 f)) :
    (FGL.ofLogarithm f h0 h1).toFormalGroup.toPowerSeries = (f.substInvOfIsUnit hu).subst
      (f.subst (X 0 : MvPowerSeries (Fin 2) B) + f.subst (X 1 : MvPowerSeries (Fin 2) B)) := by
  have hG := PowerSeries.HasSubst.substInvOfIsUnit f hu
  have hinv (hg : IsUnit (PowerSeries.coeff 1 (f.substInvOfIsUnit hu))) :
      (f.substInvOfIsUnit hu).substInvOfIsUnit hg = f := by
    have hH := PowerSeries.HasSubst.substInvOfIsUnit _ hg
    calc _ = PowerSeries.subst ((f.substInvOfIsUnit hu).substInvOfIsUnit hg) PowerSeries.X :=
          (PowerSeries.subst_X hH).symm
      _ = PowerSeries.subst ((f.substInvOfIsUnit hu).substInvOfIsUnit hg)
          (PowerSeries.subst (f.substInvOfIsUnit hu) f) := by
          rw [PowerSeries.subst_substInvOfIsUnit_right f h0 hu]
      _ = f := by
          rw [PowerSeries.subst_comp_subst_apply hG hH, PowerSeries.subst_substInvOfIsUnit_right _
            (PowerSeries.constantCoeff_substInvOfIsUnit f hu) hg, PowerSeries.X_subst]
  have hv : MvPowerSeries.HasSubst fun i : Fin 2 ↦ f.subst (X i : MvPowerSeries (Fin 2) B) :=
    hasSubst_of_constantCoeff_zero fun i ↦
      PowerSeries.constantCoeff_subst_eq_zero (constantCoeff_X i) f h0
  show PowerSeries.subst (MvPowerSeries.subst (fun i ↦ PowerSeries.subst
    (X i : MvPowerSeries (Fin 2) B) (PowerSeries.substInvOfIsUnit (f.substInvOfIsUnit hu) _))
      (𝔾ₐ (R := B)).toPowerSeries) (f.substInvOfIsUnit hu) = _
  rw [hinv, 𝔾ₐ_toPowerSeries, subst_add hv, subst_X hv, subst_X hv]

/-- Characterisation: `f` is a logarithm of `F(X, Y) = f⁻¹(f(X) + f(Y))`.
Catalogue: ht-con-formal-group-law-associated-to-a-logarithm. -/
theorem isLogarithm_ofLogarithm {B : Type*} [CommRing B] (f : PowerSeries B)
    (h0 : f.constantCoeff = 0) (h1 : PowerSeries.coeff 1 f = 1) :
    IsLogarithm (FGL.ofLogarithm f h0 h1).toFormalGroup f := by
  have hu : IsUnit (PowerSeries.coeff 1 f) := h1 ▸ isUnit_one
  have hS : PowerSeries.HasSubst
      (f.subst (X 0 : MvPowerSeries (Fin 2) B) + f.subst (X 1 : MvPowerSeries (Fin 2) B)) :=
    PowerSeries.HasSubst.of_constantCoeff_zero (by
      rw [map_add, PowerSeries.constantCoeff_subst_eq_zero (constantCoeff_X 0) f h0,
        PowerSeries.constantCoeff_subst_eq_zero (constantCoeff_X 1) f h0, _root_.add_zero])
  refine ⟨h0, h1, ?_⟩
  rw [ofLogarithm_toPowerSeries f h0 h1 hu, ← PowerSeries.subst_comp_subst_apply
    (PowerSeries.HasSubst.substInvOfIsUnit f hu) hS,
    PowerSeries.subst_substInvOfIsUnit_right f h0 hu,
    PowerSeries.subst_X hS]

/-- The logarithm `f(X) = X` gives the additive law, `X⁻¹(X + Y) = X + Y`.
Catalogue: ht-con-formal-group-law-associated-to-a-logarithm. -/
theorem ofLogarithm_X {B : Type*} [CommRing B] :
    (FGL.ofLogarithm (PowerSeries.X : PowerSeries B) PowerSeries.constantCoeff_X
      PowerSeries.coeff_one_X).toFormalGroup = 𝔾ₐ := by
  have hu : IsUnit (PowerSeries.coeff 1 (PowerSeries.X : PowerSeries B)) := by simp
  have hg : PowerSeries.substInvOfIsUnit PowerSeries.X hu = PowerSeries.X := by
    have h := PowerSeries.subst_substInvOfIsUnit_right (PowerSeries.X : PowerSeries B)
      PowerSeries.constantCoeff_X hu
    rwa [PowerSeries.subst_X (PowerSeries.HasSubst.substInvOfIsUnit _ hu)] at h
  ext1
  rw [ofLogarithm_toPowerSeries _ _ _ hu, hg, PowerSeries.subst_X (PowerSeries.HasSubst.X 0),
    PowerSeries.subst_X (PowerSeries.HasSubst.X 1), PowerSeries.subst_X
      (PowerSeries.HasSubst.of_constantCoeff_zero (by simp)), 𝔾ₐ_toPowerSeries]

/-- Characterisation: `f_U` is the logarithm of `F_U`, `F_U(X, Y) = f_U⁻¹(f_U(X) + f_U(Y))`.
Catalogue: ht-con-universal-formal-group-law-3. -/
theorem isLogarithm_hazewinkelUniversal (χ : HazewinkelChoice) :
    IsLogarithm (FGL.hazewinkelUniversal χ).toFormalGroup (hazewinkelLog χ) := by
  dsimp only [FGL.hazewinkelUniversal]
  exact isLogarithm_ofLogarithm _ _ _

/-- Degenerate case: `X` is a logarithm of the additive law.
Catalogue: ht-def-logarithm-of-a-formal-group-law. -/
theorem isLogarithm_X_Ga {B : Type*} [CommRing B] :
    IsLogarithm (𝔾ₐ : FormalGroup B) PowerSeries.X :=
  ⟨PowerSeries.constantCoeff_X, PowerSeries.coeff_one_X, by
    rw [PowerSeries.subst_X (PowerSeries.HasSubst.of_constantCoeff_zero 𝔾ₐ.zero_constantCoeff),
      PowerSeries.subst_X (PowerSeries.HasSubst.X 0),
      PowerSeries.subst_X (PowerSeries.HasSubst.X 1), 𝔾ₐ_toPowerSeries]⟩

/-- Non-instance: `2X` is additive but not `≡ X` modulo degree `2`, so not a logarithm of `𝔾ₐ`.
Catalogue: ht-def-logarithm-of-a-formal-group-law. -/
theorem not_isLogarithm_two_X :
    ¬ IsLogarithm (𝔾ₐ : FormalGroup ℚ) (PowerSeries.C (2 : ℚ) * PowerSeries.X) := by
  rintro ⟨-, h1, -⟩
  norm_num at h1

/-- Non-instance: `X` is not a logarithm of the multiplicative law `X + Y + XY`.
Catalogue: ht-def-logarithm-of-a-formal-group-law. -/
theorem not_isLogarithm_X_Gm : ¬ IsLogarithm (𝔾ₘ : FormalGroup ℤ) PowerSeries.X := by
  rintro ⟨-, -, h⟩
  rw [PowerSeries.subst_X (PowerSeries.HasSubst.of_constantCoeff_zero 𝔾ₘ.zero_constantCoeff),
    PowerSeries.subst_X (PowerSeries.HasSubst.X 0), PowerSeries.subst_X (PowerSeries.HasSubst.X 1),
    𝔾ₘ_toPowerSeries] at h
  have h' : (X 0 * X 1 : MvPowerSeries (Fin 2) ℤ) = 0 := by linear_combination h
  have := congrArg (coeff (Finsupp.single 0 1 + Finsupp.single 1 1)) h'
  simp only [X, monomial_mul_monomial, coeff_monomial_same, map_zero, mul_one] at this
  exact one_ne_zero this

/-- Characterisation (uniqueness, easiest instance): over a `ℚ`-algebra the only logarithm of `𝔾ₐ`
is `X`: from `f(2X) = 2f(X)`, `(2ⁿ - 2)aₙ = 0`.
Catalogue: ht-def-logarithm-of-a-formal-group-law. -/
theorem eq_X_of_isLogarithm_Ga {B : Type*} [CommRing B] [Algebra ℚ B] {f : PowerSeries B}
    (h : IsLogarithm (𝔾ₐ : FormalGroup B) f) : f = PowerSeries.X := by
  obtain ⟨h0, h1, hadd⟩ := h
  have hv : MvPowerSeries.HasSubst fun _ : Fin 2 ↦ (PowerSeries.X : PowerSeries B) :=
    hasSubst_of_constantCoeff_zero fun _ ↦ PowerSeries.constantCoeff_X
  have key (a : MvPowerSeries (Fin 2) B) (ha : a.constantCoeff = 0) :
      MvPowerSeries.subst (fun _ : Fin 2 ↦ (PowerSeries.X : PowerSeries B)) (f.subst a) =
        f.subst (MvPowerSeries.subst (fun _ : Fin 2 ↦ (PowerSeries.X : PowerSeries B)) a) :=
    MvPowerSeries.subst_comp_subst_apply (hasSubst_of_constantCoeff_zero fun _ : Unit ↦ ha) hv f
  have h2 := congrArg (MvPowerSeries.subst fun _ : Fin 2 ↦ (PowerSeries.X : PowerSeries B)) hadd
  rw [subst_add hv, key _ (constantCoeff_X 0), key _ (constantCoeff_X 1),
    key _ 𝔾ₐ.zero_constantCoeff, 𝔾ₐ_toPowerSeries, subst_add hv, subst_X hv, subst_X hv,
    PowerSeries.X_subst, ← two_smul B (PowerSeries.X : PowerSeries B),
    ← PowerSeries.rescale_eq_subst] at h2
  ext n
  have hn := congrArg (PowerSeries.coeff n) h2
  rw [PowerSeries.coeff_rescale, map_add] at hn
  rcases n with _ | _ | n
  · simpa using h0
  · simpa using h1
  · have hq : ((2 : ℚ) ^ (n + 2) - 2) ≠ 0 := by
      have : (1 : ℚ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
      intro h; rw [pow_add] at h; norm_num at h; linarith
    have hz : algebraMap ℚ B ((2 : ℚ) ^ (n + 2) - 2) * PowerSeries.coeff (n + 2) f = 0 := by
      rw [map_sub, map_pow, map_ofNat]; linear_combination hn
    rw [((IsUnit.mk0 _ hq).map (algebraMap ℚ B)).mul_right_eq_zero] at hz
    simp [hz, PowerSeries.coeff_X]

/-- The logarithm of the additive law over `ℤ` is `log_{𝔾ₐ}(X) = X`.
Catalogue: ht-def-logarithm-of-a-formal-group-law. -/
theorem logarithm_Ga : logarithm (⟨𝔾ₐ⟩ : FGL ℤ) = PowerSeries.X := by
  have hmap : (𝔾ₐ : FormalGroup ℤ).map
      (Algebra.TensorProduct.includeRight : ℤ →ₐ[ℤ] ℚ ⊗[ℤ] ℤ).toRingHom = 𝔾ₐ := by
    ext1; simp
  have hL : IsLogarithm ((𝔾ₐ : FormalGroup ℤ).map
      (Algebra.TensorProduct.includeRight : ℤ →ₐ[ℤ] ℚ ⊗[ℤ] ℤ).toRingHom)
      (logarithm (⟨𝔾ₐ⟩ : FGL ℤ)) :=
    Classical.epsilon_spec (p := IsLogarithm _) ⟨PowerSeries.X, hmap ▸ isLogarithm_X_Ga⟩
  rw [hmap] at hL
  exact eq_X_of_isLogarithm_Ga hL

/-- Characterisation: every logarithm `f = X + a₂X² + ⋯` of
`𝔾ₘ(X, Y) = X + Y + XY` has `2a₂ = -1` (the `X²` coefficients of `f(2X + X²) = 2f(X)`).
Catalogue: ht-def-logarithm-of-a-formal-group-law. -/
theorem two_mul_coeff_two_of_isLogarithm_Gm {B : Type*} [CommRing B] {f : PowerSeries B}
    (h : IsLogarithm (𝔾ₘ : FormalGroup B) f) : 2 * PowerSeries.coeff 2 f = -1 := by
  obtain ⟨h0, h1, hadd⟩ := h
  have hv : MvPowerSeries.HasSubst fun _ : Fin 2 ↦ (PowerSeries.X : PowerSeries B) :=
    hasSubst_of_constantCoeff_zero fun _ ↦ PowerSeries.constantCoeff_X
  have key (a : MvPowerSeries (Fin 2) B) (ha : a.constantCoeff = 0) :
      MvPowerSeries.subst (fun _ : Fin 2 ↦ (PowerSeries.X : PowerSeries B)) (f.subst a) =
        f.subst (MvPowerSeries.subst (fun _ : Fin 2 ↦ (PowerSeries.X : PowerSeries B)) a) :=
    MvPowerSeries.subst_comp_subst_apply (hasSubst_of_constantCoeff_zero fun _ : Unit ↦ ha) hv f
  have h2 := congrArg (MvPowerSeries.subst fun _ : Fin 2 ↦ (PowerSeries.X : PowerSeries B)) hadd
  rw [subst_add hv, key _ (constantCoeff_X 0), key _ (constantCoeff_X 1),
    key _ 𝔾ₘ.zero_constantCoeff, 𝔾ₘ_toPowerSeries, subst_add hv, subst_add hv, subst_mul hv,
    subst_X hv, subst_X hv, PowerSeries.X_subst] at h2
  set g : PowerSeries B := PowerSeries.mk fun n ↦ PowerSeries.coeff (n + 3) f
  have hf : f = PowerSeries.X + PowerSeries.C (PowerSeries.coeff 2 f) * PowerSeries.X ^ 2 +
      PowerSeries.X ^ 3 * g := by
    ext (_ | _ | _ | n)
    · simpa [PowerSeries.coeff_X_pow_mul'] using h0
    · simp [PowerSeries.coeff_X_pow_mul', h1, PowerSeries.coeff_X]
    · simp [PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_X, PowerSeries.coeff_X_pow]
    · simp [PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_X, PowerSeries.coeff_X_pow, g,
        PowerSeries.coeff_C_mul]
  set a : PowerSeries B := PowerSeries.X + PowerSeries.X + PowerSeries.X * PowerSeries.X
  have ha : PowerSeries.HasSubst a := PowerSeries.HasSubst.of_constantCoeff_zero' (by simp [a])
  have ha' : a = PowerSeries.X * (PowerSeries.C 2 + PowerSeries.X) := by
    simp only [a, map_ofNat]; ring
  have h3 := congrArg (PowerSeries.coeff 2) h2
  rw [hf, PowerSeries.subst_add ha, PowerSeries.subst_add ha, PowerSeries.subst_mul ha,
    PowerSeries.subst_mul ha, PowerSeries.subst_pow ha, PowerSeries.subst_pow ha,
    PowerSeries.subst_X ha, PowerSeries.subst_C] at h3
  change PowerSeries.coeff 2 (a + PowerSeries.C (PowerSeries.coeff 2 f) * a ^ 2 +
    a ^ 3 * g.subst a) = PowerSeries.coeff 2 (_ + _) at h3
  rw [ha', mul_pow, mul_pow, mul_assoc (PowerSeries.X ^ 3), mul_left_comm _ (PowerSeries.X ^ 2)]
    at h3
  simp only [map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul',
    PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_X, PowerSeries.coeff_C] at h3
  norm_num at h3
  linear_combination h3

/-- Test (proxy): once `𝔾ₘ` has a logarithm over `ℚ ⊗ ℤ` ((5.4.1)), `log_{𝔾ₘ}` has
`a₂ = -1/2`, as `log(1 + X) = X - X²/2 + ⋯` does.
Catalogue: ht-def-logarithm-of-a-formal-group-law. -/
theorem coeff_two_logarithm_Gm (h : ∃ f, IsLogarithm (𝔾ₘ : FormalGroup (ℚ ⊗[ℤ] ℤ)) f) :
    PowerSeries.coeff 2 (logarithm (⟨𝔾ₘ⟩ : FGL ℤ)) = algebraMap ℚ (ℚ ⊗[ℤ] ℤ) (-1 / 2) := by
  have hmap : (𝔾ₘ : FormalGroup ℤ).map
      (Algebra.TensorProduct.includeRight : ℤ →ₐ[ℤ] ℚ ⊗[ℤ] ℤ).toRingHom = 𝔾ₘ := by
    ext1; simp
  have hL : IsLogarithm ((𝔾ₘ : FormalGroup ℤ).map
      (Algebra.TensorProduct.includeRight : ℤ →ₐ[ℤ] ℚ ⊗[ℤ] ℤ).toRingHom)
      (logarithm (⟨𝔾ₘ⟩ : FGL ℤ)) :=
    Classical.epsilon_spec (p := IsLogarithm _) (hmap ▸ h)
  rw [hmap] at hL
  have h2 := two_mul_coeff_two_of_isLogarithm_Gm hL
  have h1 : algebraMap ℚ (ℚ ⊗[ℤ] ℤ) (1 / 2) * 2 = 1 := by
    rw [← map_ofNat (algebraMap ℚ (ℚ ⊗[ℤ] ℤ)) 2, ← map_mul, one_div_mul_cancel two_ne_zero, map_one]
  calc _ = algebraMap ℚ (ℚ ⊗[ℤ] ℤ) (1 / 2) * (2 * PowerSeries.coeff 2 (logarithm ⟨𝔾ₘ⟩)) := by
        rw [← mul_assoc, h1, one_mul]
    _ = _ := by rw [h2, ← map_one (algebraMap ℚ (ℚ ⊗[ℤ] ℤ)), ← map_neg, ← map_mul]; norm_num

/-- Concrete data: `c(p, q^r) = q^{p-1}` for primes `q ≠ p` (`≡ 1 mod p` by Fermat, `≡ 0 mod q`), so
`c(2, 3) = 3` and `c(3, 2) = 4`, and `c(p, i) = 1` otherwise. -/
def c₀ : HazewinkelSpecialChoice where
  c p i := if p.Prime ∧ IsPrimePow i ∧ i.minFac ≠ p then (i.minFac : ℤ) ^ (p - 1) else 1
  c_of_primePowerBase_eq_one p i h := by
    rw [if_neg]
    rintro ⟨-, hi, -⟩
    rw [Nat.primePowerBase, if_pos hi, Nat.minFac_eq_one_iff] at h
    exact not_isPrimePow_one (h ▸ hi)
  c_prime_pow p r := by
    rw [if_neg]
    rintro ⟨hp, hi, hne⟩
    rcases r with _ | r
    · exact not_isPrimePow_one (by simpa using hi)
    · exact hne (hp.pow_minFac r.succ_ne_zero)
  c_prime_pow_modEq p q r hp hq hpq hr := by
    have hmin : (q ^ r).minFac = q := hq.pow_minFac (by omega)
    rw [if_pos ⟨hp, hq.isPrimePow.pow (by omega), by rw [hmin]; exact hpq.symm⟩, hmin]
    refine ⟨Int.ModEq.pow_card_sub_one_eq_one hp ?_, ?_⟩
    · exact Int.isCoprime_iff_gcd_eq_one.mpr (by
        rw [Int.gcd_natCast_natCast]; exact (Nat.coprime_primes hq hp).mpr hpq.symm)
    · exact (Int.modEq_zero_iff_dvd.mpr (dvd_pow_self _ (by have := hp.two_le; omega)))

/-- `c₀(p, q) = q^{p-1}` for primes `q ≠ p`. -/
theorem c₀_apply_prime {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    c₀.c p q = (q : ℤ) ^ (p - 1) := by
  dsimp only [c₀]
  rw [if_pos ⟨hp, hq.isPrimePow, by rw [hq.minFac_eq]; exact hpq.symm⟩, hq.minFac_eq]

/-- `c₀(2, 3) = 3`. -/
theorem c₀_two_three : c₀.c 2 3 = 3 := by
  rw [c₀_apply_prime Nat.prime_two Nat.prime_three (by norm_num)]; norm_num

/-- `c₀(3, 2) = 4`. -/
theorem c₀_three_two : c₀.c 3 2 = 4 := by
  rw [c₀_apply_prime Nat.prime_three Nat.prime_two (by norm_num)]; norm_num

/-- `c₀(2, 2) = 1`. -/
theorem c₀_two_two : c₀.c 2 2 = 1 := by simpa using c₀.c_prime_pow 2 1

/-- `c₀(3, 3) = 1`. -/
theorem c₀_three_three : c₀.c 3 3 = 1 := by simpa using c₀.c_prime_pow 3 1

/-- The primes dividing `6`. -/
theorem primeFactors_six : Nat.primeFactors 6 = {2, 3} := by
  rw [show (6 : ℕ) = 2 * 3 from rfl, Nat.primeFactors_mul (by norm_num) (by norm_num),
    Nat.prime_two.primeFactors, Nat.prime_three.primeFactors]
  decide

/-- The primes dividing `12`. -/
theorem primeFactors_twelve : Nat.primeFactors 12 = {2, 3} := by
  rw [show (12 : ℕ) = 2 * 6 from rfl, Nat.primeFactors_mul (by norm_num) (by norm_num),
    Nat.prime_two.primeFactors, primeFactors_six]
  decide

/-- `μ(2, 3) = ∏_{p ∣ 6} c(p, 3) = c(2, 3) c(3, 3) = 3` (the product runs over the primes
of `nl = 6`, not only of `l = 3`).
Catalogue: ht-not-the-quantity-n-l. -/
theorem mu_two_three : c₀.mu 2 3 = 3 := by
  simp [HazewinkelSpecialChoice.mu, primeFactors_six, c₀_two_three, c₀_three_three]

/-- Degenerate case: `μ(n, 1) = ∏_{p ∣ n} c(p, 1) = 1`, since `v(1) = 1`.
Catalogue: ht-not-the-quantity-n-l. -/
theorem mu_one (c : HazewinkelSpecialChoice) (n : ℕ) : c.mu n 1 = 1 := by
  simp only [HazewinkelSpecialChoice.mu, mul_one]
  exact Finset.prod_eq_one fun p _ ↦ c.c_of_primePowerBase_eq_one p 1 (by
    simp [Nat.primePowerBase, not_isPrimePow_one])

/-- `b(2, 3, 2) = μ(1, 2) μ(2, 3) μ(6, 2) = 1 · 3 · 4 = 12`.
Catalogue: ht-def-a-special-choice-of-the-n-i-1-i-s. -/
theorem b_two_three_two : c₀.b [2, 3, 2] = 12 := by
  simp [HazewinkelSpecialChoice.b, HazewinkelSpecialChoice.mu, Finset.prod_range_succ,
    Nat.prime_two.primeFactors, primeFactors_six, primeFactors_twelve, c₀_two_three,
    c₀_three_two, c₀_two_two, c₀_three_three]

/-- `n(2, 3, 2) = b(2, 3, 2)/b(3, 2) = 12/4 = 3`.
Catalogue: ht-def-a-special-choice-of-the-n-i-1-i-s. -/
theorem n_two_three_two : c₀.n [2, 3, 2] = 3 := by
  have hb : c₀.b [3, 2] = 4 := by
    simp [HazewinkelSpecialChoice.b, HazewinkelSpecialChoice.mu, Finset.prod_range_succ,
      Nat.prime_three.primeFactors, primeFactors_six, c₀_three_two, c₀_two_two, c₀_three_three]
  rw [HazewinkelSpecialChoice.n, b_two_three_two, List.tail_cons, hb]
  norm_num

/-- Degenerate case: `n(i₁) = 1` for every special choice, as (5.2.1) requires.
Catalogue: ht-def-a-special-choice-of-the-n-i-1-i-s. -/
theorem n_singleton (c : HazewinkelSpecialChoice) (i : ℕ) : c.n [i] = 1 := by
  have hb : c.b [i] = 1 := by
    simp only [HazewinkelSpecialChoice.b, HazewinkelSpecialChoice.mu, List.length_singleton,
      Finset.prod_range_one, List.take_zero, List.prod_nil, one_mul, List.getD_cons_zero]
    refine Finset.prod_eq_one fun p hp ↦ ?_
    have hp' := Nat.prime_of_mem_primeFactors hp
    by_cases hi : IsPrimePow i
    · obtain ⟨q, k, hq, -, rfl⟩ := hi
      have hpq : p = q := (Nat.prime_dvd_prime_iff_eq hp' (Nat.prime_iff.mpr hq)).mp
        (hp'.dvd_of_dvd_pow (Nat.dvd_of_mem_primeFactors hp))
      rw [hpq]
      exact c.c_prime_pow q k
    · exact c.c_of_primePowerBase_eq_one p i (if_neg hi)
  rw [HazewinkelSpecialChoice.n, hb, List.tail_cons]
  simp [HazewinkelSpecialChoice.b]

/-- The factor `∏_{p ∣ i, p ∤ m x} c(p, x)` by which `μ(i m, x)` exceeds `μ(m, x)`. -/
def specialFactor (c : HazewinkelSpecialChoice) (i m x : ℕ) : ℤ :=
  ∏ p ∈ i.primeFactors \ (m * x).primeFactors, c.c p x

/-- The integer `∏_{j ≥ 2} ∏_{p ∣ i₁, p ∤ i₂⋯i_j} c(p, i_j)`, which is `n(i₁, …, i_s)`. -/
def specialN (c : HazewinkelSpecialChoice) : List ℕ → ℤ
  | [] => 1
  | i :: t => ∏ j ∈ Finset.range t.length, specialFactor c i (t.take j).prod (t.getD j 1)

/-- `c(p, x) ≠ 0` for `p` prime. -/
theorem c_ne_zero (c : HazewinkelSpecialChoice) {p x : ℕ} (hp : p.Prime) : c.c p x ≠ 0 := by
  by_cases hx : IsPrimePow x
  · obtain ⟨q, k, hq, hk, rfl⟩ := (isPrimePow_nat_iff x).mp hx
    by_cases hpq : p = q
    · rw [hpq, c.c_prime_pow]; exact one_ne_zero
    · intro h0
      have h := (c.c_prime_pow_modEq p q k hp hq hpq hk).1
      rw [h0] at h
      have h1 : (p : ℤ) ∣ 1 := by simpa using h.dvd
      have := hp.one_lt
      have := Int.eq_one_of_dvd_one (by positivity) h1
      omega
  · rw [c.c_of_primePowerBase_eq_one p x (if_neg hx)]; exact one_ne_zero

/-- `μ(1, i) = ∏_{p ∣ i} c(p, i) = 1`. -/
theorem mu_one_left (c : HazewinkelSpecialChoice) (i : ℕ) : c.mu 1 i = 1 := by
  rw [HazewinkelSpecialChoice.mu, one_mul]
  refine Finset.prod_eq_one fun p hp ↦ ?_
  have hp' := Nat.prime_of_mem_primeFactors hp
  by_cases hi : IsPrimePow i
  · obtain ⟨q, k, hq, -, rfl⟩ := hi
    have hpq : p = q := (Nat.prime_dvd_prime_iff_eq hp' (Nat.prime_iff.mpr hq)).mp
      (hp'.dvd_of_dvd_pow (Nat.dvd_of_mem_primeFactors hp))
    rw [hpq]
    exact c.c_prime_pow q k
  · exact c.c_of_primePowerBase_eq_one p i (if_neg hi)

/-- `μ(im, x) = (∏_{p ∣ i, p ∤ mx} c(p, x)) μ(m, x)`. -/
theorem mu_mul (c : HazewinkelSpecialChoice) {i m x : ℕ} (hi : i ≠ 0) (hm : m ≠ 0) (hx : x ≠ 0) :
    c.mu (i * m) x = specialFactor c i m x * c.mu m x := by
  rw [HazewinkelSpecialChoice.mu, HazewinkelSpecialChoice.mu, specialFactor, mul_assoc,
    Nat.primeFactors_mul hi (mul_ne_zero hm hx), ← Finset.union_sdiff_right,
    Finset.prod_sdiff Finset.subset_union_right]

/-- `b(l) ≠ 0`. -/
theorem b_ne_zero (c : HazewinkelSpecialChoice) (l : List ℕ) : c.b l ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun _ _ ↦ Finset.prod_ne_zero_iff.mpr fun _ hp ↦
    c_ne_zero c (Nat.prime_of_mem_primeFactors hp)

/-- The entries of a list without `0` (default `1`) are nonzero. -/
theorem getD_ne_zero {t : List ℕ} (ht : 0 ∉ t) (j : ℕ) : t.getD j 1 ≠ 0 := by
  rcases lt_or_ge j t.length with h | h
  · rw [List.getD_eq_getElem _ _ h]; exact fun h0 ↦ ht (h0 ▸ List.getElem_mem h)
  · rw [List.getD_eq_default _ _ h]; exact one_ne_zero

/-- `b(i :: t) = N(i :: t) b(t)`. -/
theorem b_cons (c : HazewinkelSpecialChoice) (i : ℕ) (t : List ℕ) (hi : i ≠ 0) (ht : 0 ∉ t) :
    c.b (i :: t) = specialN c (i :: t) * c.b t := by
  rw [HazewinkelSpecialChoice.b, HazewinkelSpecialChoice.b, specialN, List.length_cons,
    Finset.prod_range_succ', ← Finset.prod_mul_distrib]
  simp only [List.take_zero, List.prod_nil, List.getD_cons_zero, mu_one_left, mul_one,
    List.take_succ_cons, List.prod_cons, List.getD_cons_succ]
  exact Finset.prod_congr rfl fun j _ ↦ mu_mul c hi
    (List.prod_ne_zero fun h ↦ ht (List.mem_of_mem_take h)) (getD_ne_zero ht j)

/-- `n(l) = N(l)` on sequences of entries `≥ 2`. -/
theorem n_eq_specialN (c : HazewinkelSpecialChoice) (l : List ℕ) (hl : ∀ x ∈ l, 2 ≤ x) :
    c.n l = specialN c l := by
  rcases l with _ | ⟨i, t⟩
  · simp [HazewinkelSpecialChoice.n, HazewinkelSpecialChoice.b, specialN]
  · have hi := hl i (by simp)
    have ht : 0 ∉ t := fun h ↦ by have := hl 0 (by simp [h]); omega
    rw [HazewinkelSpecialChoice.n, List.tail_cons, b_cons c i t (by omega) ht, Int.cast_mul,
      mul_div_assoc, div_self (by exact_mod_cast b_ne_zero c t), mul_one]

/-- The factor for `i = p^k` is `1` when `p ∣ mx`. -/
theorem specialFactor_eq_one (c : HazewinkelSpecialChoice) {p k m x : ℕ} (hp : p.Prime)
    (hk : k ≠ 0) (hmx : m * x ≠ 0) (hd : p ∣ m * x) : specialFactor c (p ^ k) m x = 1 := by
  rw [specialFactor, Nat.primeFactors_prime_pow hk hp,
    Finset.sdiff_eq_empty_iff_subset.mpr (Finset.singleton_subset_iff.mpr
      (Nat.mem_primeFactors.mpr ⟨hp, hd, hmx⟩)), Finset.prod_empty]

/-- The factor for `i = p^k` is `c(p, x)` when `p ∤ mx`. -/
theorem specialFactor_eq_c (c : HazewinkelSpecialChoice) {p k m x : ℕ} (hp : p.Prime)
    (hk : k ≠ 0) (hd : ¬ p ∣ m * x) : specialFactor c (p ^ k) m x = c.c p x := by
  rw [specialFactor, Nat.primeFactors_prime_pow hk hp,
    Finset.sdiff_eq_self_of_disjoint (Finset.disjoint_singleton_left.mpr
      fun h ↦ hd (Nat.dvd_of_mem_primeFactors h)), Finset.prod_singleton]

/-- The congruence `N ≡ 1 mod p^r` of (5.2.1). -/
theorem specialN_modEq_one (c : HazewinkelSpecialChoice) (l : List ℕ) (p r : ℕ)
    (hl : ∀ x ∈ l, 2 ≤ x) (hp : p.Prime) (hr : r ≤ l.length)
    (hpow : ∀ x ∈ l.take r, ∃ k, x = p ^ k) : specialN c l ≡ 1 [ZMOD (p ^ r : ℕ)] := by
  rcases l with _ | ⟨i, t⟩
  · simp [specialN, Int.ModEq.refl]
  rcases r with _ | r
  · simp [Int.modEq_one]
  obtain ⟨k, rfl⟩ := hpow i (by simp)
  have hk : k ≠ 0 := by rintro rfl; have := hl (p ^ 0) (by simp); simp at this
  have ht : 0 ∉ t := fun h ↦ by have := hl 0 (by simp [h]); omega
  have hmx (j : ℕ) : (t.take j).prod * t.getD j 1 ≠ 0 :=
    mul_ne_zero (List.prod_ne_zero fun h ↦ ht (List.mem_of_mem_take h)) (getD_ne_zero ht j)
  rcases r with _ | r
  ·
    rw [pow_one, specialN]
    refine Finset.prod_induction _ (fun z ↦ z ≡ 1 [ZMOD p])
      (fun a b ha hb ↦ by simpa using ha.mul hb) (Int.ModEq.refl 1) fun j _ ↦ ?_
    by_cases hd : p ∣ (t.take j).prod * t.getD j 1
    · rw [specialFactor_eq_one c hp hk (hmx j) hd]
    rw [specialFactor_eq_c c hp hk hd]
    have hx : ¬ p ∣ t.getD j 1 := fun h ↦ hd (dvd_mul_of_dvd_right h _)
    by_cases hpp : IsPrimePow (t.getD j 1)
    · obtain ⟨q, e, hq, he, hqe⟩ := (isPrimePow_nat_iff _).mp hpp
      have hpq : p ≠ q := by rintro rfl; exact hx (hqe ▸ dvd_pow_self p he.ne')
      rw [← hqe]
      exact (c.c_prime_pow_modEq p q e hp hq hpq he).1
    · rw [c.c_of_primePowerBase_eq_one p _ (if_neg hpp)]
  ·
    have ht0 : 0 < t.length := by simp at hr; omega
    obtain ⟨e, he⟩ := hpow t[0] (List.mem_iff_getElem.mpr ⟨1, by simp; omega, by simp⟩)
    have he0 : e ≠ 0 := by
      rintro rfl; have := hl t[0] (by simp [List.getElem_mem]); rw [he] at this; simp at this
    have hp0 : p ∣ t[0] := he ▸ dvd_pow_self p he0
    have h1 : specialN c (p ^ k :: t) = 1 := by
      rw [specialN]
      refine Finset.prod_eq_one fun j hj ↦ specialFactor_eq_one c hp hk (hmx j) ?_
      rcases j with _ | j
      · rw [List.getD_eq_getElem _ _ ht0]; exact dvd_mul_of_dvd_right hp0 _
      · exact dvd_mul_of_dvd_left (hp0.trans (List.dvd_prod
          (List.mem_iff_getElem.mpr ⟨0, by simp; omega, by simp⟩))) _
    rw [h1]

/-- The congruence `N ≡ 0 mod p^r` of (5.2.1). -/
theorem specialN_modEq_zero (c : HazewinkelSpecialChoice) (i : ℕ) (l : List ℕ) (p r : ℕ)
    (hl : ∀ x ∈ i :: l, 2 ≤ x) (hp : p.Prime) (hr : r ≤ l.length) (hi : ¬ ∃ k, i = p ^ k)
    (hpow : ∀ x ∈ l.take r, ∃ k, x = p ^ k) : specialN c (i :: l) ≡ 0 [ZMOD (p ^ r : ℕ)] := by
  have hi2 := hl i (by simp)
  obtain ⟨q, hq, hqi, hqp⟩ : ∃ q, q.Prime ∧ q ∣ i ∧ q ≠ p := by
    by_contra! h
    exact hi ⟨_, Nat.eq_prime_pow_of_unique_prime_dvd (by omega) fun hd hdi ↦ h _ hd hdi⟩
  have hmem (j : ℕ) (hj : j < r) : l[j]'(by omega) ∈ l.take r :=
    List.mem_iff_getElem.mpr ⟨j, by simp; omega, by simp⟩
  have hdvd (j : ℕ) (hj : j < r) :
      (p : ℤ) ∣ specialFactor c i (l.take j).prod (l.getD j 1) := by
    obtain ⟨e, he⟩ := hpow _ (hmem j hj)
    have he0 : e ≠ 0 := by
      rintro rfl; have := hl (l[j]'(by omega)) (by simp [List.getElem_mem]); rw [he] at this
      simp at this
    have hnq (x : ℕ) (hx : x ∈ l.take r) : ¬ q ∣ x := by
      obtain ⟨e', rfl⟩ := hpow x hx
      exact fun h ↦ hqp ((Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow h))
    have hqm : q ∈ i.primeFactors \ ((l.take j).prod * l.getD j 1).primeFactors := by
      refine Finset.mem_sdiff.mpr ⟨Nat.mem_primeFactors.mpr ⟨hq, hqi, by omega⟩, fun h ↦ ?_⟩
      rcases (Nat.Prime.prime hq).dvd_mul.mp (Nat.dvd_of_mem_primeFactors h) with h | h
      · obtain ⟨x, hx, hqx⟩ := (Nat.Prime.prime hq).dvd_prod_iff.mp h
        exact hnq x ((List.take_sublist_take_left hj.le).subset hx) hqx
      · rw [List.getD_eq_getElem _ _ (by omega)] at h
        exact hnq _ (hmem j hj) h
    rw [List.getD_eq_getElem _ _ (by omega), he]
    rw [List.getD_eq_getElem _ _ (by omega), he] at hqm
    exact ((c.c_prime_pow_modEq q p e hq hp hqp (Nat.pos_of_ne_zero he0)).2.dvd.trans
      (by simp)).trans (Finset.dvd_prod_of_mem _ hqm)
  rw [Int.modEq_zero_iff_dvd, specialN, Nat.cast_pow]
  calc (p : ℤ) ^ r = ∏ _j ∈ Finset.range r, (p : ℤ) := by simp
    _ ∣ ∏ j ∈ Finset.range r, specialFactor c i (l.take j).prod (l.getD j 1) :=
      Finset.prod_dvd_prod_of_dvd _ _ fun j hj ↦ hdvd j (Finset.mem_range.mp hj)
    _ ∣ _ := Finset.prod_dvd_prod_of_subset _ _ _ (Finset.range_subset_range.mpr hr)

/-- Characterisation (5.6.10): the special `n(i₁, …, i_s)` are integers forming a choice (5.2.1).
Catalogue: ht-def-a-special-choice-of-the-n-i-1-i-s. -/
theorem exists_hazewinkelChoice (c : HazewinkelSpecialChoice) :
    ∃ χ : HazewinkelChoice, ∀ l, (∀ x ∈ l, 2 ≤ x) → (χ.n l : ℚ) = c.n l :=
  ⟨⟨specialN c, fun i _ ↦ by simp [specialN], specialN_modEq_one c, specialN_modEq_zero c⟩,
    fun l hl ↦ (n_eq_specialN c l hl).symm⟩

end FormalGroup.Sanity
