import Canon.RepresentationTheory.QuantumGroup.SlTwo.EvenCenter

noncomputable section

open Finset PowerSeries QuantumSl2

namespace SlTwoEvenCenter.Sanity

/-- The augmentation `B_n[[h]] → ℚ[[h]]` killing every generator. -/
def aug (n : ℕ) : (Words n)⟦X⟧ →+* ℚ⟦X⟧ :=
  map (FreeAlgebra.algebraMapInv : Words n →ₐ[ℚ] ℚ).toRingHom

/-- The augmentation kills the generators. -/
theorem aug_wordGen {n : ℕ} (i : Fin n) (g : Generator) : aug n (wordGen i g) = 0 := by
  simp only [aug, FreeAlgebra.algebraMapInv, AlgHom.toRingHom_eq_coe, wordGen, map_C,
    RingHom.coe_coe, FreeAlgebra.lift_ι_apply, Pi.zero_apply, map_zero]

/-- The augmentation kills `(K - K⁻¹)/(v - v⁻¹)`. -/
theorem aug_cartanQuotient {n : ℕ} (i : Fin n) : aug n (cartanQuotient i) = 0 := by
  rw [cartanQuotient, Algebra.smul_def, map_mul]
  convert mul_zero _
  ext k
  simp only [aug, FreeAlgebra.algebraMapInv, AlgHom.toRingHom_eq_coe, wordExpH, one_div, inv_pow,
    map_sub, coeff_mk, coeff_map, RingHom.coe_coe, map_smul, map_pow, FreeAlgebra.lift_ι_apply,
    Pi.zero_apply, ne_eq, Nat.add_eq_zero_iff, one_ne_zero, and_false, not_false_eq_true,
    zero_pow, smul_eq_mul, mul_zero, sub_self, map_zero]

/-- The augmentation is a section of the structure map. -/
theorem aug_algebraMap {n : ℕ} (c : ℚ⟦X⟧) : aug n (algebraMap ℚ⟦X⟧ _ c) = c := by
  rw [RingHom.algebraMap_toAlgebra']
  ext k
  simp only [aug, AlgHom.toRingHom_eq_coe, coeff_map, RingHom.coe_coe, AlgHom.commutes,
    Algebra.algebraMap_self, eq_ratCast, Rat.cast_eq_id, id_eq]

/-- The augmentation kills the closed relation ideal. -/
theorem aug_relationIdeal {n : ℕ} {x : (Words n)⟦X⟧} (hx : x ∈ relationIdeal n) :
    aug n x = 0 := by
  ext k
  rw [relationIdeal] at hx
  have hk := SetLike.le_def.1 (iInf_le _ (k + 1)) hx
  let π := (Ideal.Quotient.mk (Ideal.span {(X : ℚ⟦X⟧) ^ (k + 1)})).comp (aug n)
  have hle : TwoSidedIdeal.span (relations n) ⊔ TwoSidedIdeal.span {X ^ (k + 1)} ≤
      TwoSidedIdeal.ker π := by
    refine sup_le (TwoSidedIdeal.span_le.2 ?_) (TwoSidedIdeal.span_le.2 ?_)
    · intro r hr
      have : aug n r = 0 := by
        rcases hr with ⟨i, rfl | rfl | rfl⟩ | ⟨i, j, g, g', -, rfl⟩ <;>
          simp only [map_sub, map_add, map_mul, aug_wordGen, mul_zero, sub_self, add_zero,
            aug_cartanQuotient]
      simp only [SetLike.mem_coe, TwoSidedIdeal.mem_ker, RingHom.coe_comp, Function.comp_apply,
        this, map_zero, π]
    · rintro r rfl
      simp only [SetLike.mem_coe, TwoSidedIdeal.mem_ker, π, RingHom.comp_apply, map_pow]
      rw [show aug n X = X by simp only [aug, AlgHom.toRingHom_eq_coe, map_X], ← map_pow,
        Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.subset_span rfl
  have h := (TwoSidedIdeal.mem_ker π).1 (hle hk)
  rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at h
  simpa only [map_zero] using X_pow_dvd_iff.1 h k (Nat.lt_succ_self k)

/-- The augmentation (counit) `ε` of `U_h^{⊗̂ n}`. -/
def augQuot (n : ℕ) : TensorPower n →ₐ[ℚ⟦X⟧] ℚ⟦X⟧ :=
  RingQuot.liftAlgHom ℚ⟦X⟧ ⟨{ aug n with commutes' := aug_algebraMap }, fun a b h => by
    simpa only [AlgHom.coe_mk, map_sub, sub_eq_zero] using aug_relationIdeal h⟩

/-- `ε` kills the generators. -/
theorem augQuot_gen {n : ℕ} (i : Fin n) (g : Generator) : augQuot n (gen i g) = 0 := by
  rw [augQuot, gen, RingQuot.liftAlgHom_mkAlgHom_apply]
  exact aug_wordGen i g

/-- The augmentation sends `exp(s h H)` to `1`. -/
theorem aug_wordExpH {n : ℕ} (i : Fin n) (s : ℚ) : aug n (wordExpH i s) = 1 := by
  ext k
  rcases k with _ | k <;>
    simp [aug, FreeAlgebra.algebraMapInv, wordExpH, coeff_map, coeff_one]

/-- `ε(K) = 1`. -/
theorem augQuot_K {n : ℕ} (i : Fin n) : augQuot n (K i) = 1 := by
  rw [augQuot, K, RingQuot.liftAlgHom_mkAlgHom_apply]
  exact aug_wordExpH i _

/-- `ε(K⁻¹) = 1`. -/
theorem augQuot_Kinv {n : ℕ} (i : Fin n) : augQuot n (Kinv i) = 1 := by
  rw [augQuot, Kinv, RingQuot.liftAlgHom_mkAlgHom_apply]
  exact aug_wordExpH i _

/-- `v` as an element of `ℚ[[h]]` (helper notation). -/
local notation "𝕧" => ((vUnit : ℚ⟦X⟧ˣ) : ℚ⟦X⟧)

/-- `v⁻¹` as an element of `ℚ[[h]]` (helper notation). -/
local notation "𝕨" => ((vUnit⁻¹ : ℚ⟦X⟧ˣ) : ℚ⟦X⟧)

/-- `q` as an element of `ℚ[[h]]` (helper notation). -/
local notation "𝕢" => ((qUnit : ℚ⟦X⟧ˣ) : ℚ⟦X⟧)

/-- `ε(σ_{p+1}) = 0` (helper, from `SlTwoIntegralForm.Sanity`). -/
theorem augQuot_casimirSigma_succ (p : ℕ) : augQuot 1 (casimirSigma (p + 1)) = 0 := by
  have hvw : 𝕧 * 𝕨 = 1 := Units.mul_inv vUnit
  have hC : augQuot 1 casimir = 𝕧 + 𝕨 := by
    simp only [casimir, map_add, map_smul, map_mul, augQuot_gen, augQuot_K, augQuot_Kinv,
      mul_zero, smul_eq_mul, mul_one, zero_add]
  rw [casimirSigma, List.range_succ_eq_map, List.map_cons, List.prod_cons, map_mul]
  convert zero_mul _
  rw [map_sub, map_pow, hC, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply]
  simp only [zero_add, pow_one, qUnit, Units.val_pow_eq_pow_val, ← inv_pow]
  linear_combination 2 * hvw

/-- `σ_0 = 1`. -/
theorem casimirSigma_zero : casimirSigma 0 = 1 := by simp [casimirSigma]

/-- `q` as an element of `ℤ[q, q⁻¹]`. -/
def qL : laurentRing := ⟨𝕢, Algebra.subset_adjoin (by simp)⟩

@[simp] theorem coe_qL : (qL : ℚ⟦X⟧) = 𝕢 := rfl

/-- `q` has constant term `1`. -/
theorem constantCoeff_qUnit_zpow (i : ℤ) : constantCoeff ((qUnit ^ i : ℚ⟦X⟧ˣ) : ℚ⟦X⟧) = 1 := by
  let f : ℚ⟦X⟧ →* ℚ := (constantCoeff : ℚ⟦X⟧ →+* ℚ).toMonoidHom
  have hv : constantCoeff 𝕧 = 1 := by
    show constantCoeff (rescale (1 / 2 : ℚ) (exp ℚ)) = 1
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_rescale, coeff_exp]
    norm_num
  have h1 : Units.map f qUnit = 1 := Units.ext (by
    simp [f, qUnit, Units.val_pow_eq_pow_val, hv])
  calc constantCoeff ((qUnit ^ i : ℚ⟦X⟧ˣ) : ℚ⟦X⟧) = ((Units.map f (qUnit ^ i) : ℚˣ) : ℚ) := rfl
    _ = 1 := by rw [map_zpow, h1, one_zpow, Units.val_one]

/-- `{i}_q` has no constant term. -/
theorem constantCoeff_qNum (i : ℤ) : constantCoeff (qNum qUnit i : ℚ⟦X⟧) = 0 := by
  rw [qNum, map_sub, constantCoeff_qUnit_zpow, map_one, sub_self]

/-- `hⁿ ∣ {i}_{q,n}`. -/
theorem X_pow_dvd_qFallingProd (i : ℤ) (n : ℕ) : (X : ℚ⟦X⟧) ^ n ∣ qFallingProd qUnit i n := by
  have h : (X : ℚ⟦X⟧) ^ n = ∏ _k ∈ range n, X := by simp
  rw [h, qFallingProd]
  exact prod_dvd_prod_of_dvd _ _ fun k _ => X_dvd_iff.2 (constantCoeff_qNum _)

/-- `{i}_{q,n} = ∏_{k<n} (q^{i-k} - 1)` for `n ≤ i`. -/
theorem qFallingProd_nat (i n : ℕ) (h : n ≤ i) :
    qFallingProd qUnit (i : ℤ) n = ∏ k ∈ range n, (𝕢 ^ (i - k) - 1) := by
  refine prod_congr rfl fun k hk => ?_
  rw [qNum, ← Nat.cast_sub (by simp at hk; omega), zpow_natCast, Units.val_pow_eq_pow_val]

/-- `{2m+3}_{q,m+2} = {2m+1}_{q,m+1} (q^{2m+3} - 1)(q^{m+1} + 1)`. -/
theorem qFallingProd_step (m : ℕ) :
    qFallingProd qUnit ((2 * (m + 1) + 1 : ℕ) : ℤ) (m + 1 + 1) =
      qFallingProd qUnit ((2 * m + 1 : ℕ) : ℤ) (m + 1) *
        ((𝕢 ^ (2 * m + 3) - 1) * (𝕢 ^ (m + 1) + 1)) := by
  rw [qFallingProd_nat _ _ (by omega), qFallingProd_nat _ _ (by omega)]
  conv_lhs => rw [prod_range_succ', prod_range_succ']
  conv_rhs => rw [prod_range_succ]
  have hc : ∏ k ∈ range m, (𝕢 ^ (2 * (m + 1) + 1 - (k + 1 + 1)) - 1) =
      ∏ k ∈ range m, (𝕢 ^ (2 * m + 1 - k) - 1) :=
    prod_congr rfl fun k _ => by congr 2; omega
  rw [hc, show 2 * (m + 1) + 1 - (0 + 1) = 2 * m + 2 by omega,
    show 2 * (m + 1) + 1 - 0 = 2 * m + 3 by omega, show 2 * m + 1 - m = m + 1 by omega]
  ring

/-- Elements of `ℤ[q, q⁻¹]` have integral constant term. -/
theorem constantCoeff_int_of_mem_laurentRing {f : ℚ⟦X⟧} (hf : f ∈ laurentRing) :
    ∃ z : ℤ, constantCoeff f = z := by
  induction hf using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with rfl | rfl
    · exact ⟨1, by simpa using constantCoeff_qUnit_zpow 1⟩
    · exact ⟨1, by simpa using constantCoeff_qUnit_zpow (-1)⟩
  | algebraMap r => exact ⟨r, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨a, ha⟩ := hx
    obtain ⟨b, hb⟩ := hy
    exact ⟨a + b, by simp [ha, hb]⟩
  | mul x y _ _ hx hy =>
    obtain ⟨a, ha⟩ := hx
    obtain ⟨b, hb⟩ := hy
    exact ⟨a * b, by simp [ha, hb]⟩

/-- Non-instance: `1 = σ_0` does not satisfy the `F_1` condition, since `{3}_{q,2}/{1}_{q,1}` is
not a unit (it vanishes at `q = 1`). Catches the inverted divisor `{2k+1}_{q,k+1}/{2m+1}_{q,m+1}`
and a condition imposed only for `k ≥ m`.
Catalogue: qt-def-filtration-f-m-z-u-q-ev. -/
theorem single_one_not_mem_coeffs_one :
    Finsupp.single 0 (1 : laurentRing) ∉ evenCenterFiltrationCoeffs 1 := by
  intro h
  obtain ⟨b, hb⟩ := h 0 (by norm_num)
  have h3 : (X : ℚ⟦X⟧) ^ 2 ∣ ((Finsupp.single 0 (1 : laurentRing) 0 : laurentRing) : ℚ⟦X⟧) *
      qFallingProd qUnit ((2 * 0 + 1 : ℕ) : ℤ) (0 + 1) := by
    rw [hb]
    exact dvd_mul_of_dvd_right (X_pow_dvd_qFallingProd _ _) _
  rw [qFallingProd_nat _ _ (by norm_num)] at h3
  simp only [Finsupp.single_eq_same, OneMemClass.coe_one, one_mul, zero_add, range_one,
    prod_singleton, mul_zero, Nat.sub_zero, pow_one] at h3
  have h4 := X_pow_dvd_iff.1 h3 1 (by norm_num)
  have hq : coeff 1 𝕢 = 1 := by
    rw [qUnit, Units.val_pow_eq_pow_val, sq]
    show coeff 1 (rescale (1 / 2 : ℚ) (exp ℚ) * rescale (1 / 2 : ℚ) (exp ℚ)) = 1
    rw [exp_mul_exp_eq_exp_add, coeff_rescale, coeff_exp]
    norm_num
  simp [hq] at h4

/-- The scalar `(q³ - 1)(q + 1) = {3}_{q,2}/{1}_{q,1}` (times `σ_0 = 1`) lies in `F_1`.
Catches dropping the division by `{2k+1}_{q,k+1}` and the index shift `σ_k ↦ σ_{k+1}`.
Catalogue: qt-def-filtration-f-m-z-u-q-ev. -/
theorem algebraMap_mem_evenCenterFiltration_one :
    algebraMap laurentRing (Subalgebra.center laurentRing UqEv) ((qL ^ 3 - 1) * (qL + 1)) ∈
      evenCenterFiltration 1 := by
  rw [evenCenterFiltration, Submodule.mem_comap, Submodule.mem_map]
  refine ⟨Finsupp.single 0 ((qL ^ 3 - 1) * (qL + 1)), fun k hk => ?_, ?_⟩
  · obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
    · refine ⟨1, ?_⟩
      rw [qFallingProd_nat _ _ (by norm_num), qFallingProd_nat _ _ (by norm_num)]
      simp only [Finsupp.single_eq_same, Subalgebra.coe_mul, Subalgebra.coe_sub,
        Subalgebra.coe_add, Subalgebra.coe_pow, OneMemClass.coe_one, coe_qL, prod_range_succ,
        prod_range_zero, one_mul]
      norm_num
      ring
    · exact ⟨0, by simp⟩
  · simp [casimirSigma_zero, Algebra.algebraMap_eq_smul_one]

/-- Degenerate (`m = 0`): `{1}_{q,1}/{1}_{q,1} = 1`, so `F_0` imposes no condition.
Catches dropping the division by `{2k+1}_{q,k+1}` (which would give `F_0 = {1}_q Z`).
Catalogue: qt-def-filtration-f-m-z-u-q-ev. -/
theorem evenCenterFiltrationCoeffs_zero : evenCenterFiltrationCoeffs 0 = ⊤ := by
  refine eq_top_iff.2 fun a _ => fun k hk => ⟨a 0, ?_⟩
  obtain rfl : k = 0 := by omega
  rfl

/-- Characterisation: the `F_m` form a descending filtration, `F_{m+1} ⊆ F_m`, because
`{2m+3}_{q,m+2} = {2m+1}_{q,m+1} (q^{2m+3} - 1)(q^{m+1} + 1)`. Catches the lengths
`{2m+1}_{q,m}` (then `F_2 ⊄ F_1`) and an ascending (inverted) divisor.
Catalogue: qt-def-filtration-f-m-z-u-q-ev. -/
theorem evenCenterFiltration_antitone : Antitone evenCenterFiltration := by
  refine antitone_nat_of_succ_le fun m => Submodule.comap_mono (Submodule.map_mono ?_)
  intro a ha k hk
  obtain ⟨b, hb⟩ := ha k (by omega)
  refine ⟨b * ((qL ^ (2 * m + 3) - 1) * (qL ^ (m + 1) + 1)), ?_⟩
  rw [hb, qFallingProd_step]
  simp only [Subalgebra.coe_mul, Subalgebra.coe_sub, Subalgebra.coe_add, Subalgebra.coe_pow,
    OneMemClass.coe_one, coe_qL]
  ring

/-- Characterisation: `ℤ[q, q⁻¹] ⊆ Ẑ[q]` (the `n = 0` term, `{0}_q! = 1`). Catches the index
shift `{n+1}_q!` (whose sums all vanish at `q = 1`).
Catalogue: qt-def-completed-even-center-z-q-ev. -/
theorem laurentRing_le_habiroSeries {f : ℚ⟦X⟧} (hf : f ∈ laurentRing) : f ∈ habiroSeries := by
  refine Exists.intro (fun n => if n = 0 then f else 0) ⟨fun n => ?_, fun p => ⟨1, fun M hM => ⟨0, ?_⟩⟩⟩
  · dsimp only
    split_ifs
    · exact ⟨⟨f, hf⟩, rfl⟩
    · exact zero_mem _
  · rw [smul_zero, eq_comm, sub_eq_zero, sum_eq_single 0 (fun n _ hn => by simp [hn])
      (fun h => absurd (mem_range.2 (by omega)) h)]
    simp [qFallingProd]

/-- Test (Kontsevich–Zagier series): `∑_n (q)_n` converges in `Ẑ[q]` — there is `f ∈ Ẑ[q]`
with `f ≡ ∑_{n<p} {n}_q! mod hᵖ` for all `p`. Catches `Ẑ[q]` replaced by `ℤ[q, q⁻¹]`
(finite sums).
Catalogue: qt-def-completed-even-center-z-q-ev. -/
theorem exists_kontsevichZagier :
    ∃ f ∈ habiroSeries, ∀ p : ℕ,
      (X : ℚ⟦X⟧) ^ p ∣ f - ∑ n ∈ range p, qFallingProd qUnit (n : ℤ) n := by
  obtain ⟨f, hf⟩ : ∃ f : ℚ⟦X⟧, ∀ j, coeff j f =
      coeff j (∑ n ∈ range (j + 1), qFallingProd qUnit (n : ℤ) n) :=
    ⟨mk _, fun j => coeff_mk _ _⟩
  have key : ∀ p M, p ≤ M →
      (X : ℚ⟦X⟧) ^ p ∣ f - ∑ n ∈ range M, qFallingProd qUnit (n : ℤ) n := by
    intro p M hM
    refine X_pow_dvd_iff.2 fun j hj => ?_
    rw [map_sub, hf, map_sum, map_sum, sub_eq_zero]
    refine sum_subset (range_subset_range.2 (by omega)) fun n _ hn => ?_
    exact X_pow_dvd_iff.1 (X_pow_dvd_qFallingProd _ _) j (by simp at hn; omega)
  refine ⟨f, Exists.intro (fun _ => 1) ⟨ fun _ => LinearMap.mem_range.2 ⟨1, by simp⟩,
    fun p => ⟨p, fun M hM => ?_⟩⟩, fun p => key p p le_rfl⟩
  obtain ⟨z, hz⟩ := key p M hM
  exact ⟨z, by simpa [smul_eq_mul] using hz.symm⟩

/-- Test (evaluation at `q = 1`, `Ẑ[q] → ℤ`): elements of `Ẑ[q]` have integral constant term.
Catches coefficients in `ℚ[[h]]` and a convergence condition without the factor `hᵖ`.
Catalogue: qt-def-completed-even-center-z-q-ev. -/
theorem constantCoeff_int_of_mem_habiroSeries {f : ℚ⟦X⟧} (hf : f ∈ habiroSeries) :
    ∃ z : ℤ, constantCoeff f = z := by
  obtain ⟨a, ha, hlim⟩ := hf
  obtain ⟨N, hN⟩ := hlim 1
  obtain ⟨z, hz⟩ := hN N le_rfl
  have hterm : ∀ n, ∃ w : ℤ, constantCoeff (a n • qFallingProd qUnit (n : ℤ) n) = w := by
    intro n
    obtain ⟨y, hy⟩ := LinearMap.mem_range.1 (ha n)
    have hy' : a n = (y : ℚ⟦X⟧) := hy.symm
    obtain ⟨w, hw⟩ := constantCoeff_int_of_mem_laurentRing y.2
    refine ⟨w * 0 ^ n, ?_⟩
    rw [hy', smul_eq_mul, map_mul, hw, qFallingProd, map_prod]
    simp only [constantCoeff_qNum, prod_const, card_range]
    rw [Int.cast_mul, Int.cast_pow, Int.cast_zero]
  choose w hw using hterm
  refine ⟨∑ n ∈ range N, w n, ?_⟩
  have h0 := congrArg constantCoeff hz
  rw [map_sub, map_sum] at h0
  simp only [hw] at h0
  simp at h0
  push_cast
  linarith

/-- Characterisation: `Ẑ[q] ⊆ Z(Û_q^{ev})` (the `n = 0` term, `σ_0 = 1`). Catches the
coefficient ring `ℤ[q, q⁻¹]` in place of `Ẑ[q]`.
Catalogue: qt-def-completed-even-center-z-q-ev. -/
theorem algebraMap_mem_completedEvenCenter {f : ℚ⟦X⟧} (hf : f ∈ habiroSeries) :
    algebraMap ℚ⟦X⟧ Uh f ∈ completedEvenCenter := by
  refine Exists.intro (fun n => if n = 0 then f else 0) ⟨fun n => ?_, fun p => ⟨1, fun M hM => ⟨0, ?_⟩⟩⟩
  · dsimp only
    split_ifs
    · exact hf
    · exact zero_mem _
  · rw [smul_zero, eq_comm, sub_eq_zero, sum_eq_single 0 (fun n _ hn => by simp [hn])
      (fun h => absurd (mem_range.2 (by omega)) h)]
    simp [casimirSigma_zero, Algebra.algebraMap_eq_smul_one]

/-- Test (the trivial representation at `q = 1`): for `x ∈ Z(Û_q^{ev})`, `ε(x) ∈ Ẑ[q]`
(`ε(σ_n) = 0` for `n ≥ 1`) has integral constant term. Catches coefficients in `ℚ[[h]]`.
Catalogue: qt-def-completed-even-center-z-q-ev. -/
theorem constantCoeff_augQuot_int_of_mem_completedEvenCenter {x : Uh}
    (hx : x ∈ completedEvenCenter) : ∃ z : ℤ, constantCoeff (augQuot 1 x) = z := by
  obtain ⟨a, ha, hlim⟩ := hx
  obtain ⟨N, hN⟩ := hlim 1
  obtain ⟨z, hz⟩ := hN (max N 1) (le_max_left _ _)
  obtain ⟨w, hw⟩ := constantCoeff_int_of_mem_habiroSeries (ha 0)
  refine ⟨w, ?_⟩
  have hs : ∀ n ∈ range (max N 1), n ≠ 0 →
      constantCoeff (augQuot 1 (a n • casimirSigma n)) = 0 := by
    intro n _ hn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    rw [map_smul, augQuot_casimirSigma_succ, smul_zero, map_zero]
  have h0 := congrArg (fun y => constantCoeff (augQuot 1 y)) hz
  simp only [map_sub, map_sum] at h0
  rw [sum_eq_single 0 hs (fun h => absurd (mem_range.2 (by omega)) h)] at h0
  simp [casimirSigma_zero, hw] at h0
  linarith

/-- Non-instance: `1/2 ∉ Z(Û_q^{ev})`. Catches coefficients in `ℚ[[h]]` (Habiro's completion
of `U_h` rather than of `U_q`).
Catalogue: qt-def-completed-even-center-z-q-ev. -/
theorem algebraMap_half_not_mem_completedEvenCenter :
    algebraMap ℚ⟦X⟧ Uh (C (1 / 2 : ℚ)) ∉ completedEvenCenter := by
  intro h
  obtain ⟨w, hw⟩ := constantCoeff_augQuot_int_of_mem_completedEvenCenter h
  rw [AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply, constantCoeff_C] at hw
  have h2 : ((1 : ℤ) : ℚ) = ((2 * w : ℤ) : ℚ) := by push_cast; rw [← hw]; norm_num
  have h3 : (1 : ℤ) = 2 * w := by exact_mod_cast h2
  omega

end SlTwoEvenCenter.Sanity

end
