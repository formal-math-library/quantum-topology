import Canon.RepresentationTheory.QuantumGroup.SlTwo.Braided.Widening.Agreement


noncomputable section

namespace SlTwoBraided.FurtherChecks

open PowerSeries QuantumSl2 Finset

variable {n : ℕ}

theorem series_eq_partialSum_add (f : (Words n)⟦X⟧) (N : ℕ) :
    f = ∑ k ∈ range N, C (coeff k f) * X ^ k + X ^ N * mk fun k => coeff (k + N) f := by
  ext d
  rw [map_add, map_sum, coeff_X_pow_mul']
  simp only [coeff_C_mul_X_pow, Finset.sum_ite_eq, Finset.mem_range, coeff_mk]
  split_ifs with h1 h2 h2 <;>
    first | omega | (simp only [Nat.sub_add_cancel ‹N ≤ d›]; simp) | simp

theorem mk_eq_partialSum_add (f : (Words n)⟦X⟧) (N : ℕ) : ∃ z : TensorPower n,
    RingQuot.mkAlgHom ℚ⟦X⟧ _ f = ∑ k ∈ range N, (X ^ k : ℚ⟦X⟧) •
      RingQuot.mkAlgHom ℚ⟦X⟧ _ (C (coeff k f)) + (X ^ N : ℚ⟦X⟧) • z := by
  refine ⟨RingQuot.mkAlgHom ℚ⟦X⟧ _ (mk fun k => coeff (k + N) f), ?_⟩
  have hX : ∀ k, (X ^ k : (Words n)⟦X⟧) = algebraMap ℚ⟦X⟧ _ (X ^ k) := fun k => by
    rw [map_pow, SlTwoBraided.Agreement.algebraMap_X]
  conv_lhs => rw [series_eq_partialSum_add f N]
  simp only [map_add, map_sum, hX, ← Algebra.commutes, ← Algebra.smul_def, map_smul]

theorem gen_H_mul_K (i : Fin n) : gen i .H * K i = K i * gen i .H := by
  rw [gen, K, ← map_mul, ← map_mul]
  congr 1
  ext k
  rw [wordGen, coeff_C_mul, coeff_mul_C, wordExpH, coeff_mk, mul_smul_comm, smul_mul_assoc,
    ← pow_succ', ← pow_succ]

theorem vUnit_sq : (vUnit : ℚ⟦X⟧) ^ 2 = exp ℚ := by
  rw [pow_two, show (vUnit : ℚ⟦X⟧) = rescale (1 / 2 : ℚ) (exp ℚ) from rfl,
    exp_mul_exp_eq_exp_add]
  norm_num [rescale_one]

theorem expCoeff_shift {k j : ℕ} (hj : j ≤ k) :
    ((-1 / 2 : ℚ) ^ k / k.factorial) * ((-2 : ℚ) ^ (k - j) * (k.choose j : ℚ)) =
      (1 / ((k - j).factorial : ℚ)) * ((-1 / 2 : ℚ) ^ j / j.factorial) := by
  obtain ⟨d, rfl⟩ : ∃ d, k = j + d := ⟨k - j, by omega⟩
  rw [Nat.add_sub_cancel_left]
  have hf : ((j + d).factorial : ℚ) = ((j + d).choose j : ℚ) * j.factorial * d.factorial := by
    have := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right j d)
    rw [Nat.add_sub_cancel_left] at this
    exact_mod_cast this.symm
  have hc : ((j + d).choose j : ℚ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (Nat.le_add_right j d)).ne'
  have hd : ((-1 / 2 : ℚ) ^ (j + d)) * (-2 : ℚ) ^ d = (-1 / 2 : ℚ) ^ j := by
    rw [pow_add, mul_assoc, ← mul_pow]; norm_num
  rw [hf, ← hd]
  field_simp

theorem gen_E_mul_Kinv (i : Fin n) :
    gen i .E * Kinv i = ((vUnit : ℚ⟦X⟧) ^ 2) • (Kinv i * gen i .E) := by
  rw [Algebra.smul_def, gen, Kinv, ← map_mul, ← map_mul, ← AlgHom.commutes
    (RingQuot.mkAlgHom ℚ⟦X⟧ _), ← map_mul]
  refine RingQuot.mkAlgHom_rel ℚ⟦X⟧
    (SlTwoBraided.Agreement.mem_relationIdeal_of_coeff fun k => ?_)
  set J := TwoSidedIdeal.span (relations n)
  let π : Words n →+* J.ringCon.Quotient := J.ringCon.mk'.comp C
  have hπ : ∀ w : Words n, (C w : (Words n)⟦X⟧) ∈ J ↔ π w = 0 := fun w => by
    rw [← RingCon.coe_zero (c := J.ringCon)]
    show _ ↔ ((C w : (Words n)⟦X⟧) : J.ringCon.Quotient) = ((0 : (Words n)⟦X⟧) : _)
    rw [RingCon.eq, TwoSidedIdeal.rel_iff, sub_zero]
  set e := π (FreeAlgebra.ι ℚ (i, Generator.E))
  set h := π (FreeAlgebra.ι ℚ (i, Generator.H))
  let ρ : ℚ →+* J.ringCon.Quotient := π.comp (algebraMap ℚ (Words n))
  have hρ : ∀ (r : ℚ) (w : Words n), Commute (ρ r) (π w) := fun r w =>
    (Algebra.commute_algebraMap_left r w).map π
  have heh : e * h = (h + ρ (-2)) * e := by
    have hr : (wordGen i .H * wordGen i .E - wordGen i .E * wordGen i .H - 2 * wordGen i .E :
        (Words n)⟦X⟧) ∈ J := TwoSidedIdeal.subset_span (Or.inl ⟨i, Or.inl rfl⟩)
    rw [show (wordGen i .H * wordGen i .E - wordGen i .E * wordGen i .H - 2 * wordGen i .E :
        (Words n)⟦X⟧) = C (FreeAlgebra.ι ℚ (i, Generator.H) * FreeAlgebra.ι ℚ (i, Generator.E) -
          FreeAlgebra.ι ℚ (i, Generator.E) * FreeAlgebra.ι ℚ (i, Generator.H) -
            2 * FreeAlgebra.ι ℚ (i, Generator.E)) by
        simp only [wordGen, map_sub, map_mul, map_ofNat], hπ] at hr
    simp only [map_sub, map_mul, map_ofNat] at hr
    rw [map_neg, map_ofNat, add_mul, neg_mul]
    rw [sub_sub, sub_eq_zero] at hr
    rw [hr]; abel
  have hpow : ∀ m : ℕ, e * h ^ m = (h + ρ (-2)) ^ m * e := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ, ← mul_assoc, ih, mul_assoc, heh, ← mul_assoc, ← pow_succ]
  have hρdef : ∀ r : ℚ, π (algebraMap ℚ (Words n) r) = ρ r := fun _ => rfl
  have key : ∀ (r : ℚ) (m : ℕ), h ^ m * ρ r = ρ r * h ^ m := fun r m =>
    ((hρ r _).pow_right m).eq.symm
  rw [hπ, map_sub, wordGen, coeff_C_mul, RingHom.algebraMap_toAlgebra', coeff_mul, map_sub,
    sub_eq_zero, map_mul, map_sum]
  simp only [coeff_map, coeff_mul_C, wordExpH, coeff_mk, vUnit_sq, coeff_exp,
    Algebra.algebraMap_self, RingHom.id_apply, Algebra.smul_def, map_mul, map_pow, hρdef]
  rw [← mul_assoc, (hρ _ _).symm.eq, mul_assoc, hpow,
    (Commute.add_pow ((hρ _ _).symm : Commute h (ρ (-2))) k), Finset.sum_mul, Finset.mul_sum,
    ← Finset.Nat.sum_antidiagonal_swap, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hmk : m ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hm)
  simp only [Prod.swap_prod_mk]
  have hcomb : ∀ x y : ℚ, ρ x * (ρ y * h ^ m * e) = ρ (x * y) * (h ^ m * e) := fun x y => by
    rw [map_mul]; simp only [mul_assoc]
  rw [← map_natCast ρ, ← map_pow ρ, mul_assoc (h ^ m), ← map_mul, key, hcomb, hcomb,
    expCoeff_shift hmk]

theorem gen_E_pow_mul_Kinv (i : Fin n) (m : ℕ) :
    gen i .E ^ m * Kinv i = (((vUnit : ℚ⟦X⟧) ^ 2) ^ m) • (Kinv i * gen i .E ^ m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', mul_assoc, ih, mul_smul_comm, ← mul_assoc, gen_E_mul_Kinv, smul_mul_assoc,
      smul_smul, mul_assoc, ← pow_succ]

theorem neg_Kinv_mul_E_pow (i : Fin n) (m : ℕ) :
    (-(Kinv i * gen i .E)) ^ m =
      ((-1) ^ m * ((vUnit : ℚ⟦X⟧) ^ 2) ^ m.choose 2) • (Kinv i ^ m * gen i .E ^ m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hZ : Kinv i ^ m * (Kinv i * gen i .E ^ m * gen i .E) =
        Kinv i ^ (m + 1) * gen i .E ^ (m + 1) := by
      simp only [pow_succ, mul_assoc]
    have hc : (m + 1).choose 2 = m.choose 2 + m := by
      rw [show (2 : ℕ) = 1 + 1 from rfl, Nat.choose_succ_succ', Nat.choose_one_right, add_comm]
    have hW : Kinv i ^ m * gen i .E ^ m * (Kinv i * gen i .E) =
        (((vUnit : ℚ⟦X⟧) ^ 2) ^ m) • (Kinv i ^ (m + 1) * gen i .E ^ (m + 1)) := by
      rw [mul_assoc (Kinv i ^ m), ← mul_assoc (gen i .E ^ m), gen_E_pow_mul_Kinv, smul_mul_assoc,
        mul_smul_comm, hZ]
    rw [pow_succ, ih, smul_mul_assoc]
    calc _ = ((-1) ^ m * ((vUnit : ℚ⟦X⟧) ^ 2) ^ m.choose 2) •
          -(Kinv i ^ m * gen i .E ^ m * (Kinv i * gen i .E)) :=
        congrArg (fun x => ((-1) ^ m * ((vUnit : ℚ⟦X⟧) ^ 2) ^ m.choose 2) • x)
          (mul_neg (Kinv i ^ m * gen i .E ^ m) (Kinv i * gen i .E))
      _ = -(((-1) ^ m * ((vUnit : ℚ⟦X⟧) ^ 2) ^ m.choose 2) •
          (((vUnit : ℚ⟦X⟧) ^ 2) ^ m) • (Kinv i ^ (m + 1) * gen i .E ^ (m + 1))) := by
        rw [hW]; exact smul_neg _ _
      _ = (-(((-1) ^ m * ((vUnit : ℚ⟦X⟧) ^ 2) ^ m.choose 2) * ((vUnit : ℚ⟦X⟧) ^ 2) ^ m)) •
          (Kinv i ^ (m + 1) * gen i .E ^ (m + 1)) := by
        rw [smul_smul]; exact (neg_smul _ _).symm
      _ = _ := by
        rw [hc]
        congr 1
        ring

theorem mk_C_smul (q : ℚ) (w : Words n) :
    (RingQuot.mkAlgHom ℚ⟦X⟧ _ (C (q • w) : (Words n)⟦X⟧) : TensorPower n) =
      (C q : ℚ⟦X⟧) • (RingQuot.mkAlgHom ℚ⟦X⟧ _ (C w : (Words n)⟦X⟧) : TensorPower n) := by
  have hC : (C (algebraMap ℚ (Words n) q) : (Words n)⟦X⟧) = algebraMap ℚ⟦X⟧ _ (C q) := by
    rw [RingHom.algebraMap_toAlgebra', map_C]
  rw [Algebra.smul_def, map_mul, hC, map_mul, AlgHom.commutes, ← Algebra.smul_def]

theorem mk_C_HH_pow (i : Fin n) (k : ℕ) :
    (RingQuot.mkAlgHom ℚ⟦X⟧ _ (C ((FreeAlgebra.ι ℚ (i, Generator.H) *
      FreeAlgebra.ι ℚ (i, Generator.H)) ^ k) : (Words n)⟦X⟧) : TensorPower n) =
      (gen i .H * gen i .H) ^ k := by
  rw [map_pow, map_mul, map_pow, map_mul]
  rfl

theorem bimod_H_pow (S : HopfStructure) (k : ℕ) (y : Uh) :
    S.bimod (gen 0 .H ^ k * gen 1 .H ^ k) y = gen 0 .H ^ k * (y * (-gen 0 .H) ^ k) := by
  rw [map_mul, map_pow, map_pow, S.bimod_left, S.bimod_right, S.antipode_H,
    LinearMap.pow_mulLeft, LinearMap.pow_mulRight, Module.End.mul_apply,
    LinearMap.mulLeft_apply, LinearMap.mulRight_apply, MulOpposite.unop_op]

theorem bimod_FE_pow (S : HopfStructure) (m : ℕ) (y : Uh) :
    S.bimod (gen 0 .F ^ m * gen 1 .E ^ m) y = gen 0 .F ^ m * y * (-(Kinv 0 * gen 0 .E)) ^ m := by
  rw [map_mul, map_pow, map_pow, S.bimod_left, S.bimod_right, S.antipode_E,
    LinearMap.pow_mulLeft, LinearMap.pow_mulRight, Module.End.mul_apply,
    LinearMap.mulLeft_apply, LinearMap.mulRight_apply, MulOpposite.unop_op, mul_assoc]

theorem bimod_cartanWord_K (S : HopfStructure) (s : ℚ) (N : ℕ) : ∃ z : Uh,
    S.bimod (RingQuot.mkAlgHom ℚ⟦X⟧ _ (cartanWord (0 : Fin 2) 1 s)) (K 0) =
      RingQuot.mkAlgHom ℚ⟦X⟧ _ (cartanWord (0 : Fin 1) 0 (-s)) * K 0 +
        (X ^ N : ℚ⟦X⟧) • z := by
  obtain ⟨z₁, hz₁⟩ := mk_eq_partialSum_add (cartanWord (0 : Fin 2) 1 s) N
  obtain ⟨z₂, hz₂⟩ := mk_eq_partialSum_add (cartanWord (0 : Fin 1) 0 (-s)) N
  have hc : Commute (K 0 : Uh) (gen 0 .H) :=
    (show Commute (gen (0 : Fin 1) .H) (K 0) from gen_H_mul_K 0).symm
  have hterm : ∀ k : ℕ, S.bimod ((X ^ k : ℚ⟦X⟧) • RingQuot.mkAlgHom ℚ⟦X⟧ _
      (C (coeff k (cartanWord (0 : Fin 2) 1 s)))) (K 0) =
      ((X ^ k : ℚ⟦X⟧) • RingQuot.mkAlgHom ℚ⟦X⟧ _
        (C (coeff k (cartanWord (0 : Fin 1) 0 (-s))))) * K 0 := fun k => by
    simp only [cartanWord, coeff_mk, mk_C_smul, mk_C_HH_pow,
      SlTwoBraided.Agreement.mk_H_mul_H_pow (show (0 : Fin 2) ≠ 1 by decide), map_smul,
      LinearMap.smul_apply, bimod_H_pow, smul_mul_assoc]
    congr 1
    have hnegH : (-gen (0 : Fin 1) .H) = (-1 : ℚ⟦X⟧) • gen 0 .H := (neg_one_smul _ _).symm
    rw [hnegH, smul_pow, mul_smul_comm, mul_smul_comm, neg_pow s, mul_div_assoc, map_mul,
      mul_smul, map_pow, map_neg, map_one, smul_comm ((-1 : ℚ⟦X⟧) ^ k)]
    congr 2
    rw [(hc.pow_right k).eq, (Commute.refl (gen (0 : Fin 1) .H)).mul_pow, mul_assoc]
  refine ⟨S.bimod z₁ (K 0) - z₂ * K 0, ?_⟩
  rw [hz₁, hz₂, map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, map_sum,
    LinearMap.sum_apply, add_mul, Finset.sum_mul, smul_mul_assoc, smul_sub]
  simp only [hterm]
  abel

theorem mk_X_pow_mul (w : (Words n)⟦X⟧) (N : ℕ) :
    (RingQuot.mkAlgHom ℚ⟦X⟧ _ (X ^ N * w) : TensorPower n) =
      (X ^ N : ℚ⟦X⟧) • RingQuot.mkAlgHom ℚ⟦X⟧ _ w := by
  rw [show (X ^ N : (Words n)⟦X⟧) = algebraMap ℚ⟦X⟧ _ (X ^ N) by
    rw [map_pow, SlTwoBraided.Agreement.algebraMap_X], ← Algebra.smul_def, map_smul]

theorem mk_C_FE_pow (i j : Fin n) (m : ℕ) :
    (RingQuot.mkAlgHom ℚ⟦X⟧ _ (C (FreeAlgebra.ι ℚ (i, Generator.F) ^ m *
      FreeAlgebra.ι ℚ (j, Generator.E) ^ m) : (Words n)⟦X⟧) : TensorPower n) =
      gen i .F ^ m * gen j .E ^ m := by
  rw [map_mul, map_pow, map_pow, map_mul, map_pow, map_pow]
  rfl

theorem bimod_thetaWord (S : HopfStructure) (c : ℕ → ℚ⟦X⟧) (hc : ∀ m, (X : ℚ⟦X⟧) ^ m ∣ c m)
    (y : Uh) (N : ℕ) : ∃ z : Uh,
    S.bimod (RingQuot.mkAlgHom ℚ⟦X⟧ _ (thetaWord c (0 : Fin 2) 1)) y =
      ∑ m ∈ range N, c m • (gen 0 .F ^ m * y * (-(Kinv 0 * gen 0 .E)) ^ m) +
        (X ^ N : ℚ⟦X⟧) • z := by
  cases N with
  | zero => exact ⟨S.bimod (RingQuot.mkAlgHom ℚ⟦X⟧ _ (thetaWord c (0 : Fin 2) 1)) y, by simp⟩
  | succ M =>
    obtain ⟨w, hw⟩ := SlTwoBraided.Agreement.X_pow_dvd_thetaWord_sub c hc (0 : Fin 2) 1 M
    refine ⟨S.bimod (RingQuot.mkAlgHom ℚ⟦X⟧ _ w) y, ?_⟩
    rw [show thetaWord c (0 : Fin 2) 1 = ∑ m ∈ range (M + 1), c m •
      (C (FreeAlgebra.ι ℚ ((0 : Fin 2), Generator.F) ^ m *
        FreeAlgebra.ι ℚ ((1 : Fin 2), Generator.E) ^ m) : (Words 2)⟦X⟧) + X ^ (M + 1) * w by
      rw [← hw]; abel]
    simp only [map_add, map_sum, map_smul, mk_X_pow_mul, LinearMap.add_apply, LinearMap.sum_apply,
      LinearMap.smul_apply, mk_C_FE_pow, bimod_FE_pow]

theorem thetaInvCoeff_mul_sign (m : ℕ) :
    thetaInvCoeff m * ((-1) ^ m * ((vUnit : ℚ⟦X⟧) ^ 2) ^ m.choose 2) = thetaCoeff m := by
  rw [thetaInvCoeff, thetaCoeff, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val]
  have h1 : ((-1 : ℚ⟦X⟧) ^ m) * (-1) ^ m = 1 := by rw [← mul_pow]; norm_num
  have h2 : ((vUnit⁻¹ : ℚ⟦X⟧ˣ) : ℚ⟦X⟧) ^ m.choose 2 * (vUnit : ℚ⟦X⟧) ^ m.choose 2 = 1 := by
    rw [← mul_pow, Units.inv_mul, one_pow]
  calc _ = ((-1 : ℚ⟦X⟧) ^ m * (-1) ^ m) *
        (((vUnit⁻¹ : ℚ⟦X⟧ˣ) : ℚ⟦X⟧) ^ m.choose 2 * (vUnit : ℚ⟦X⟧) ^ m.choose 2) *
        ((vUnit : ℚ⟦X⟧) ^ m.choose 2 * vDiff ^ m * (balancedFactorial vUnit m)⁻¹) := by ring
    _ = _ := by rw [h1, h2, one_mul, one_mul]

theorem ribbonElementInv_closed (S : HopfStructure) (N : ℕ) : ∃ z : Uh,
    S.ribbonElementInv = ∑ m ∈ Finset.range N, thetaCoeff m •
      (gen 0 .F ^ m * RingQuot.mkAlgHom ℚ⟦X⟧ _ (cartanWord (0 : Fin 1) 0 (1 / 4)) * K 0 *
        Kinv 0 ^ m * gen 0 .E ^ m) + (X ^ N : ℚ⟦X⟧) • z := by
  obtain ⟨z₁, hz₁⟩ := bimod_cartanWord_K S (-1 / 4) N
  rw [show (-(-1 / 4 : ℚ)) = 1 / 4 by norm_num] at hz₁
  obtain ⟨z₂, hz₂⟩ := bimod_thetaWord S thetaInvCoeff
    SlTwoBraided.Agreement.X_pow_dvd_thetaInvCoeff
    (RingQuot.mkAlgHom ℚ⟦X⟧ _ (cartanWord (0 : Fin 1) 0 (1 / 4)) * K 0 + (X ^ N : ℚ⟦X⟧) • z₁) N
  refine ⟨∑ m ∈ range N, thetaInvCoeff m •
    (gen 0 .F ^ m * z₁ * (-(Kinv 0 * gen 0 .E)) ^ m) + z₂, ?_⟩
  have hr : S.ribbonElementInv = S.bimod (RingQuot.mkAlgHom ℚ⟦X⟧ _
      (thetaWord thetaInvCoeff (0 : Fin 2) 1))
      (S.bimod (RingQuot.mkAlgHom ℚ⟦X⟧ _ (cartanWord (0 : Fin 2) 1 (-1 / 4))) (K 0)) := by
    rw [HopfStructure.ribbonElementInv, rMatrixInv, rMatrixInvWord, map_mul, map_mul,
      Module.End.mul_apply]
  rw [hr, hz₁, hz₂, smul_add, ← add_assoc]
  congr 1
  rw [Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [mul_add, add_mul, smul_add]
  congr 1
  · rw [neg_Kinv_mul_E_pow, mul_smul_comm, smul_smul, thetaInvCoeff_mul_sign]
    simp only [mul_assoc]
  · rw [mul_smul_comm (X ^ N : ℚ⟦X⟧) (gen 0 .F ^ m) z₁, smul_mul_assoc, smul_comm]

end SlTwoBraided.FurtherChecks

end
