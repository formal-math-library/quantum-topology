import Canon.Other.Proofs.Lemmas.Algebra.MvPowerSeriesTwist
import Canon.Other.Proofs.Lemmas.QuantumGroup.RMatrixEveryParameter.Homogeneous
import Canon.Other.Proofs.Lemmas.QuantumGroup.RMatrixExistence

/-!
# Existence of the R-matrix at every parameter

On finite-dimensional modules of type one only finitely many parts of the quasi-R-matrix act, so
its series has a value, which is one plus a map raising the weights of the first factor; followed
by the scalar of the two weights it is the action of the R-matrix, and it is bijective.

## Main definitions

* `Canon.LusztigSpecialisation.seriesAction`: the value on `V ⊗ W` of a series over `U_A ⊗ U_A`.
* `Canon.LusztigSpecialisation.rMatrixOperator`: the R-matrix on a pair of modules of type one.

## Main statements

* `Canon.LusztigSpecialisation.isRMatrixAction_rMatrixOperator`
* `Canon.LusztigSpecialisation.bijective_rMatrixOperator`
-/

noncomputable section

open Finsupp TensorProduct

namespace Canon

open NegativeHalf (qVar_pow_ne_one)

namespace LusztigSpecialisation

variable {I : Type*} (D : CartanDatum I) {k : Type*} [Field k] [CharZero k] (ζ : kˣ)
  (V : Type*) [AddCommGroup V] [Module k V] [Module (LusztigSpecialisation D ζ) V]
  [IsScalarTower k (LusztigSpecialisation D ζ) V]
  (W : Type*) [AddCommGroup W] [Module k W] [Module (LusztigSpecialisation D ζ) W]
  [IsScalarTower k (LusztigSpecialisation D ζ) W]

/-- The coefficients of a series, acting on `V ⊗ W`. -/
def seriesCoeff (φ : MvPowerSeries I (lusztigForm D ⊗[LaurentPolynomial ℚ] lusztigForm D))
    (n : I →₀ ℕ) : Module.End k (V ⊗[k] W) :=
  pairAction D ζ V W (MvPowerSeries.coeff n φ)

/-- The value of a series on `V ⊗ W`: the sum of the actions of its coefficients, of use when
finitely many of them act non-trivially. -/
def seriesAction (φ : MvPowerSeries I (lusztigForm D ⊗[LaurentPolynomial ℚ] lusztigForm D)) :
    Module.End k (V ⊗[k] W) :=
  ∑ᶠ n, seriesCoeff D ζ V W φ n

variable {D ζ V W}
  {φ ψ : MvPowerSeries I (lusztigForm D ⊗[LaurentPolynomial ℚ] lusztigForm D)}

/-- The value of a product is the product of the values. -/
lemma seriesAction_mul (hφ : (Function.support (seriesCoeff D ζ V W φ)).Finite)
    (hψ : (Function.support (seriesCoeff D ζ V W ψ)).Finite) :
    seriesAction D ζ V W (φ * ψ) = seriesAction D ζ V W φ * seriesAction D ζ V W ψ :=
  finsum_map_coeff_mul (pairAction D ζ V W) hφ hψ

/-- A finite sum of monomials has finitely many acting coefficients. -/
lemma finite_seriesCoeff_sum_monomial {ι : Type*} (S : Finset ι) (n : ι → I →₀ ℕ)
    (a : ι → lusztigForm D ⊗[LaurentPolynomial ℚ] lusztigForm D) :
    (Function.support (seriesCoeff D ζ V W (∑ j ∈ S, MvPowerSeries.monomial (n j)
      (a j)))).Finite := by
  classical
  refine (S.image n).finite_toSet.subset fun p hp => ?_
  rw [Function.mem_support, seriesCoeff, map_sum, map_sum] at hp
  obtain ⟨j, hj, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hp
  refine Finset.mem_coe.2 (Finset.mem_image.2 ⟨j, hj, ?_⟩)
  by_contra h
  exact hne (by rw [MvPowerSeries.coeff_monomial, if_neg (Ne.symm h), map_zero])

/-- The value of a finite sum of monomials. -/
lemma seriesAction_sum_monomial {ι : Type*} (S : Finset ι) (n : ι → I →₀ ℕ)
    (a : ι → lusztigForm D ⊗[LaurentPolynomial ℚ] lusztigForm D) :
    seriesAction D ζ V W (∑ j ∈ S, MvPowerSeries.monomial (n j) (a j)) =
      pairAction D ζ V W (∑ j ∈ S, a j) := by
  classical
  have h : ∀ j p, seriesCoeff D ζ V W (MvPowerSeries.monomial (n j) (a j)) p =
      if p = n j then pairAction D ζ V W (a j) else 0 := fun j p => by
    rw [seriesCoeff, MvPowerSeries.coeff_monomial]
    split_ifs <;> simp
  simp only [seriesAction, seriesCoeff, map_sum]
  rw [finsum_sum_comm]
  · exact Finset.sum_congr rfl fun j _ => (finsum_congr (h j)).trans
      ((finsum_eq_single _ (n j) fun p hp => if_neg hp).trans (if_pos rfl))
  · exact fun j _ => (Set.finite_singleton (n j)).subset fun p hp => by
      by_contra hne
      exact hp ((h j p).trans (if_neg hne))

section Monomials

variable (hD : D.IsFiniteType) {word : List I} (hw : D.IsReducedWord word)
  (m : Fin word.length → ℕ)

include hD hw

open QuantumGroup RootDatum.TriangularModel in
/-- The monomials in the `E`s are homogeneous of their degree. -/
lemma isHomogeneous_formMonomialE :
    IsHomogeneous D (formMonomialE D word m) (∑ r, m r • D.wordRoot word r) := by
  intro j
  obtain ⟨P, Q, h⟩ := exists_halfRootVectors qVar_pow_ne_one hD hw
  rw [coe_formMonomialE, rMatrixMonomialE, prod_ofFn_smul]
  rw [show (List.ofFn fun r => rootVectorE D.rootLattice qVar word r ^ m r).prod =
      posHom D qVar (List.ofFn fun r => P r ^ m r).prod from by
    simp [map_list_prod, List.map_ofFn, Function.comp_def, fun r => (h r).2.2.1]]
  rw [mul_smul_comm, K_mul_posHom,
    Pos.twist_of_mem (prod_pow_mem_degreePart P _ (fun r => (h r).1) m), map_smul,
    smul_mul_assoc, smul_mul_assoc, smul_comm, D.form_single_one_left,
    CartanDatum.weightLattice_rootHom_apply, zpow_mul, zpow_natCast]

open QuantumGroup RootDatum.TriangularModel in
/-- The monomials in the `F`s are homogeneous of minus their degree. -/
lemma isHomogeneous_formMonomialF :
    IsHomogeneous D (formMonomialF D word m) (-∑ r, m r • D.wordRoot word r) := by
  intro j
  obtain ⟨P, Q, h⟩ := exists_halfRootVectors qVar_pow_ne_one hD hw
  rw [coe_formMonomialF, rMatrixMonomialF, prod_ofFn_smul]
  rw [show (List.ofFn fun r => rootVectorF D.rootLattice qVar word r ^ m r).prod =
      negHom D qVar (List.ofFn fun r => Q r ^ m r).prod from by
    simp [map_list_prod, List.map_ofFn, Function.comp_def, fun r => (h r).2.2.2]]
  rw [mul_smul_comm, K_mul_negHom,
    Pos.twist_of_mem (prod_pow_mem_degreePart Q _ (fun r => (h r).2.1) m), map_smul,
    smul_mul_assoc, smul_mul_assoc, smul_comm, map_neg, LinearMap.neg_apply,
    D.form_single_one_left, map_neg, Pi.neg_apply,
    CartanDatum.weightLattice_rootHom_apply, ← mul_neg, zpow_mul, zpow_natCast]

/-- The degree of a monomial as a family of natural numbers. -/
lemma exists_natDegree (m : Fin word.length → ℕ) :
    ∃ n : I →₀ ℕ, n.mapRange Nat.cast Nat.cast_zero = ∑ r, m r • D.wordRoot word r := by
  refine ⟨(∑ r, m r • D.wordRoot word r).mapRange Int.toNat rfl, ?_⟩
  ext i
  simp only [Finsupp.mapRange_apply, Int.toNat_eq_max]
  rw [max_eq_left]
  rw [Finsupp.finsetSum_apply]
  exact Finset.sum_nonneg fun r _ => by
    rw [Finsupp.smul_apply]; exact nsmul_nonneg (hw.wordRoot_nonneg hD r i) _

end Monomials

variable [Fintype I] [FiniteDimensional k V] (hD : D.IsFiniteType) {word : List I}
  (hword : D.IsLongestWord word) (hV : IsTypeOne D ζ V)

include hD hword hV

omit [Fintype I] in
/-- Only finitely many monomials act non-trivially on a module. -/
lemma finite_setOf_formMonomialE_smul_ne_zero :
    {m : Fin word.length → ℕ | ∃ v : V, ofForm D ζ (formMonomialE D word m) • v ≠ 0}.Finite := by
  refine ((finite_setOf_shift (D := D) (ζ := ζ) (V := V) hD).biUnion fun δ _ =>
    QuantumGroup.finite_setOf_sum_wordRoot hD hword.1 δ).subset ?_
  rintro m ⟨v, hv⟩
  simp only [Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]
  refine ⟨_, ?_, rfl⟩
  by_contra hshift
  push Not at hshift
  exact hv (ofForm_smul_eq_zero_of_shift hV (isHomogeneous_formMonomialE hD hword.1 m) hshift v)

omit [FiniteDimensional k V] hV in
/-- The part of the series of each degree, on a tensor. -/
lemma seriesCoeff_formRSeries_apply (n : I →₀ ℕ) (v : V) (w : W) :
    seriesCoeff D ζ V W (lusztigForm.formRSeries D word) n (v ⊗ₜ w) =
      ∑ m ∈ (QuantumGroup.finite_setOf_sum_wordRoot hD hword.1
        (n.mapRange Nat.cast Nat.cast_zero)).toFinset,
        rMatrixCoefficient D ζ word m •
          ((ofForm D ζ (formMonomialE D word m) • v) ⊗ₜ[k]
            (ofForm D ζ (formMonomialF D word m) • w)) := by
  rw [seriesCoeff, MvPowerSeries.coeff_apply, lusztigForm.formRSeries,
    finsum_mem_eq_finite_toFinset_sum _ (QuantumGroup.finite_setOf_sum_wordRoot hD hword.1 _),
    map_sum, LinearMap.sum_apply]
  exact Finset.sum_congr rfl fun m _ => by
    rw [pairAction_smul, LinearMap.smul_apply, pairAction_tmul, evalLaurent_laurentRCoefficient]

/-- Only finitely many coefficients of the series of the quasi-R-matrix act on `V ⊗ W`. -/
lemma finite_seriesCoeff_formRSeries :
    (Function.support (seriesCoeff D ζ V W (lusztigForm.formRSeries D word))).Finite := by
  classical
  refine ((finite_setOf_formMonomialE_smul_ne_zero hD hword hV).image fun m =>
    (exists_natDegree hD hword.1 m).choose).subset fun n hn => ?_
  obtain ⟨v, w, hvw⟩ : ∃ v w,
      seriesCoeff D ζ V W (lusztigForm.formRSeries D word) n (v ⊗ₜ w) ≠ 0 := by
    by_contra! h
    exact hn (TensorProduct.ext' h)
  rw [seriesCoeff_formRSeries_apply hD hword] at hvw
  obtain ⟨m, hm, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hvw
  refine ⟨m, ⟨v, fun h0 => hne (by rw [h0, zero_tmul, smul_zero])⟩, ?_⟩
  refine Finsupp.mapRange_injective (Nat.cast : ℕ → ℤ) Nat.cast_zero Nat.cast_injective ?_
  rw [(exists_natDegree hD hword.1 m).choose_spec]
  exact (QuantumGroup.finite_setOf_sum_wordRoot hD hword.1 _).mem_toFinset.1 hm

/-- The value of the series of the quasi-R-matrix on a tensor. -/
lemma seriesAction_formRSeries_apply (v : V) (w : W) :
    (Function.support fun m => rMatrixCoefficient D ζ word m •
        ((ofForm D ζ (formMonomialE D word m) • v) ⊗ₜ[k]
          (ofForm D ζ (formMonomialF D word m) • w))).Finite ∧
      seriesAction D ζ V W (lusztigForm.formRSeries D word) (v ⊗ₜ w) =
        ∑ᶠ m, rMatrixCoefficient D ζ word m •
          ((ofForm D ζ (formMonomialE D word m) • v) ⊗ₜ[k]
            (ofForm D ζ (formMonomialF D word m) • w)) := by
  classical
  have hfin : (Function.support fun m => rMatrixCoefficient D ζ word m •
      ((ofForm D ζ (formMonomialE D word m) • v) ⊗ₜ[k]
        (ofForm D ζ (formMonomialF D word m) • w))).Finite :=
    (finite_setOf_formMonomialE_smul_ne_zero hD hword hV).subset fun m hm =>
      ⟨v, fun h0 => hm (by simp only; rw [h0, zero_tmul, smul_zero])⟩
  refine ⟨hfin, ?_⟩
  have hs := finite_seriesCoeff_formRSeries (W := W) hD hword hV
  have hinj := Finsupp.mapRange_injective (α := I) (Nat.cast : ℕ → ℤ) Nat.cast_zero
    Nat.cast_injective
  set A := hs.toFinset ∪ hfin.toFinset.image fun m => (exists_natDegree hD hword.1 m).choose
  rw [finsum_eq_sum_degree hD hword.1
      (B := A.image fun n => n.mapRange Nat.cast Nat.cast_zero) fun m hm => ?_,
    Finset.sum_image fun a _ b _ e => hinj e, seriesAction,
    finsum_eq_sum_of_support_subset _ (s := A) fun n hn => ?_, LinearMap.sum_apply]
  · exact Finset.sum_congr rfl fun n _ => seriesCoeff_formRSeries_apply hD hword n v w
  · exact Finset.mem_coe.2 (Finset.mem_union_left _ (hs.mem_toFinset.2 hn))
  · exact Finset.mem_image.2 ⟨_, Finset.mem_union_right _
      (Finset.mem_image_of_mem _ (hfin.mem_toFinset.2 hm)),
      (exists_natDegree hD hword.1 m).choose_spec⟩

/-- The value of the series of the quasi-R-matrix is bijective. -/
lemma bijective_seriesAction_formRSeries :
    Function.Bijective (seriesAction D ζ V W (lusztigForm.formRSeries D word)) := by
  classical
  set N := seriesAction D ζ V W (lusztigForm.formRSeries D word) - 1 with hN
  suffices h : IsNilpotent N by
    rw [show seriesAction D ζ V W (lusztigForm.formRSeries D word) = N + 1 from
      (sub_add_cancel _ _).symm]
    exact (Module.End.isUnit_iff _).1 h.isUnit_add_one
  -- a height that every non-zero degree of a monomial raises
  let ht : (I → ℤ) →+ ℤ := AddMonoidHom.mk'
    (fun μ => (D.symmetriserGcd : ℤ) * D.weightExponent (fun _ => 1) μ)
    fun a b => by rw [D.weightExponent_add_right, mul_add]
  have hpos : ∀ m : Fin word.length → ℕ, m ≠ 0 →
      1 ≤ ht (D.weightLattice.rootHom (∑ r, m r • D.wordRoot word r)) := by
    intro m hm
    obtain ⟨r, hr⟩ := Function.ne_iff.1 hm
    have hroot : ∀ x : I →₀ ℤ, ht (D.weightLattice.rootHom x) =
        ∑ i ∈ x.support, x i * ((D.weightDenominator : ℤ) * (D.d i : ℤ)) := fun x => by
      conv_lhs => rw [← x.sum_single]
      rw [Finsupp.sum, map_sum, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finsupp.smul_single_one, map_zsmul, map_zsmul, smul_eq_mul]
      congr 1
      exact (hD.gcd_mul_weightExponent_root _ i).trans (by rw [mul_one])
    obtain ⟨i, hi⟩ : ∃ i, D.wordRoot word r i ≠ 0 := by
      by_contra! h
      exact CartanDatum.wordRoot_ne_zero word r (Finsupp.ext h)
    have hi1 : 1 ≤ D.wordRoot word r i :=
      lt_of_le_of_ne (hword.1.wordRoot_nonneg hD r i) (Ne.symm hi)
    have hnn : ∀ j, 0 ≤ (∑ t, m t • D.wordRoot word t : I →₀ ℤ) j := fun j => by
      rw [Finsupp.finsetSum_apply]
      exact Finset.sum_nonneg fun t _ => by
        rw [Finsupp.smul_apply]; exact nsmul_nonneg (hword.1.wordRoot_nonneg hD t j) _
    have hxi : 1 ≤ (∑ t, m t • D.wordRoot word t : I →₀ ℤ) i := by
      rw [Finsupp.finsetSum_apply]
      refine le_trans ?_ (Finset.single_le_sum (fun t _ => ?_) (Finset.mem_univ r))
      · rw [Finsupp.smul_apply, nsmul_eq_mul]
        exact le_trans hi1 (le_mul_of_one_le_left (hword.1.wordRoot_nonneg hD r i)
          (by exact_mod_cast Nat.one_le_iff_ne_zero.2 hr))
      · rw [Finsupp.smul_apply]; exact nsmul_nonneg (hword.1.wordRoot_nonneg hD t i) _
    have hL : ∀ j, (0 : ℤ) < (D.weightDenominator : ℤ) * (D.d j : ℤ) := fun j =>
      mul_pos (by exact_mod_cast CartanDatum.weightDenominator_pos (D := D))
        (by exact_mod_cast D.d_pos j)
    have hne : (∑ t, m t • D.wordRoot word t : I →₀ ℤ) i ≠ 0 :=
      (lt_of_lt_of_le one_pos hxi).ne'
    rw [hroot]
    refine le_trans ?_ (Finset.single_le_sum (fun j _ => mul_nonneg (hnn j) (hL j).le)
      (Finsupp.mem_support_iff.2 hne))
    exact le_trans hxi (le_mul_of_one_le_right (hnn i) (hL i))
  let Fil : ℤ → Submodule k (V ⊗[k] W) := fun t =>
    Submodule.span k {z | ∃ μ, ∃ v ∈ weightSpace D ζ V μ, ∃ w : W, t ≤ ht μ ∧ v ⊗ₜ[k] w = z}
  have hstep : ∀ t, Fil t ≤ (Fil (t + 1)).comap N := by
    intro t
    refine Submodule.span_le.2 ?_
    rintro _ ⟨μ, v, hv, w, ht', rfl⟩
    obtain ⟨hfin, e⟩ := seriesAction_formRSeries_apply (W := W) hD hword hV v w
    rw [SetLike.mem_coe, Submodule.mem_comap, hN, LinearMap.sub_apply, Module.End.one_apply, e,
      finsum_eq_sum _ hfin]
    by_cases h0 : (0 : Fin word.length → ℕ) ∈ hfin.toFinset
    · rw [← Finset.add_sum_erase _ _ h0]
      have hc : rMatrixCoefficient D ζ word 0 = 1 := by simp [rMatrixCoefficient, qFactorial_zero]
      rw [hc, one_smul, formMonomialE_zero, formMonomialF_zero, map_one, one_smul, one_smul,
        add_sub_cancel_left]
      refine Submodule.sum_mem _ fun m hm => Submodule.smul_mem _ _ (Submodule.subset_span
        ⟨_, _, ofForm_smul_mem_weightSpace_add (isHomogeneous_formMonomialE hD hword.1 m) hv, _,
          ?_, rfl⟩)
      have := hpos m (Finset.ne_of_mem_erase hm)
      rw [map_add]; omega
    · have hv0 : v ⊗ₜ[k] w = 0 := by
        by_contra hne
        exact h0 (hfin.mem_toFinset.2 (by
          simpa [rMatrixCoefficient, qFactorial_zero] using hne))
      rw [hv0, sub_zero]
      refine Submodule.sum_mem _ fun m hm => Submodule.smul_mem _ _ (Submodule.subset_span
        ⟨_, _, ofForm_smul_mem_weightSpace_add (isHomogeneous_formMonomialE hD hword.1 m) hv, _,
          ?_, rfl⟩)
      have := hpos m (fun e0 => h0 (e0 ▸ hm))
      rw [map_add]; omega
  have hpow : ∀ (j : ℕ) (t : ℤ), Fil t ≤ (Fil (t + j)).comap (N ^ j) := by
    intro j
    induction j with
    | zero => intro t z hz; simpa using hz
    | succ j ih =>
      intro t z hz
      rw [Submodule.mem_comap, pow_succ', Module.End.mul_apply, Nat.cast_succ, ← add_assoc]
      exact hstep _ (ih t hz)
  obtain ⟨M, hM⟩ := ((finite_weights (D := D) (ζ := ζ) (V := V)).image
    fun μ => (ht μ).natAbs).bddAbove
  refine ⟨2 * M + 1, TensorProduct.ext' fun v w => ?_⟩
  refine Submodule.iSup_induction (motive := fun v => (N ^ (2 * M + 1)) (v ⊗ₜ w) = 0) _
    (show v ∈ ⨆ μ, weightSpace D ζ V μ by rw [hV]; trivial) (fun μ v hv => ?_) (by simp)
    (fun a b ha hb => by rw [add_tmul, map_add, ha, hb, add_zero])
  by_cases hμ : weightSpace D ζ V μ = ⊥
  · rw [hμ, Submodule.mem_bot] at hv
    simp [hv]
  have hmem := hpow (2 * M + 1) (ht μ) (Submodule.subset_span ⟨μ, v, hv, w, le_rfl, rfl⟩)
  have hbot : Fil (ht μ + (2 * M + 1 : ℕ)) = ⊥ := by
    refine (Submodule.eq_bot_iff _).2 fun z hz => ?_
    induction hz using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨μ', v', hv', w', ht', rfl⟩ := hz
      by_cases hμ' : weightSpace D ζ V μ' = ⊥
      · rw [hμ', Submodule.mem_bot] at hv'
        rw [hv', zero_tmul]
      · have h1 : (ht μ).natAbs ≤ M := hM ⟨μ, hμ, rfl⟩
        have h2 : (ht μ').natAbs ≤ M := hM ⟨μ', hμ', rfl⟩
        push_cast at ht'
        omega
    | zero => rfl
    | add a b _ _ ha hb => rw [ha, hb, add_zero]
    | smul c a _ ha => rw [ha, smul_zero]
  rw [hbot] at hmem
  exact (Submodule.mem_bot k).1 hmem

omit hword hV in
variable (s : kˣ) (word) in
/-- The R-matrix on a pair of finite-dimensional modules of type one: the value of the series of
the quasi-R-matrix, followed by `s` to the power of the exponent of the two weights. -/
def rMatrixOperator (hV : IsTypeOne D ζ V) (hW : IsTypeOne D ζ W) : Module.End k (V ⊗[k] W) :=
  weightScalar hV hW (fun μ ν => ((s ^ (D.symmetriserGcd * D.weightExponent μ ν) : kˣ) : k)) *
    seriesAction D ζ V W (lusztigForm.formRSeries D word)

variable (hW : IsTypeOne D ζ W) {s : kˣ} (hs : s ^ D.weightDenominator = ζ)

include hW hs

/-- The operator is the action of the R-matrix. -/
theorem isRMatrixAction_rMatrixOperator :
    IsRMatrixAction D ζ s word V W (rMatrixOperator word s hV hW) := by
  refine ⟨hs, hword, hV, hW, fun μ ν v hv w hw => ?_⟩
  obtain ⟨hfin, e⟩ := seriesAction_formRSeries_apply (W := W) hD hword hV v w
  have hterm : ∀ m, weightScalar hV hW
      (fun μ ν => ((s ^ (D.symmetriserGcd * D.weightExponent μ ν) : kˣ) : k))
      (rMatrixCoefficient D ζ word m • ((ofForm D ζ (formMonomialE D word m) • v) ⊗ₜ[k]
        (ofForm D ζ (formMonomialF D word m) • w))) =
      rMatrixTerm D ζ s word V W m μ ν v w := fun m => by
    rw [map_smul, weightScalar_tmul hV hW _
      (ofForm_smul_mem_weightSpace_add (isHomogeneous_formMonomialE hD hword.1 m) hv)
      (ofForm_smul_mem_weightSpace_add (isHomogeneous_formMonomialF hD hword.1 m) hw), smul_smul,
      rMatrixTerm, monomialWeight_eq_rootHom, map_neg, ← sub_eq_add_neg]
  have hfin' : (Function.support fun m => rMatrixTerm D ζ s word V W m μ ν v w).Finite :=
    hfin.subset fun m hm h0 => hm (by simp only at h0 ⊢; rw [← hterm, h0, map_zero])
  refine ⟨hfin', ?_⟩
  rw [rMatrixOperator, Module.End.mul_apply, e, map_finsum _ hfin]
  exact finsum_congr hterm

omit hs in
/-- The R-matrix is bijective. -/
theorem bijective_rMatrixOperator : Function.Bijective (rMatrixOperator word s hV hW) :=
  (bijective_weightScalar hV hW fun _ _ => Units.ne_zero _).comp
    (bijective_seriesAction_formRSeries hD hword hV)

end LusztigSpecialisation

end Canon

end
