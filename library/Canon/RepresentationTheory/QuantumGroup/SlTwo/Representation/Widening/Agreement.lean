import Canon.RepresentationTheory.QuantumGroup.SlTwo.Representation

namespace QuantumSl2

open PowerSeries

/-- Helper lemma: the augmentation of `B_n[[h]]` kills each generator. -/
theorem invariantsAgreement_aug_wordGen {n : ℕ} (i : Fin n) (g : Generator) :
    PowerSeries.map (FreeAlgebra.algebraMapInv : Words n →ₐ[ℚ] ℚ).toRingHom (wordGen i g) = 0 := by
  simp only [FreeAlgebra.algebraMapInv, AlgHom.toRingHom_eq_coe, wordGen, map_C,
    RingHom.coe_coe, FreeAlgebra.lift_ι_apply, Pi.zero_apply, map_zero]

/-- Helper lemma: the augmentation of `B_n[[h]]` kills `(K - K⁻¹)/(v - v⁻¹)`. -/
theorem invariantsAgreement_aug_cartanQuotient {n : ℕ} (i : Fin n) :
    PowerSeries.map (FreeAlgebra.algebraMapInv : Words n →ₐ[ℚ] ℚ).toRingHom
      (cartanQuotient i) = 0 := by
  rw [cartanQuotient, Algebra.smul_def, map_mul]
  convert mul_zero _
  ext k
  simp only [FreeAlgebra.algebraMapInv, AlgHom.toRingHom_eq_coe, wordExpH, one_div, inv_pow,
    map_sub, coeff_mk, coeff_map, RingHom.coe_coe, map_smul, map_pow, FreeAlgebra.lift_ι_apply,
    Pi.zero_apply, ne_eq, Nat.add_eq_zero_iff, one_ne_zero, and_false, not_false_eq_true,
    zero_pow, smul_eq_mul, mul_zero, sub_self, map_zero]

/-- Helper lemma: the augmentation of `B_n[[h]]` is a left inverse of the structure map. -/
theorem invariantsAgreement_aug_algebraMap {n : ℕ} (c : ℚ⟦X⟧) :
    PowerSeries.map (FreeAlgebra.algebraMapInv : Words n →ₐ[ℚ] ℚ).toRingHom
      (algebraMap ℚ⟦X⟧ _ c) = c := by
  rw [RingHom.algebraMap_toAlgebra']
  ext k
  simp only [AlgHom.toRingHom_eq_coe, coeff_map, RingHom.coe_coe, AlgHom.commutes,
    Algebra.algebraMap_self, eq_ratCast, Rat.cast_eq_id, id_eq]

/-- Helper lemma: the augmentation of `B_n[[h]]` kills the closed relation ideal. -/
theorem invariantsAgreement_aug_relationIdeal {n : ℕ} {x : (Words n)⟦X⟧}
    (hx : x ∈ relationIdeal n) :
    PowerSeries.map (FreeAlgebra.algebraMapInv : Words n →ₐ[ℚ] ℚ).toRingHom x = 0 := by
  set aug := PowerSeries.map (FreeAlgebra.algebraMapInv : Words n →ₐ[ℚ] ℚ).toRingHom
  ext k
  rw [relationIdeal] at hx
  have hk := SetLike.le_def.1 (iInf_le _ (k + 1)) hx
  let π := (Ideal.Quotient.mk (Ideal.span {(X : ℚ⟦X⟧) ^ (k + 1)})).comp aug
  have hle : TwoSidedIdeal.span (relations n) ⊔ TwoSidedIdeal.span {X ^ (k + 1)} ≤
      TwoSidedIdeal.ker π := by
    refine sup_le (TwoSidedIdeal.span_le.2 ?_) (TwoSidedIdeal.span_le.2 ?_)
    · intro r hr
      have : aug r = 0 := by
        rcases hr with ⟨i, rfl | rfl | rfl⟩ | ⟨i, j, g, g', -, rfl⟩ <;>
          simp only [aug, map_sub, map_add, map_mul, invariantsAgreement_aug_wordGen, mul_zero,
            sub_self, add_zero, invariantsAgreement_aug_cartanQuotient]
      simp only [SetLike.mem_coe, TwoSidedIdeal.mem_ker, RingHom.coe_comp, Function.comp_apply,
        this, map_zero, π]
    · rintro r rfl
      simp only [SetLike.mem_coe, TwoSidedIdeal.mem_ker, π, RingHom.comp_apply, map_pow]
      rw [show aug X = X by simp only [aug, AlgHom.toRingHom_eq_coe, map_X], ← map_pow,
        Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.subset_span rfl
  have h := (TwoSidedIdeal.mem_ker π).1 (hle hk)
  rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at h
  simpa only [map_zero] using X_pow_dvd_iff.1 h k (Nat.lt_succ_self k)

/-- Helper lemma: an element of `B_n[[h]]` that is zero in `U_h^{⊗̂ n}` lies in the relation
ideal. -/
theorem invariantsAgreement_mem_relationIdeal_of_mk_eq_zero {n : ℕ} {a : (Words n)⟦X⟧}
    (h : RingQuot.mkAlgHom ℚ⟦X⟧ (fun a b : (Words n)⟦X⟧ => a - b ∈ relationIdeal n) a = 0) :
    a ∈ relationIdeal n := by
  let c := (relationIdeal n).ringCon
  have w : ∀ ⦃x y : (Words n)⟦X⟧⦄, x - y ∈ relationIdeal n → c.mk' x = c.mk' y :=
    fun x y hxy => (RingCon.eq c).2 ((TwoSidedIdeal.rel_iff _ _ _).2 hxy)
  have h' := congrArg (RingQuot.lift ⟨c.mk', w⟩) h
  have e : RingQuot.mkAlgHom ℚ⟦X⟧ (fun a b : (Words n)⟦X⟧ => a - b ∈ relationIdeal n) a =
      RingQuot.mkRingHom _ a := by
    rw [← RingQuot.mkAlgHom_coe ℚ⟦X⟧]; rfl
  rw [e, map_zero, RingQuot.lift_mkRingHom_apply, ← map_zero c.mk'] at h'
  simpa only [sub_zero] using (TwoSidedIdeal.rel_iff _ _ _).1 ((RingCon.eq c).1 h')

/-- Helper lemma: `mk (hᵐ a) = hᵐ • mk a` in `U_h^{⊗̂ n}`. -/
theorem invariantsAgreement_mk_X_pow_mul {n : ℕ} (m : ℕ) (a : (Words n)⟦X⟧) :
    RingQuot.mkAlgHom ℚ⟦X⟧ (fun a b : (Words n)⟦X⟧ => a - b ∈ relationIdeal n) (X ^ m * a) =
      (X ^ m : ℚ⟦X⟧) • RingQuot.mkAlgHom ℚ⟦X⟧ _ a := by
  have hX : (X : (Words n)⟦X⟧) ^ m = algebraMap ℚ⟦X⟧ _ (X ^ m) := by
    rw [map_pow]
    congr 1
    ext k
    simp only [RingHom.algebraMap_toAlgebra', coeff_map, coeff_X]
    split_ifs <;> simp only [map_one, map_zero]
  rw [hX, ← Algebra.smul_def, map_smul]

/-- Helper lemma: `U_h^{⊗̂ n}` is h-adically separated, `⋂ₘ hᵐ U_h^{⊗̂ n} = 0`. -/
theorem invariantsAgreement_hSeparated (n : ℕ) (x : TensorPower n)
    (hx : ∀ m : ℕ, ∃ y : TensorPower n, (X ^ m : ℚ⟦X⟧) • y = x) : x = 0 := by
  obtain ⟨a, rfl⟩ := RingQuot.mkAlgHom_surjective ℚ⟦X⟧ _ x
  rw [← map_zero (RingQuot.mkAlgHom ℚ⟦X⟧ _)]
  refine RingQuot.mkAlgHom_rel ℚ⟦X⟧ ?_
  rw [sub_zero, relationIdeal, TwoSidedIdeal.mem_iInf]
  intro m
  obtain ⟨y, hy⟩ := hx m
  obtain ⟨b, rfl⟩ := RingQuot.mkAlgHom_surjective ℚ⟦X⟧ _ y
  rw [← invariantsAgreement_mk_X_pow_mul, eq_comm, ← sub_eq_zero, ← map_sub] at hy
  have h1 := (iInf_le (fun m : ℕ => TwoSidedIdeal.span (relations n) ⊔
    TwoSidedIdeal.span {(X : (Words n)⟦X⟧) ^ m}) m)
    (invariantsAgreement_mem_relationIdeal_of_mk_eq_zero hy)
  have h2 : X ^ m * b ∈ TwoSidedIdeal.span (relations n) ⊔ TwoSidedIdeal.span {X ^ m} :=
    TwoSidedIdeal.mem_sup_right (TwoSidedIdeal.mul_mem_right _ _ _ (TwoSidedIdeal.subset_span rfl))
  simpa only [sub_add_cancel] using add_mem h1 h2

/-- Helper lemma: every element of `U_h^{⊗̂ n}` is, modulo `hᵐ`, in the `ℚ[[h]]`-subalgebra
generated by the generators. -/
theorem invariantsAgreement_exists_adjoin_sub {n : ℕ} (m : ℕ) (x : TensorPower n) :
    ∃ p ∈ Algebra.adjoin ℚ⟦X⟧ (Set.range fun p : Fin n × Generator => gen p.1 p.2),
      ∃ y : TensorPower n, (X ^ m : ℚ⟦X⟧) • y = x - p := by
  have hC : ∀ w : Words n, RingQuot.mkAlgHom ℚ⟦X⟧ _ (C w) ∈
      Algebra.adjoin ℚ⟦X⟧ (Set.range fun p : Fin n × Generator => gen p.1 p.2) := by
    intro w
    induction w using FreeAlgebra.induction with
    | grade0 r =>
      have : (C (algebraMap ℚ (Words n) r) : (Words n)⟦X⟧) = algebraMap ℚ⟦X⟧ _ (C r) := by
        rw [RingHom.algebraMap_toAlgebra', map_C]
      rw [this, AlgHom.commutes]
      exact Subalgebra.algebraMap_mem _ _
    | grade1 p => exact Algebra.subset_adjoin ⟨p, rfl⟩
    | mul a b ha hb => rw [map_mul, map_mul]; exact mul_mem ha hb
    | add a b ha hb => rw [map_add, map_add]; exact add_mem ha hb
  induction m generalizing x with
  | zero => exact ⟨0, zero_mem _, x, by rw [pow_zero, one_smul, sub_zero]⟩
  | succ m ih =>
    obtain ⟨a, rfl⟩ := RingQuot.mkAlgHom_surjective ℚ⟦X⟧ _ x
    obtain ⟨p, hp, y, hy⟩ := ih (RingQuot.mkAlgHom ℚ⟦X⟧ _ (mk fun k => coeff (k + 1) a))
    refine ⟨RingQuot.mkAlgHom ℚ⟦X⟧ _ (C (constantCoeff a)) + (X : ℚ⟦X⟧) • p,
      add_mem (hC _) (Subalgebra.smul_mem _ hp _), y, ?_⟩
    set a' : (Words n)⟦X⟧ := mk fun k => coeff (k + 1) a
    let π := RingQuot.mkAlgHom ℚ⟦X⟧ (fun a b : (Words n)⟦X⟧ => a - b ∈ relationIdeal n)
    have ha : π a = π (C (constantCoeff a)) + (X : ℚ⟦X⟧) • π a' := by
      conv_lhs => rw [eq_X_mul_shift_add_const a]
      rw [map_add, ← pow_one (X : (Words n)⟦X⟧), invariantsAgreement_mk_X_pow_mul, pow_one,
        add_comm]
    rw [ha, pow_succ', mul_smul, hy, smul_sub]
    abel

/-- Helper lemma: two `ℚ[[h]]`-algebra maps from `U_h` to `U_h^{⊗̂ 0}` that agree on
`H`, `E`, `F` are equal. -/
theorem invariantsAgreement_algHom_ext {f g : Uh →ₐ[ℚ⟦X⟧] TensorPower 0}
    (h : ∀ e : Generator, f (gen 0 e) = g (gen 0 e)) : f = g := by
  have hle : Algebra.adjoin ℚ⟦X⟧ (Set.range fun p : Fin 1 × Generator => gen p.1 p.2) ≤
      AlgHom.equalizer f g :=
    Algebra.adjoin_le fun _ ⟨⟨i, e⟩, hp⟩ => by
      subst hp
      show f (gen i e) = g (gen i e)
      rw [Subsingleton.elim i 0]
      exact h e
  refine AlgHom.ext fun x => ?_
  rw [← sub_eq_zero]
  refine invariantsAgreement_hSeparated 0 _ fun m => ?_
  obtain ⟨p, hp, y, hy⟩ := invariantsAgreement_exists_adjoin_sub m x
  have hfg : f p = g p := hle hp
  refine ⟨f y - g y, ?_⟩
  rw [smul_sub, ← map_smul, ← map_smul, hy, map_sub, map_sub, hfg]
  abel

/-- The structure map `ℚ[[h]] → U_h^{⊗̂ 0}` is bijective: the source's `U_h^{⊗̂ 0} = ℚ[[h]]`, so
that the counit `Δ^[0]`, valued in `U_h^{⊗̂ 0}` in this library, is a map `ε : U_h → ℚ[[h]]` as
in the source. Injectivity keeps the membership condition of `invariants` from asking too much,
surjectivity keeps it from being vacuous.
See more: habiro-unified-wrt, §4.3, p. 16. -/
theorem algebraMap_tensorPower_zero_bijective :
    Function.Bijective (algebraMap ℚ⟦X⟧ (TensorPower 0)) := by
  set aug := PowerSeries.map (FreeAlgebra.algebraMapInv : Words 0 →ₐ[ℚ] ℚ).toRingHom
  refine ⟨fun a b hab => ?_, fun x => ?_⟩
  · rw [← sub_eq_zero, ← map_sub, ← AlgHom.commutes (RingQuot.mkAlgHom ℚ⟦X⟧
      (fun a b : (Words 0)⟦X⟧ => a - b ∈ relationIdeal 0))] at hab
    have h := invariantsAgreement_aug_relationIdeal
      (invariantsAgreement_mem_relationIdeal_of_mk_eq_zero hab)
    rwa [invariantsAgreement_aug_algebraMap, sub_eq_zero] at h
  · obtain ⟨a, rfl⟩ := RingQuot.mkAlgHom_surjective ℚ⟦X⟧ _ x
    refine ⟨aug a, ?_⟩
    rw [← AlgHom.commutes (RingQuot.mkAlgHom ℚ⟦X⟧ _)]
    congr 1
    rw [RingHom.algebraMap_toAlgebra']
    ext k
    rw [coeff_map]
    have hw : ∀ w : Words 0, algebraMap ℚ (Words 0) (FreeAlgebra.algebraMapInv w) = w := by
      intro w
      induction w using FreeAlgebra.induction with
      | grade0 r => rw [FreeAlgebra.algebraMap_leftInverse r]
      | grade1 p => exact p.1.elim0
      | mul a b ha hb => rw [map_mul, map_mul, ha, hb]
      | add a b ha hb => rw [map_add, map_add, ha, hb]
    simp only [aug, coeff_map]
    exact hw _

/-- Membership in `invariants` is the printed condition: `w ∈ Inv(W)` if and only if
`ρ x w = ε(x) • w` for every `x ∈ U_h`, where `ε(x) ∈ ℚ[[h]]` is the counit `Δ^[0] x` of `S` read
back through the bijection `ℚ[[h]] → U_h^{⊗̂ 0}`. This is the source's definition of `Inv(W)`.
Stated for any function `ρ`, as in the definition; no action law is used.
See more: habiro-unified-wrt, §4.3, p. 16. -/
theorem mem_invariants_iff_smul_counit (S : HopfStructure) {W : Type*} [AddCommGroup W]
    [Module ℚ⟦X⟧ W] (ρ : Uh → Module.End ℚ⟦X⟧ W) (w : W) :
    w ∈ invariants S ρ ↔ ∀ x : Uh,
      ρ x w = (Equiv.ofBijective _ algebraMap_tensorPower_zero_bijective).symm
        (S.iterComul 0 x) • w := by
  constructor
  · intro hw x
    exact hw x _ (Equiv.ofBijective_apply_symm_apply _ _ _).symm
  · intro hw x e he
    rw [hw x, he, Equiv.ofBijective_symm_apply_apply]

/-- The counit `Δ^[0]` does not depend on the Hopf structure: for any two terms `S`, `S'` of
`HopfStructure`, `S.iterComul 0 = S'.iterComul 0`; by their fields both have the same values on `H`,
`E`, `F`. Not stated here: that these values are `0`, or that a `HopfStructure` exists.
See more: habiro-unified-wrt, §2.2, unnumbered, p. 8. -/
theorem iterComul_zero_eq (S S' : HopfStructure) : S.iterComul 0 = S'.iterComul 0 :=
  invariantsAgreement_algHom_ext fun e => by
    cases e
    · rw [S.iterComul_H, S'.iterComul_H]
    · rw [S.iterComul_E, S'.iterComul_E]
    · rw [S.iterComul_F, S'.iterComul_F]

/-- `invariants` does not depend on the Hopf structure: `Inv(W)` is the same submodule for any two
terms `S`, `S'` of `HopfStructure`, since only the counit `Δ^[0]` is read, and it is the same.
The source defines `Inv(W)` using the one counit `ǫ` of `U_h`.
See more: habiro-unified-wrt, §4.3, p. 16. -/
theorem invariants_eq_of_hopfStructure (S S' : HopfStructure) {W : Type*} [AddCommGroup W]
    [Module ℚ⟦X⟧ W] (ρ : Uh → Module.End ℚ⟦X⟧ W) : invariants S ρ = invariants S' ρ := by
  ext w
  change (∀ (x : Uh) (e : ℚ⟦X⟧), S.iterComul 0 x = algebraMap ℚ⟦X⟧ _ e → ρ x w = e • w) ↔
    ∀ (x : Uh) (e : ℚ⟦X⟧), S'.iterComul 0 x = algebraMap ℚ⟦X⟧ _ e → ρ x w = e • w
  rw [iterComul_zero_eq S S']

end QuantumSl2
