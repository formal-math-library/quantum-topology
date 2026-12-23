import Canon.Other.Proofs.Lemmas.QuantumGroup.IntegralTensorInjective
import Canon.Other.Proofs.Lemmas.QuantumGroup.NegativeHalf.Coassociative
import Canon.Other.Proofs.QuantumGroup.TwistedBialgebra

/-!
# The integral form of `f` is a twisted bialgebra

If `_A f` is free, any restriction of `r` to `_A f` makes it a twisted bialgebra, and twisted
bialgebra structures move along linear equivalences.

## Main statements

* `Canon.NegativeHalf.isTwistedBialgebra_integralForm`: `_A f` is a twisted bialgebra.
* `Canon.IsTwistedBialgebra.of_linearEquiv`: the structure moves along a linear equivalence.
-/

noncomputable section

open scoped TensorProduct

namespace Canon

namespace NegativeHalf

variable {I : Type*} {D : CartanDatum I}

section words

/-- An element of weight `ν` of `_A f` is a combination of words of divided powers of weight
`ν`. -/
lemma mem_span_dividedWord {ν : I →₀ ℕ} {x : integralForm D} (hx : x ∈ integralWeightSpace D ν) :
    x ∈ Submodule.span (LaurentPolynomial ℤ) {y : integralForm D | ∃ w : List (I × ℕ),
      (w.map fun p => Finsupp.single p.1 p.2).sum = ν ∧ (y : NegativeHalf D) =
          dividedWord D w} := by
  classical
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1
    (span_dividedWord.ge x.2 : (x : NegativeHalf D) ∈
      Submodule.span (LaurentPolynomial ℤ) (Set.range (dividedWord D)))
  set q : List (I × ℕ) → Prop := fun w => (w.map fun p => Finsupp.single p.1 p.2).sum = ν
  have hsplit := Finset.sum_filter_add_sum_filter_not c.support q
    fun w => c w • dividedWord D w
  have hmem : ∀ (S : Submodule (RatFunc ℚ) (NegativeHalf D)) (t : Finset (List (I × ℕ))),
      (∀ w ∈ t, dividedWord D w ∈ S) → ∑ w ∈ t, c w • dividedWord D w ∈ S := fun S t h =>
    sum_mem fun w hw => by rw [laurent_smul_def]; exact S.smul_mem _ (h w hw)
  have h1 : ∑ w ∈ c.support.filter q, c w • dividedWord D w ∈ weightSpace ν :=
    hmem _ _ fun w hw => (Finset.mem_filter.1 hw).2 ▸ dividedWord_mem_weightSpace w
  have h2 : ∑ w ∈ c.support.filter (¬ q ·), c w • dividedWord D w ∈
      ⨆ (μ) (_ : μ ≠ ν), weightSpace μ :=
    hmem _ _ fun w hw => Submodule.mem_iSup_of_mem _
      (Submodule.mem_iSup_of_mem (Finset.mem_filter.1 hw).2 (dividedWord_mem_weightSpace w))
  have h2' := Submodule.disjoint_def.1 (iSupIndep_weightSpace (D := D) ν) _
    (by
      have := sub_mem (show (x : NegativeHalf D) ∈ weightSpace ν from hx) h1
      rwa [← hc, Finsupp.sum, ← hsplit, add_sub_cancel_left] at this) h2
  rw [h2', add_zero] at hsplit
  have : x = ∑ w ∈ c.support.filter q, c w • (⟨_, dividedWord_mem w⟩ : integralForm D) :=
    Subtype.ext (by simp only [AddSubmonoidClass.coe_finsetSum,
        SetLike.val_smul]; rw [hsplit]; exact hc.symm)
  rw [this]
  exact sum_mem fun w hw => Submodule.smul_mem _ _
    (Submodule.subset_span ⟨w, (Finset.mem_filter.1 hw).2, rfl⟩)

lemma iSup_integralWeightSpace : ⨆ ν, integralWeightSpace D ν = ⊤ := by
  refine eq_top_iff.2 fun x _ => ?_
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1
    (span_dividedWord.ge x.2 : (x : NegativeHalf D) ∈
      Submodule.span (LaurentPolynomial ℤ) (Set.range (dividedWord D)))
  have : x = c.sum fun w a => a • (⟨_, dividedWord_mem w⟩ : integralForm D) :=
    Subtype.ext (by simp [Finsupp.sum, ← hc])
  rw [this]
  exact sum_mem fun w _ => Submodule.smul_mem _ _ (Submodule.mem_iSup_of_mem _
    (show ((⟨_, dividedWord_mem w⟩ : integralForm D) : NegativeHalf D) ∈ weightSpace _ from
      dividedWord_mem_weightSpace w))

lemma iSupIndep_integralWeightSpace : iSupIndep (integralWeightSpace D) := by
  classical
  refine (iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero _).2 fun s v hv hsum ν hν => Subtype.ext ?_
  exact (iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero _).1 (iSupIndep_weightSpace (D := D)) s
    (fun μ => (v μ : NegativeHalf D)) hv (by simpa using congrArg Subtype.val hsum) ν hν

lemma augmentation_eq_zero {ν : I →₀ ℕ} (hν : ν ≠ 0) {x : NegativeHalf D}
    (hx : x ∈ weightSpace ν) : augmentation D x = 0 := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨w, rfl, rfl⟩ := hx
    cases w with
    | nil => exact absurd wordWeight_nil hν
    | cons i w => simp
  | zero => simp
  | add a b _ _ ha hb => simp [ha, hb]
  | smul c a _ ha => simp [ha]

lemma exists_augmentation_eq (x : integralForm D) :
    ∃ c, integralLaurentHom c = augmentation D (x : NegativeHalf D) := by
  obtain ⟨x, hx⟩ := x
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨⟨i, n⟩, rfl⟩ := hx
    rcases n with _ | n
    · exact ⟨1, by simp [dividedPower, qFactorial_zero]⟩
    · exact ⟨0, by simp [dividedPower, pow_succ]⟩
  | algebraMap r => exact ⟨r, by simp [algebraMap_laurent]⟩
  | add x y _ _ hx hy =>
    obtain ⟨c, hc⟩ := hx
    obtain ⟨d, hd⟩ := hy
    exact ⟨c + d, by simp [hc, hd]⟩
  | mul x y _ _ hx hy =>
    obtain ⟨c, hc⟩ := hx
    obtain ⟨d, hd⟩ := hy
    exact ⟨c * d, by simp [hc, hd]⟩

variable {μ ν : I →₀ ℕ} {a b c d : integralForm D}

/-- The twisted product of homogeneous integral tensors is integral. -/
lemma integralTensorInclusion_twisted (hb : b ∈ integralWeightSpace D μ)
    (hc : c ∈ integralWeightSpace D ν) :
    integralTensorInclusion D
        ((LaurentPolynomial.T (-weightPairing D μ ν) : LaurentPolynomial ℤ) •
          ((a * c) ⊗ₜ[LaurentPolynomial ℤ] (b * d))) =
      twistedMul D (integralTensorInclusion D (a ⊗ₜ b)) (integralTensorInclusion D (c ⊗ₜ d)) := by
  rw [integralTensorInclusion_smul, integralLaurentHom_T]
  exact (twistedMul_tmul_of_mem hb hc _ _).symm

variable (D) in
/-- The tensors of total weight `ν` in `_A f ⊗ _A f`. -/
def tensorWeightSpan (ν : I →₀ ℕ) :
    Submodule (LaurentPolynomial ℤ) (integralForm D ⊗[LaurentPolynomial ℤ] integralForm D) :=
  Submodule.span _ {t | ∃ μ μ', μ + μ' = ν ∧
    ∃ a ∈ integralWeightSpace D μ, ∃ b ∈ integralWeightSpace D μ', a ⊗ₜ b = t}

lemma exists_mem_tensorWeightSpan_dividedWord (w : List (I × ℕ)) :
    ∃ t ∈ tensorWeightSpan D (w.map fun p => Finsupp.single p.1 p.2).sum,
      integralTensorInclusion D t = coproduct D (dividedWord D w) := by
  induction w with
  | nil =>
    exact ⟨1 ⊗ₜ 1, Submodule.subset_span ⟨0, 0, add_zero _, 1, one_mem_weightSpace, 1,
      one_mem_weightSpace, rfl⟩, by simp [integralTensorInclusion]⟩
  | cons p w ih =>
    obtain ⟨i, n⟩ := p
    obtain ⟨t, ht, htw⟩ := ih
    rw [dividedWord_cons, List.map_cons, List.sum_cons, coproduct_mul, ← htw,
      coproduct_dividedPower, map_sum, LinearMap.sum_apply]
    clear htw
    induction ht using Submodule.span_induction with
    | mem t ht =>
      obtain ⟨μ, μ', hν, a, ha, b, hb, rfl⟩ := ht
      refine ⟨∑ q ∈ Finset.HasAntidiagonal.antidiagonal n,
        (LaurentPolynomial.T ((D.d i : ℤ) * -((q.1 : ℤ) * q.2)) : LaurentPolynomial ℤ) •
          (LaurentPolynomial.T (-weightPairing D (Finsupp.single i q.2) μ) : LaurentPolynomial ℤ) •
          (((⟨_, dividedPower_mem_integralForm i q.1⟩ : integralForm D) * a) ⊗ₜ
            ((⟨_, dividedPower_mem_integralForm i q.2⟩ : integralForm D) * b)),
        sum_mem fun q hq => Submodule.smul_mem _ _ (Submodule.smul_mem _ _
          (Submodule.subset_span ⟨_, _, ?_, _,
            mul_mem_weightSpace (dividedPower_mem_weightSpace i q.1) ha, _,
            mul_mem_weightSpace (dividedPower_mem_weightSpace i q.2) hb, rfl⟩)), ?_⟩
      · rw [← hν, ← Finset.HasAntidiagonal.mem_antidiagonal.1 hq, Finsupp.single_add]
        abel
      · rw [map_sum]
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [integralTensorInclusion_smul, integralTensorInclusion_twisted
          (show (⟨_, dividedPower_mem_integralForm i q.2⟩ : integralForm D) ∈
            integralWeightSpace D _ from dividedPower_mem_weightSpace i q.2) ha,
          integralLaurentHom_T, map_smul, LinearMap.smul_apply, zpow_mul, zpow_natCast]
        rfl
    | zero => exact ⟨0, zero_mem _, by simp⟩
    | add s t _ _ hs ht =>
      obtain ⟨s', hs', es⟩ := hs
      obtain ⟨t', ht', et⟩ := ht
      exact ⟨s' + t', add_mem hs' ht', by simp [es, et, Finset.sum_add_distrib]⟩
    | smul r t _ ht =>
      obtain ⟨t', ht', et⟩ := ht
      exact ⟨r • t', Submodule.smul_mem _ r ht', by
        simp [integralTensorInclusion_smul, et, Finset.smul_sum]⟩

end words

/-- If `_A f` is free, then a restriction of `r` makes it a twisted bialgebra. -/
theorem isTwistedBialgebra_integralForm [Module.Free (LaurentPolynomial ℤ) (integralForm D)]
    {r : integralForm D →ₗ[LaurentPolynomial ℤ]
      integralForm D ⊗[LaurentPolynomial ℤ] integralForm D}
    (hr : IsIntegralCoproduct D r) :
    IsTwistedBialgebra D (integralWeightSpace D) (LinearMap.mul _ _) 1 r where
  grade_independent := iSupIndep_integralWeightSpace
  grade_top := iSup_integralWeightSpace
  mul_mem _ _ _ _ hx hy := mul_mem_weightSpace hx hy
  one_mem := one_mem_weightSpace
  mul_assoc := mul_assoc
  one_mul := one_mul
  mul_one := mul_one
  comul_mem ν x hx := by
    have hx' := mem_span_dividedWord hx
    clear hx
    induction hx' using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨w, rfl, hy⟩ := hy
      obtain ⟨t, ht, e⟩ := exists_mem_tensorWeightSpan_dividedWord (D := D) w
      rw [integralTensorInclusion_injective ((hr y).trans (hy ▸ e.symm))]
      exact ht
    | zero => rw [map_zero]; exact zero_mem _
    | add y z hy hz hy' hz' =>
      rw [map_add]
      exact add_mem hy' hz'
    | smul c y hy hy' => rw [map_smul]; exact Submodule.smul_mem _ c hy'
  comul_assoc x := by
    refine integralTripleInclusion_injective ?_
    have h1 : ∀ u, integralTripleInclusion D
        (TensorProduct.assoc (LaurentPolynomial ℤ) _ _ _ (r.rTensor _ u)) =
        TensorProduct.assoc (RatFunc ℚ) _ _ _
          ((coproduct D).rTensor _ (integralTensorInclusion D u)) := by
      intro u
      induction u using TensorProduct.induction_on with
      | zero => simp
      | add u v hu hv => simp only [map_add, hu, hv]
      | tmul a b =>
        show _ = TensorProduct.assoc (RatFunc ℚ) _ _ _ (coproduct D a ⊗ₜ (b : NegativeHalf D))
        rw [← hr a, LinearMap.rTensor_tmul]
        induction r a using TensorProduct.induction_on with
        | zero => simp
        | tmul c d => simp [integralTensorInclusion]
        | add u v hu hv => simp only [TensorProduct.add_tmul, map_add, hu, hv]
    have h2 : ∀ u, integralTripleInclusion D (r.lTensor _ u) =
        (coproduct D).lTensor _ (integralTensorInclusion D u) := by
      intro u
      induction u using TensorProduct.induction_on with
      | zero => simp
      | add u v hu hv => simp only [map_add, hu, hv]
      | tmul a b =>
        rw [LinearMap.lTensor_tmul, integralTripleInclusion_tmul, hr b]
        rfl
    rw [h1, h2, hr, coproduct_coassoc]
  exists_counit := by
    choose ε hε using exists_augmentation_eq (D := D)
    let ε' : integralForm D →ₗ[LaurentPolynomial ℤ] LaurentPolynomial ℤ :=
      { toFun := ε
        map_add' := fun x y => integralLaurentHom_injective (by simp [hε])
        map_smul' := fun c x => integralLaurentHom_injective (by simp [hε, laurent_smul_def]) }
    have hε' : ∀ x, integralLaurentHom (ε' x) = augmentation D (x : NegativeHalf D) := hε
    refine ⟨ε', fun ν x hν hx => integralLaurentHom_injective ?_,
      integralLaurentHom_injective ?_, fun x y => integralLaurentHom_injective ?_,
      fun x => Subtype.ext ?_, fun x => Subtype.ext ?_⟩
    · rw [hε', augmentation_eq_zero hν hx, map_zero]
    · rw [hε']; simp
    · rw [map_mul, hε', hε', hε']; exact map_mul _ _ _
    · conv_rhs => rw [← lid_augmentation_coproduct (x : NegativeHalf D), ← hr x]
      induction r x using TensorProduct.induction_on with
      | zero => simp
      | tmul a b => simp [integralTensorInclusion, laurent_smul_def, hε']
      | add u v hu hv => simp only [map_add, Subalgebra.coe_add, hu, hv]
    · conv_rhs => rw [← rid_augmentation_coproduct (x : NegativeHalf D), ← hr x]
      induction r x using TensorProduct.induction_on with
      | zero => simp
      | tmul a b => simp [integralTensorInclusion, laurent_smul_def, hε']
      | add u v hu hv => simp only [map_add, Subalgebra.coe_add, hu, hv]
  comul_one := integralTensorInclusion_injective (by rw [hr]; simp [integralTensorInclusion])
  comul_mul := by
    choose M hM using fun u v => twistedMul_mem_mrange (D := D)
      (u := integralTensorInclusion D u) (v := integralTensorInclusion D v) ⟨u, rfl⟩ ⟨v, rfl⟩
    refine ⟨LinearMap.mk₂ _ M
      (fun u u' v => integralTensorInclusion_injective (by simp [hM]))
      (fun c u v => integralTensorInclusion_injective (by
        simp [hM, integralTensorInclusion_smul]))
      (fun u v v' => integralTensorInclusion_injective (by simp [hM]))
      (fun c u v => integralTensorInclusion_injective (by
        simp [hM, integralTensorInclusion_smul])), ?_, fun x y => ?_⟩
    · intro μ₁ μ₂ ν₁ ν₂ x₁ x₂ y₁ y₂ _ hx₂ hy₁ _
      refine integralTensorInclusion_injective ?_
      rw [LinearMap.mk₂_apply, hM]
      exact (integralTensorInclusion_twisted hx₂ hy₁).symm
    · refine integralTensorInclusion_injective ?_
      rw [LinearMap.mk₂_apply, hM, hr, hr, hr]
      exact coproduct_mul _ _

end NegativeHalf

namespace IsTwistedBialgebra

open TensorProduct

variable {I : Type*} {D : CartanDatum I} {A B : Type*} [AddCommGroup A]
  [Module (LaurentPolynomial ℤ) A] [AddCommGroup B] [Module (LaurentPolynomial ℤ) B]
  {grade : (I →₀ ℕ) → Submodule (LaurentPolynomial ℤ) A}
  {mul : A →ₗ[LaurentPolynomial ℤ] A →ₗ[LaurentPolynomial ℤ] A} {one : A}
  {comul : A →ₗ[LaurentPolynomial ℤ] A ⊗[LaurentPolynomial ℤ] A}
  {grade' : (I →₀ ℕ) → Submodule (LaurentPolynomial ℤ) B}
  {mul' : B →ₗ[LaurentPolynomial ℤ] B →ₗ[LaurentPolynomial ℤ] B} {one' : B}
  {comul' : B →ₗ[LaurentPolynomial ℤ] B ⊗[LaurentPolynomial ℤ] B}

/-- A twisted bialgebra structure moves along a linear equivalence. -/
theorem of_linearEquiv (h : IsTwistedBialgebra D grade mul one comul)
    (e : A ≃ₗ[LaurentPolynomial ℤ] B) (hgrade : ∀ ν, grade' ν = (grade ν).map e.toLinearMap)
    (hmul : ∀ x y, e (mul x y) = mul' (e x) (e y)) (hone : e one = one')
    (hcomul : ∀ x, comul' (e x) = TensorProduct.map e.toLinearMap e.toLinearMap (comul x)) :
    IsTwistedBialgebra D grade' mul' one' comul' := by
  have hm : ∀ x y, mul' x y = e (mul (e.symm x) (e.symm y)) := fun x y => by simp [hmul]
  have hmem : ∀ ν y, y ∈ grade' ν ↔ e.symm y ∈ grade ν := fun ν y => by
    rw [hgrade]
    exact Submodule.mem_map_equiv (e := e) (p := grade ν)
  constructor
  · rw [show grade' = fun ν => (grade ν).map e.toLinearMap from funext hgrade]
    exact h.grade_independent.map_orderIso
      (Submodule.orderIsoMapComapOfBijective e.toLinearMap e.bijective)
  · rw [show grade' = fun ν => (grade ν).map e.toLinearMap from funext hgrade,
      ← Submodule.map_iSup, h.grade_top, Submodule.map_top, LinearEquiv.range]
  · intro μ ν x y hx hy
    rw [hmem] at hx hy ⊢
    simpa [hm] using h.mul_mem hx hy
  · rw [hmem, ← hone]
    simpa using h.one_mem
  · intro x y z
    simp [hm, h.mul_assoc]
  · intro x
    simp [hm, ← hone, h.one_mul]
  · intro x
    simp [hm, ← hone, h.mul_one]
  · intro ν x hx
    rw [hmem] at hx
    rw [← e.apply_symm_apply x, hcomul]
    refine (Submodule.map_span_le _ _ _).2 ?_ (Submodule.mem_map_of_mem (h.comul_mem hx))
    rintro _ ⟨μ, μ', hμ, a, ha, b, hb, rfl⟩
    exact Submodule.subset_span ⟨μ, μ', hμ, e a, by simpa [hmem] using ha, e b,
      by simpa [hmem] using hb, rfl⟩
  · intro x
    rw [← e.apply_symm_apply x, hcomul]
    have h1 : ∀ u, TensorProduct.assoc (LaurentPolynomial ℤ) B B B
        (comul'.rTensor B (TensorProduct.map e.toLinearMap e.toLinearMap u)) =
        TensorProduct.map e.toLinearMap (TensorProduct.map e.toLinearMap e.toLinearMap)
          (TensorProduct.assoc (LaurentPolynomial ℤ) A A A (comul.rTensor A u)) := by
      intro u
      induction u using TensorProduct.induction_on with
      | zero => simp
      | add u v hu hv => simp only [map_add, hu, hv]
      | tmul a b =>
        simp only [TensorProduct.map_tmul, LinearMap.rTensor_tmul, LinearEquiv.coe_coe, hcomul]
        induction comul a using TensorProduct.induction_on with
        | zero => simp
        | tmul c d => simp
        | add u v hu hv => simp only [add_tmul, map_add, hu, hv]
    have h2 : ∀ u, comul'.lTensor B (TensorProduct.map e.toLinearMap e.toLinearMap u) =
        TensorProduct.map e.toLinearMap (TensorProduct.map e.toLinearMap e.toLinearMap)
          (comul.lTensor A u) := by
      intro u
      induction u using TensorProduct.induction_on with
      | zero => simp
      | add u v hu hv => simp only [map_add, hu, hv]
      | tmul a b => simp [hcomul]
    rw [h1, h2, h.comul_assoc]
  · obtain ⟨ε, h0, h1, h2, h3, h4⟩ := h.exists_counit
    refine ⟨ε ∘ₗ e.symm.toLinearMap, fun ν x hν hx => h0 hν ((hmem ν x).1 hx), by simp [← hone, h1],
      fun x y => by simp [hm, h2], fun x => ?_, fun x => ?_⟩
    · rw [← e.apply_symm_apply x, hcomul]
      conv_rhs => rw [← h3 (e.symm x)]
      induction comul (e.symm x) using TensorProduct.induction_on with
      | zero => simp
      | add u v hu hv => simp only [map_add, hu, hv]
      | tmul a b => simp
    · rw [← e.apply_symm_apply x, hcomul]
      conv_rhs => rw [← h4 (e.symm x)]
      induction comul (e.symm x) using TensorProduct.induction_on with
      | zero => simp
      | add u v hu hv => simp only [map_add, hu, hv]
      | tmul a b => simp
  · rw [← hone, hcomul, h.comul_one]
    simp
  · obtain ⟨M, hM, hMm⟩ := h.comul_mul
    let E := TensorProduct.congr e e
    refine ⟨((M.compl₁₂ E.symm.toLinearMap E.symm.toLinearMap).compr₂ E.toLinearMap),
      ?_, fun x y => ?_⟩
    · intro μ₁ μ₂ ν₁ ν₂ x₁ x₂ y₁ y₂ hx₁ hx₂ hy₁ hy₂
      rw [hmem] at hx₁ hx₂ hy₁ hy₂
      simp [E, hM hx₁ hx₂ hy₁ hy₂, hm]
    · have hE : ∀ z, E.symm (comul' z) = comul (e.symm z) := fun z => by
        rw [LinearEquiv.symm_apply_eq]
        conv_lhs => rw [← e.apply_symm_apply z, hcomul]
        rfl
      simp only [LinearMap.compr₂_apply, LinearMap.compl₁₂_apply, LinearEquiv.coe_coe, hE, ← hMm]
      rw [hm, hcomul]
      rfl

end IsTwistedBialgebra

end Canon

end
