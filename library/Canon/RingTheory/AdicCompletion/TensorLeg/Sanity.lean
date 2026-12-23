/-
Tests for the leg notation on completed tensor squares.
-/
import Canon.RingTheory.AdicCompletion.TensorLeg
import Canon.RingTheory.HopfAlgebra.Quantized.Basic

/-!
# Tests for `AdicTensor.leg21`, `AdicTensor.leg12` and `AdicTensor.leg23`

* Values on the image of `A ⊗ A`, on pure tensors and on finite sums of pure tensors (`leg21_of`,
  `leg12_of`, `leg23_of`, `leg21_of_tmul`, `leg12_of_tmul`, `leg23_of_tmul`, `leg21_of_sum`,
  `leg12_of_sum`, `leg23_of_sum`).
* Values on limits of Cauchy sequences: the maps are computed term by term (`leg21_mk`,
  `leg12_mk`, `leg23_mk`), so a convergent series `∑ hⁿ aₙ ⊗ bₙ` goes to `∑ hⁿ bₙ ⊗ aₙ`,
  `∑ hⁿ aₙ ⊗ bₙ ⊗ 1` and `∑ hⁿ 1 ⊗ aₙ ⊗ bₙ` (`series`, `leg21_series`, `leg12_series`,
  `leg23_series`).
* The maps are continuous (`eval_leg21_eq_zero`, `eval_leg12_eq_zero`, `eval_leg23_eq_zero`) and
  they are the only continuous linear maps with the given values on pure tensors
  (`eq_of_eval_of_of`, `eq_leg21`, `eq_leg12`, `eq_leg23`).
* Exchanging the factors twice gives the element back (`leg21_leg21`).
* For `I = ⊥` the completion is the module itself and the maps are the three maps on `A ⊗ A`
  (`of_bot_bijective`, `leg21_bot`, `leg12_bot`, `leg23_bot`).
* Over a power series ring over a field the maps act on the completed tensor product `A ⊗̂ A`
  (`leg21_eq_map`).
* The three elements differ from each other and from `R` (`tmul_ne_tmul`, `leg21_ne`,
  `leg12_ne_leg23`).
-/

namespace AdicTensorSanity

open TensorProduct AdicCompletion AdicTensor

section General

variable {k : Type*} [CommRing k] (I : Ideal k) (A : Type*) [Ring A] [Algebra k A]

/-- On the image of `A ⊗ A` in the completion, `R ↦ R₂₁` is the exchange of the factors. -/
theorem leg21_of (R : A ⊗[k] A) :
    leg21 I A (of I _ R) = of I _ (TensorProduct.comm k A A R) :=
  AdicCompletion.map_of I _ R

/-- On the image of `A ⊗ A` in the completion, `R₁₂ = R ⊗ 1`. -/
theorem leg12_of (R : A ⊗[k] A) : leg12 I A (of I _ R) = of I _ (R ⊗ₜ[k] (1 : A)) :=
  AdicCompletion.map_of I _ R

/-- On the image of `A ⊗ A` in the completion, `R₂₃ = 1 ⊗ R`, read in `A ⊗ A ⊗ A`. -/
theorem leg23_of (R : A ⊗[k] A) :
    leg23 I A (of I _ R) = of I _ ((TensorProduct.assoc k A A A).symm ((1 : A) ⊗ₜ[k] R)) :=
  AdicCompletion.map_of I _ R

/-- `(a ⊗ b)₂₁ = b ⊗ a`. -/
theorem leg21_of_tmul (a b : A) :
    leg21 I A (of I _ (a ⊗ₜ[k] b)) = of I _ (b ⊗ₜ[k] a) := by
  rw [leg21_of, TensorProduct.comm_tmul]

/-- `(a ⊗ b)₁₂ = a ⊗ b ⊗ 1`. -/
theorem leg12_of_tmul (a b : A) :
    leg12 I A (of I _ (a ⊗ₜ[k] b)) = of I _ (a ⊗ₜ[k] b ⊗ₜ[k] (1 : A)) :=
  leg12_of I A _

/-- `(a ⊗ b)₂₃ = 1 ⊗ a ⊗ b`. -/
theorem leg23_of_tmul (a b : A) :
    leg23 I A (of I _ (a ⊗ₜ[k] b)) = of I _ ((1 : A) ⊗ₜ[k] a ⊗ₜ[k] b) := by
  rw [leg23_of, TensorProduct.assoc_symm_tmul]

/-- `R₂₁ = ∑ bᵢ ⊗ aᵢ` for `R = ∑ aᵢ ⊗ bᵢ`. -/
theorem leg21_of_sum {ι : Type*} (s : Finset ι) (a b : ι → A) :
    leg21 I A (of I _ (∑ i ∈ s, a i ⊗ₜ[k] b i)) = of I _ (∑ i ∈ s, b i ⊗ₜ[k] a i) := by
  simp only [map_sum, leg21_of_tmul]

/-- `R₁₂ = ∑ aᵢ ⊗ bᵢ ⊗ 1` for `R = ∑ aᵢ ⊗ bᵢ`. -/
theorem leg12_of_sum {ι : Type*} (s : Finset ι) (a b : ι → A) :
    leg12 I A (of I _ (∑ i ∈ s, a i ⊗ₜ[k] b i)) =
      of I _ (∑ i ∈ s, a i ⊗ₜ[k] b i ⊗ₜ[k] (1 : A)) := by
  simp only [map_sum, leg12_of_tmul]

/-- `R₂₃ = ∑ 1 ⊗ aᵢ ⊗ bᵢ` for `R = ∑ aᵢ ⊗ bᵢ`. -/
theorem leg23_of_sum {ι : Type*} (s : Finset ι) (a b : ι → A) :
    leg23 I A (of I _ (∑ i ∈ s, a i ⊗ₜ[k] b i)) =
      of I _ (∑ i ∈ s, (1 : A) ⊗ₜ[k] a i ⊗ₜ[k] b i) := by
  simp only [map_sum, leg23_of_tmul]

/-- On the limit of a Cauchy sequence in `A ⊗ A`, `R ↦ R₂₁` is computed term by term. -/
theorem leg21_mk (f : AdicCauchySequence I (A ⊗[k] A)) :
    leg21 I A (mk I _ f) =
      mk I _ (AdicCauchySequence.map I (TensorProduct.comm k A A).toLinearMap f) :=
  AdicCompletion.map_mk I _ f

/-- On the limit of a Cauchy sequence in `A ⊗ A`, `R ↦ R₁₂` is computed term by term. -/
theorem leg12_mk (f : AdicCauchySequence I (A ⊗[k] A)) :
    leg12 I A (mk I _ f) =
      mk I _ (AdicCauchySequence.map I ((TensorProduct.mk k (A ⊗[k] A) A).flip 1) f) :=
  AdicCompletion.map_mk I _ f

/-- On the limit of a Cauchy sequence in `A ⊗ A`, `R ↦ R₂₃` is computed term by term. -/
theorem leg23_mk (f : AdicCauchySequence I (A ⊗[k] A)) :
    leg23 I A (mk I _ f) =
      mk I _ (AdicCauchySequence.map I ((TensorProduct.assoc k A A A).symm.toLinearMap ∘ₗ
        TensorProduct.mk k A (A ⊗[k] A) 1) f) :=
  AdicCompletion.map_mk I _ f

/-- Exchanging the two factors twice gives the element back. -/
theorem leg21_leg21 (R : AdicCompletion I (A ⊗[k] A)) : leg21 I A (leg21 I A R) = R := by
  induction R using AdicCompletion.induction_on with
  | h f =>
    rw [leg21_mk, leg21_mk]
    congr 1
    ext n
    exact (TensorProduct.comm k A A).symm_apply_apply (f n)

/-- The map `R ↦ R₂₁` is continuous: it preserves the kernels of the projections of the
completion onto the quotients by the powers of `I`. -/
theorem eval_leg21_eq_zero (n : ℕ) (R : AdicCompletion I (A ⊗[k] A))
    (h : eval I _ n R = 0) : eval I _ n (leg21 I A R) = 0 := by
  rw [eval_apply] at h ⊢
  change (AdicCompletion.map I _ R).val n = 0
  rw [map_val_apply, h, _root_.map_zero]

/-- The map `R ↦ R₁₂` is continuous. -/
theorem eval_leg12_eq_zero (n : ℕ) (R : AdicCompletion I (A ⊗[k] A))
    (h : eval I _ n R = 0) : eval I _ n (leg12 I A R) = 0 := by
  rw [eval_apply] at h ⊢
  change (AdicCompletion.map I _ R).val n = 0
  rw [map_val_apply, h, _root_.map_zero]

/-- The map `R ↦ R₂₃` is continuous. -/
theorem eval_leg23_eq_zero (n : ℕ) (R : AdicCompletion I (A ⊗[k] A))
    (h : eval I _ n R = 0) : eval I _ n (leg23 I A R) = 0 := by
  rw [eval_apply] at h ⊢
  change (AdicCompletion.map I _ R).val n = 0
  rw [map_val_apply, h, _root_.map_zero]

/-- Two continuous linear maps between completions that agree on the image of the module are
equal. -/
theorem eq_of_eval_of_of {M N : Type*} [AddCommGroup M] [Module k M] [AddCommGroup N]
    [Module k N] (g g' : AdicCompletion I M →ₗ[k] AdicCompletion I N)
    (hg : ∀ n x, eval I M n x = 0 → eval I N n (g x) = 0)
    (hg' : ∀ n x, eval I M n x = 0 → eval I N n (g' x) = 0)
    (h : ∀ x : M, g (of I M x) = g' (of I M x)) : g = g' := by
  refine LinearMap.ext fun x => AdicCompletion.ext fun n => ?_
  obtain ⟨r, hr⟩ := Submodule.mkQ_surjective _ (x.val n)
  have hx : eval I M n (x - of I M r) = 0 := by
    rw [map_sub, eval_of, eval_apply, hr, sub_self]
  have h1 := hg n _ hx
  have h2 := hg' n _ hx
  rw [map_sub, map_sub, sub_eq_zero] at h1 h2
  rw [← eval_apply, ← eval_apply, h1, h2, h r]

/-- The map `R ↦ R₂₁` is the only continuous linear map on the completed tensor square that
exchanges the factors of the pure tensors. -/
theorem eq_leg21 (g : AdicCompletion I (A ⊗[k] A) →ₗ[k] AdicCompletion I (A ⊗[k] A))
    (hg : ∀ n R, eval I _ n R = 0 → eval I _ n (g R) = 0)
    (h : ∀ a b : A, g (of I _ (a ⊗ₜ[k] b)) = of I _ (b ⊗ₜ[k] a)) : g = leg21 I A :=
  eq_of_eval_of_of I g (leg21 I A) hg (eval_leg21_eq_zero I A) fun R => by
    induction R using TensorProduct.induction_on with
    | zero => simp only [_root_.map_zero]
    | tmul a b => rw [h, leg21_of_tmul]
    | add x y hx hy => simp only [map_add, hx, hy]

/-- The map `R ↦ R₁₂` is the only continuous linear map from the completed tensor square to the
completed tensor cube that takes `a ⊗ b` to `a ⊗ b ⊗ 1`. -/
theorem eq_leg12 (g : AdicCompletion I (A ⊗[k] A) →ₗ[k] AdicCompletion I (A ⊗[k] A ⊗[k] A))
    (hg : ∀ n R, eval I _ n R = 0 → eval I _ n (g R) = 0)
    (h : ∀ a b : A, g (of I _ (a ⊗ₜ[k] b)) = of I _ (a ⊗ₜ[k] b ⊗ₜ[k] (1 : A))) :
    g = leg12 I A :=
  eq_of_eval_of_of I g (leg12 I A) hg (eval_leg12_eq_zero I A) fun R => by
    induction R using TensorProduct.induction_on with
    | zero => simp only [_root_.map_zero]
    | tmul a b => rw [h, leg12_of_tmul]
    | add x y hx hy => simp only [map_add, hx, hy]

/-- The map `R ↦ R₂₃` is the only continuous linear map from the completed tensor square to the
completed tensor cube that takes `a ⊗ b` to `1 ⊗ a ⊗ b`. -/
theorem eq_leg23 (g : AdicCompletion I (A ⊗[k] A) →ₗ[k] AdicCompletion I (A ⊗[k] A ⊗[k] A))
    (hg : ∀ n R, eval I _ n R = 0 → eval I _ n (g R) = 0)
    (h : ∀ a b : A, g (of I _ (a ⊗ₜ[k] b)) = of I _ ((1 : A) ⊗ₜ[k] a ⊗ₜ[k] b)) :
    g = leg23 I A :=
  eq_of_eval_of_of I g (leg23 I A) hg (eval_leg23_eq_zero I A) fun R => by
    induction R using TensorProduct.induction_on with
    | zero => simp only [_root_.map_zero]
    | tmul a b => rw [h, leg23_of_tmul]
    | add x y hx hy => simp only [map_add, hx, hy]

end General

section Series

variable {k : Type*} [CommRing k] (h : k) (A : Type*) [Ring A] [Algebra k A]

/-- The partial sums of a series `∑ hⁿ xₙ` in a module form a Cauchy sequence for the ideal
`(h)`, so that the series converges in the completion. -/
noncomputable def series {M : Type*} [AddCommGroup M] [Module k M] (x : ℕ → M) :
    AdicCauchySequence (Ideal.span {h}) M :=
  AdicCauchySequence.mk _ _ (fun n => ∑ i ∈ Finset.range n, h ^ i • x i) fun n => by
    rw [Finset.sum_range_succ, SModEq.sub_mem, sub_add_cancel_left]
    exact neg_mem (Submodule.smul_mem_smul
      (Ideal.pow_mem_pow (Ideal.mem_span_singleton_self h) n) Submodule.mem_top)

/-- For a convergent series `R = ∑ hⁿ aₙ ⊗ bₙ`, `R₂₁ = ∑ hⁿ bₙ ⊗ aₙ`. -/
theorem leg21_series (a b : ℕ → A) :
    leg21 (Ideal.span {h}) A (mk _ _ (series h fun n => a n ⊗ₜ[k] b n)) =
      mk _ _ (series h fun n => b n ⊗ₜ[k] a n) := by
  rw [leg21_mk]
  congr 1
  ext n
  change TensorProduct.comm k A A (∑ i ∈ Finset.range n, h ^ i • (a i ⊗ₜ[k] b i)) =
    ∑ i ∈ Finset.range n, h ^ i • (b i ⊗ₜ[k] a i)
  simp only [map_sum, map_smul, TensorProduct.comm_tmul]

/-- For a convergent series `R = ∑ hⁿ aₙ ⊗ bₙ`, `R₁₂ = ∑ hⁿ aₙ ⊗ bₙ ⊗ 1`. -/
theorem leg12_series (a b : ℕ → A) :
    leg12 (Ideal.span {h}) A (mk _ _ (series h fun n => a n ⊗ₜ[k] b n)) =
      mk _ _ (series h fun n => a n ⊗ₜ[k] b n ⊗ₜ[k] (1 : A)) := by
  rw [leg12_mk]
  congr 1
  ext n
  change (∑ i ∈ Finset.range n, h ^ i • (a i ⊗ₜ[k] b i)) ⊗ₜ[k] (1 : A) =
    ∑ i ∈ Finset.range n, h ^ i • (a i ⊗ₜ[k] b i ⊗ₜ[k] (1 : A))
  simp only [TensorProduct.sum_tmul, TensorProduct.smul_tmul']

/-- For a convergent series `R = ∑ hⁿ aₙ ⊗ bₙ`, `R₂₃ = ∑ hⁿ 1 ⊗ aₙ ⊗ bₙ`. -/
theorem leg23_series (a b : ℕ → A) :
    leg23 (Ideal.span {h}) A (mk _ _ (series h fun n => a n ⊗ₜ[k] b n)) =
      mk _ _ (series h fun n => (1 : A) ⊗ₜ[k] a n ⊗ₜ[k] b n) := by
  rw [leg23_mk]
  congr 1
  ext n
  change (TensorProduct.assoc k A A A).symm
      ((1 : A) ⊗ₜ[k] ∑ i ∈ Finset.range n, h ^ i • (a i ⊗ₜ[k] b i)) =
    ∑ i ∈ Finset.range n, h ^ i • ((1 : A) ⊗ₜ[k] a i ⊗ₜ[k] b i)
  simp only [TensorProduct.tmul_sum, TensorProduct.tmul_smul, map_sum, map_smul,
    TensorProduct.assoc_symm_tmul]

end Series

section Algebraic

variable {k : Type*} [CommRing k] (A : Type*) [Ring A] [Algebra k A]

/-- For the zero ideal a module is its own completion. -/
theorem of_bot_bijective (M : Type*) [AddCommGroup M] [Module k M] :
    Function.Bijective (of (⊥ : Ideal k) M) :=
  AdicCompletion.of_bijective ⊥ M

/-- For the zero ideal, `R ↦ R₂₁` is the exchange of the factors of `A ⊗ A`. -/
theorem leg21_bot (R : A ⊗[k] A) :
    (ofLinearEquiv (⊥ : Ideal k) _).symm (leg21 ⊥ A (ofLinearEquiv ⊥ _ R)) =
      TensorProduct.comm k A A R := by
  rw [ofLinearEquiv_apply, leg21_of, ofLinearEquiv_symm_of]

/-- For the zero ideal, `R ↦ R₁₂` is the map `R ↦ R ⊗ 1` from `A ⊗ A` to `A ⊗ A ⊗ A`. -/
theorem leg12_bot (R : A ⊗[k] A) :
    (ofLinearEquiv (⊥ : Ideal k) _).symm (leg12 ⊥ A (ofLinearEquiv ⊥ _ R)) =
      R ⊗ₜ[k] (1 : A) := by
  rw [ofLinearEquiv_apply, leg12_of, ofLinearEquiv_symm_of]

/-- For the zero ideal, `R ↦ R₂₃` is the map `R ↦ 1 ⊗ R` from `A ⊗ A` to `A ⊗ A ⊗ A`. -/
theorem leg23_bot (R : A ⊗[k] A) :
    (ofLinearEquiv (⊥ : Ideal k) _).symm (leg23 ⊥ A (ofLinearEquiv ⊥ _ R)) =
      (TensorProduct.assoc k A A A).symm ((1 : A) ⊗ₜ[k] R) := by
  rw [ofLinearEquiv_apply, leg23_of, ofLinearEquiv_symm_of]

end Algebraic

section PowerSeries

open PowerSeries

/-- Over a power series ring `K⟦X⟧` over a field and for the ideal `(X)`, `R ↦ R₂₁` is the map
of the completed tensor product `A ⊗̂ A` induced by the exchange of the factors. -/
theorem leg21_eq_map (K : Type*) [Field K] (A : Type*) [Ring A] [Algebra K⟦X⟧ A]
    (R : A ⊗̂[K] A) :
    leg21 (Ideal.span {(X : K⟦X⟧)}) A R =
      CompletedTensorProduct.map (TensorProduct.comm K⟦X⟧ A A).toLinearMap R :=
  rfl

end PowerSeries

section Distinct

/-- In the tensor square of `ℚ × ℚ`, the pure tensors `(1, 0) ⊗ 1` and `1 ⊗ (1, 0)` differ. -/
theorem tmul_ne_tmul :
    ((1, 0) : ℚ × ℚ) ⊗ₜ[ℚ] (1 : ℚ × ℚ) ≠ (1 : ℚ × ℚ) ⊗ₜ[ℚ] ((1, 0) : ℚ × ℚ) := by
  intro h
  have h' := congrArg ((TensorProduct.lid ℚ ℚ).toLinearMap ∘ₗ
    TensorProduct.map (LinearMap.fst ℚ ℚ ℚ) (LinearMap.snd ℚ ℚ ℚ)) h
  simp at h'

/-- `R₂₁` differs from `R` in general: for `R = (1, 0) ⊗ 1` in the tensor square of `ℚ × ℚ`. -/
theorem leg21_ne :
    leg21 (⊥ : Ideal ℚ) (ℚ × ℚ) (of ⊥ _ (((1, 0) : ℚ × ℚ) ⊗ₜ[ℚ] (1 : ℚ × ℚ))) ≠
      of ⊥ _ (((1, 0) : ℚ × ℚ) ⊗ₜ[ℚ] (1 : ℚ × ℚ)) := by
  rw [leg21_of_tmul]
  exact fun h => tmul_ne_tmul (AdicCompletion.of_injective ⊥ _ h).symm

/-- `R₁₂` differs from `R₂₃` in general: for `R = (1, 0) ⊗ 1` in the tensor square of
`ℚ × ℚ`. -/
theorem leg12_ne_leg23 :
    leg12 (⊥ : Ideal ℚ) (ℚ × ℚ) (of ⊥ _ (((1, 0) : ℚ × ℚ) ⊗ₜ[ℚ] (1 : ℚ × ℚ))) ≠
      leg23 ⊥ (ℚ × ℚ) (of ⊥ _ (((1, 0) : ℚ × ℚ) ⊗ₜ[ℚ] (1 : ℚ × ℚ))) := by
  rw [leg12_of_tmul, leg23_of_tmul]
  intro h
  have h' := congrArg ((TensorProduct.rid ℚ _).toLinearMap ∘ₗ
    TensorProduct.map LinearMap.id (LinearMap.fst ℚ ℚ ℚ)) (AdicCompletion.of_injective ⊥ _ h)
  exact tmul_ne_tmul (by simpa using h')

end Distinct

end AdicTensorSanity
