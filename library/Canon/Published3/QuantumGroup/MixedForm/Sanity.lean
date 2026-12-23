/-
Tests of the mixed integral form and of tensor powers of integral forms.
-/
import Canon.Lemmas.Hadic.GroupDoubleCore
import Canon.Lemmas.Hadic.TensorPower
import Canon.Lemmas.Links3.QuantumGroup.DeConciniProcesiLusztig
import Canon.Published3.QuantumGroup.DeConciniProcesi.Sanity
import Canon.Published3.QuantumGroup.LusztigEvenForm.Sanity
import Canon.Published3.QuantumGroup.MixedForm

/-!
# Tests of the mixed integral form

* The mixed form lies between the form of De Concini and Procesi and Lusztig's form.
* The mixed form contains the divided powers of the `F_i`.
* Rank one: the mixed form does not contain `E`.
* Tensor powers: they contain the pure tensors, the first tensor power of an integral form is the
  form itself, and every factor of a pure tensor has to lie in the form.
-/

namespace Published3.MixedFormSanity

open PowerSeries Published3.UhB
open _root_.QuantumGroup

section General

variable {I : Type} [Fintype I] [DecidableEq I] {k : Type} [Field k] [Algebra ℚ k]
  {C : CartanDatum I} {t : k⟦X⟧} (hC : C.IsFiniteType) (ht : constantCoeff t ≠ 0)

/-- **The mixed form contains the form of De Concini and Procesi.** -/
theorem form_le_mixedForm :
    Subalgebra.toSubmodule (DeConciniProcesi.form k C t hC ht) ≤ mixedForm k C t hC ht := by
  rw [DeConciniProcesi.form_eq_mul]
  refine mul_le_mul' (mul_le_mul' (fun x hx => ?_) le_rfl) le_rfl
  exact ⟨⟨DeConciniProcesi.form_le_lusztigForm hC ht hx.1,
    DeConciniProcesi.le_rationalEven.1 hx.2⟩, hx.2⟩

/-- **Lusztig's form contains the mixed form.** -/
theorem mixedForm_le_form :
    mixedForm k C t hC ht ≤ Subalgebra.toSubmodule (LusztigForm.form k C t) := by
  have h := (Subalgebra.isIdempotentElem_toSubmodule (LusztigForm.form k C t)).eq
  refine (mul_le_mul' ((mul_le_mul' (fun x (hx : x ∈ LusztigForm.evenNegativePart k C t) => hx.1.1)
    (Submodule.span_le.2 ?_)).trans_eq h)
    fun x (hx : x ∈ DeConciniProcesi.positivePart k C t hC ht) =>
      DeConciniProcesi.form_le_lusztigForm hC ht hx.1).trans_eq h
  rintro _ ⟨γ, rfl⟩
  exact DeConciniProcesi.form_le_lusztigForm hC ht (DeConciniProcesi.rootK_mem_form hC ht γ)

/-- **The divided powers of the generators `F_i`** lie in the mixed form. -/
theorem dividedPowerB_F_mem (i : I) (s : ℕ) :
    dividedPowerB (UhB.q k t ^ C.d i) (UhB.F k C t i) s ∈ mixedForm k C t hC ht := by
  have h := Submodule.mul_mem_mul (Submodule.mul_mem_mul ((Subalgebra.mem_toSubmodule _).2
    (LusztigEvenFormSanity.dividedPowerB_mul_K_pow_mem C t i s))
    (Submodule.subset_span (R := UhB.integerRing k t) (Set.mem_range_self (f := fun γ : I →₀ ℤ =>
      (UhB.rootK k C t γ : UhB k C t)) (Finsupp.single i (-(s : ℤ))))))
    ((Subalgebra.mem_toSubmodule _).2 (one_mem (DeConciniProcesi.positivePart k C t hC ht)))
  rwa [UhB.rootK_lattice_single, zpow_neg, zpow_natCast, mul_one, ← Units.val_pow_eq_pow_val,
    Units.mul_inv_cancel_right] at h

end General

section RankOne

variable {k : Type} [Field k] [Algebra ℚ k] {t : k⟦X⟧}
  (hC : (CartanDatum.typeA 1).IsFiniteType) (ht : constantCoeff t ≠ 0)

omit [Algebra ℚ k] in
/-- The entry above the diagonal of a product of matrices whose entries above the diagonal lie in
an ideal. -/
theorem mul_apply_mem (J : Ideal k⟦X⟧) {x y : Matrix (Fin 2) (Fin 2) k⟦X⟧} (hx : x 0 1 ∈ J)
    (hy : y 0 1 ∈ J) : (x * y) 0 1 ∈ J := by
  rw [Matrix.mul_apply, Fin.sum_univ_two]
  exact add_mem (J.mul_mem_left _ hy) (J.mul_mem_right _ hx)

/-- The entry above the diagonal for a module over `ℤ[v, v⁻¹]`. -/
theorem span_apply_mem {s : Set (UhB k (CartanDatum.typeA 1) t)}
    (hs : ∀ x ∈ s, UhB.rankOneRep k (CartanDatum.typeA 1) t x 0 1 ∈ Ideal.span {(X : k⟦X⟧)})
    {x : UhB k (CartanDatum.typeA 1) t} (hx : x ∈ Submodule.span (UhB.integerRing k t) s) :
    UhB.rankOneRep k (CartanDatum.typeA 1) t x 0 1 ∈ Ideal.span {(X : k⟦X⟧)} := by
  induction hx using Submodule.span_induction with
  | mem y hy => exact hs y hy
  | zero => rw [map_zero]; exact zero_mem _
  | add y z _ _ hy hz => rw [map_add]; exact add_mem hy hz
  | smul r y _ hy => rw [Subring.smul_def, map_smul]; exact Ideal.mul_mem_left _ _ hy

/-- The entry above the diagonal for a product of modules over `ℤ[v, v⁻¹]`. -/
theorem mul_induction_apply_mem
    {M N : Submodule (UhB.integerRing k t) (UhB k (CartanDatum.typeA 1) t)}
    (hM : ∀ x ∈ M, UhB.rankOneRep k (CartanDatum.typeA 1) t x 0 1 ∈ Ideal.span {(X : k⟦X⟧)})
    (hN : ∀ x ∈ N, UhB.rankOneRep k (CartanDatum.typeA 1) t x 0 1 ∈ Ideal.span {(X : k⟦X⟧)})
    {x : UhB k (CartanDatum.typeA 1) t} (hx : x ∈ M * N) :
    UhB.rankOneRep k (CartanDatum.typeA 1) t x 0 1 ∈ Ideal.span {(X : k⟦X⟧)} := by
  refine Submodule.mul_induction_on hx (fun x hx y hy => ?_) fun x y hx hy => ?_
  · rw [map_mul]
    exact mul_apply_mem _ (hM x hx) (hN y hy)
  · rw [map_add]
    exact add_mem hx hy

/-- In the representation of rank two the elements of the mixed form are lower triangular
modulo `h`. -/
theorem rankOneRep_mem {x : UhB k (CartanDatum.typeA 1) t}
    (h : x ∈ mixedForm k (CartanDatum.typeA 1) t hC ht) :
    UhB.rankOneRep k (CartanDatum.typeA 1) t x 0 1 ∈ Ideal.span {(X : k⟦X⟧)} := by
  refine mul_induction_apply_mem (fun x hx => mul_induction_apply_mem (fun x hx => ?_)
    (fun x hx => span_apply_mem ?_ hx) hx) (fun x hx => ?_) h
  · rw [(LusztigEvenFormSanity.rankOneRep_apply_of_mem_evenNegativePart t hx).1]
    exact zero_mem _
  · have hp : ∀ (x : Matrix (Fin 2) (Fin 2) k⟦X⟧) (n : ℕ), x 0 1 = 0 →
        (x ^ n) 0 1 ∈ Ideal.span {(X : k⟦X⟧)} := fun x n hx => by
      induction n with
      | zero => simp
      | succ n ih => rw [pow_succ]; exact mul_apply_mem _ ih (hx ▸ zero_mem _)
    rintro _ ⟨γ, rfl⟩
    dsimp only
    rw [Finsupp.unique_single γ, UhB.rootK_lattice_single]
    obtain ⟨n, h | h⟩ := (γ default).eq_nat_or_neg
    · rw [h, zpow_natCast, Units.val_pow_eq_pow_val, map_pow]
      refine hp _ _ ?_
      rw [UhB.rankOneRep_K]
      rfl
    · rw [h, zpow_neg, zpow_natCast, ← inv_pow, Units.val_pow_eq_pow_val, map_pow]
      refine hp _ _ ?_
      rw [UhB.rankOneRep_K_inv]
      rfl
  · refine span_apply_mem ?_
      ((DeConciniProcesi.positivePart_eq_span hC ht CartanDatum.isLongestWord_typeA_one).le hx)
    rintro _ ⟨n, rfl⟩
    dsimp only
    rw [map_smul, Matrix.smul_apply, smul_eq_mul]
    rcases eq_or_ne n 0 with rfl | hn
    · have h0 : UhB.posDividedMonomial k (CartanDatum.typeA 1) t [0] 0 = 1 :=
        DeConciniProcesi.prod_dividedPower_zero _ _
      rw [h0, map_one, Matrix.one_apply_ne zero_ne_one, mul_zero]
      exact zero_mem _
    · obtain ⟨r, hr⟩ := Function.ne_iff.1 hn
      refine Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton.2 (X_dvd_iff.2 ?_))
      rw [DeConciniProcesi.pochhammer, map_prod]
      refine Finset.prod_eq_zero (Finset.mem_univ r) ?_
      rw [qPochhammerSelf, map_prod]
      exact Finset.prod_eq_zero (Finset.mem_Icc.2 ⟨le_rfl, Nat.one_le_iff_ne_zero.2 hr⟩)
        (by simp [UhB.constantCoeff_q])

/-- The entry of the generator `E`. -/
theorem rankOneRep_E_notMem :
    UhB.rankOneRep k (CartanDatum.typeA 1) t (UhB.E k (CartanDatum.typeA 1) t 0) 0 1 ∉
      Ideal.span {(X : k⟦X⟧)} := by
  rw [UhB.rankOneRep_E, Ideal.mem_span_singleton, X_dvd_iff]
  simp

/-- **The generator `E`** of `U_h(𝔰𝔩₂)` does not lie in the mixed form. -/
theorem E_notMem :
    UhB.E k (CartanDatum.typeA 1) t 0 ∉ mixedForm k (CartanDatum.typeA 1) t hC ht := fun h =>
  rankOneRep_E_notMem (rankOneRep_mem hC ht h)

/-- **Every factor counts**: the tensor `1 ⊗ ⋯ ⊗ E ⊗ ⋯ ⊗ 1` does not lie in the tensor power of
the mixed form, whatever the place of the generator `E`. -/
theorem tprod_single_E_notMem {n : ℕ} (i : Fin n) :
    Hadic.toCompletion k _ (PiTensorProduct.tprod k⟦X⟧
        (Pi.mulSingle (M := fun _ : Fin n => UhB k (CartanDatum.typeA 1) t) i
          (UhB.E k (CartanDatum.typeA 1) t 0))) ∉
      tensorPower k (CartanDatum.typeA 1) t (mixedForm k (CartanDatum.typeA 1) t hC ht) n := by
  classical
  -- the entry above the diagonal in the place `i` and the upper left entries in the other places
  let e (j : Fin n) : UhB k (CartanDatum.typeA 1) t →ₗ[k⟦X⟧] k⟦X⟧ :=
    Matrix.entryLinearMap k⟦X⟧ k⟦X⟧ 0 (if j = i then 1 else 0) ∘ₗ
      (UhB.rankOneRep k (CartanDatum.typeA 1) t).toLinearMap
  have he (x : Fin n → UhB k (CartanDatum.typeA 1) t) : Hadic.completedPowerForm k e
      (Hadic.toCompletion k _ (PiTensorProduct.tprod k⟦X⟧ x)) = ∏ j, e j (x j) :=
    Hadic.completedPowerForm_toCompletion_tprod k e x
  have key : ∀ z ∈ tensorPower k (CartanDatum.typeA 1) t
      (mixedForm k (CartanDatum.typeA 1) t hC ht) n,
      Hadic.completedPowerForm k e z ∈ Ideal.span {(X : k⟦X⟧)} := fun z hz => by
    induction hz using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨x, rfl⟩ := hz
      rw [he]
      refine Ideal.mem_of_dvd _ (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)) ?_
      simpa [e] using rankOneRep_mem hC ht (x i).2
    | zero => rw [map_zero]; exact zero_mem _
    | add z₁ z₂ _ _ h₁ h₂ => rw [map_add]; exact add_mem h₁ h₂
    | smul r z _ h => rw [Subring.smul_def, map_smul]; exact Ideal.mul_mem_left _ _ h
  intro h
  have h' := key _ h
  rw [he, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), Finset.prod_eq_one fun j hj => ?_,
    mul_one] at h'
  · exact rankOneRep_E_notMem (by simpa [e] using h')
  · simp [e, Finset.ne_of_mem_erase hj]

end RankOne

section TensorPower

variable {I : Type} (k : Type) [CommRing k] [Algebra ℚ k] (C : CartanDatum I) (t : k⟦X⟧)
  (M : Submodule (UhB.integerRing k t) (UhB k C t))

/-- Pure tensors. -/
theorem tprod_mem {n : ℕ} {x : Fin n → UhB k C t} (hx : ∀ i, x i ∈ M) :
    Hadic.toCompletion k _ (PiTensorProduct.tprod k⟦X⟧ x) ∈ tensorPower k C t M n :=
  Submodule.subset_span ⟨fun i => ⟨x i, hx i⟩, rfl⟩

/-- **The first tensor power** is the integral form itself. -/
theorem mem_tensorPower_one {x : UhB k C t} :
    Hadic.toCompletion k _ (PiTensorProduct.tprod k⟦X⟧ fun _ : Fin 1 => x) ∈ tensorPower k C t M 1 ↔
      x ∈ M := by
  refine ⟨fun h => ?_, fun h => tprod_mem k C t M fun _ => h⟩
  have key : ∀ z ∈ tensorPower k C t M 1, ∃ y ∈ M,
      Hadic.completionPiTensorOneEquiv k (UhB k C t) z =
      Hadic.toCompletion k (UhB k C t) y := fun z hz => by
    induction hz using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨y, rfl⟩ := hz
      exact ⟨y 0, (y 0).2, Hadic.completionPiTensorOneEquiv_tprod k _ _⟩
    | zero => exact ⟨0, zero_mem _, by rw [map_zero, map_zero]⟩
    | add z₁ z₂ _ _ h₁ h₂ =>
      obtain ⟨y₁, hy₁, e₁⟩ := h₁
      obtain ⟨y₂, hy₂, e₂⟩ := h₂
      exact ⟨y₁ + y₂, add_mem hy₁ hy₂, by rw [map_add, map_add, e₁, e₂]⟩
    | smul r z _ h =>
      obtain ⟨y, hy, e⟩ := h
      exact ⟨r • y, M.smul_mem r hy, by
        rw [Subring.smul_def, Subring.smul_def, map_smul, map_smul, e]⟩
  obtain ⟨y, hy, e⟩ := key _ h
  rw [Hadic.completionPiTensorOneEquiv_tprod] at e
  exact Hadic.toCompletion_injective k _ e ▸ hy

end TensorPower

end Published3.MixedFormSanity
