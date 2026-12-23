import Canon.Other.Proofs.HopfAlgebra.ModuleCategory
import Canon.Other.Proofs.Lemmas.QuantumGroup.QChoose
import Canon.Other.Proofs.Lemmas.QuantumGroup.WeylModule

/-!
# Weights of tensor products at every parameter

The coproduct of a binomial element is
`Δ [K; 0; t] = ∑_{a + b = t} K^(-b) [K; 0; a] ⊗ K^a [K; 0; b]`. With the matching sum formula for
Gaussian binomials it follows that the tensor product of vectors of weights `μ` and `ν` has weight
`μ + ν`, so that modules of type one are closed under tensor products.

## Main results

* `Canon.LusztigSpecialisation.tmul_mem_weightSpace`
* `Canon.LusztigSpecialisation.isTypeOne_tensor`
-/

noncomputable section

open TensorProduct Finset
open CategoryTheory MonoidalCategory

namespace Canon

section Scalars

variable {R : Type*} [CommRing R] (q : Rˣ)

/-- `q^n - q^(-n)`. -/
private def gap (n : ℤ) : R := ((q ^ n : Rˣ) : R) - ((q ^ (-n) : Rˣ) : R)

private lemma gap_split (a b : ℤ) :
    gap q (a + b) = ((q ^ (-b) : Rˣ) : R) * gap q a + ((q ^ a : Rˣ) : R) * gap q b := by
  simp only [gap, mul_sub, ← Units.val_mul, ← zpow_add]
  ring_nf

/-- Summing a term with weights that split the gap of `n + 1` by the two parts of `n + 1`. -/
private lemma sum_antidiagonal_gap {M : Type*} [AddCommGroup M] [Module R M] (n : ℕ)
    (T : ℕ → ℕ → M) :
    ∑ p ∈ antidiagonal n, ((((q ^ (-(p.2 : ℤ)) : Rˣ) : R) * gap q (p.1 + 1)) • T (p.1 + 1) p.2 +
        (((q ^ (p.1 : ℤ) : Rˣ) : R) * gap q (p.2 + 1)) • T p.1 (p.2 + 1)) =
      gap q (n + 1) • ∑ p ∈ antidiagonal (n + 1), T p.1 p.2 := by
  have e₁ := Nat.sum_antidiagonal_succ (n := n)
    (f := fun p : ℕ × ℕ => (((q ^ (-(p.2 : ℤ)) : Rˣ) : R) * gap q (p.1 : ℤ)) • T p.1 p.2)
  have e₂ := Nat.sum_antidiagonal_succ' (n := n)
    (f := fun p : ℕ × ℕ => (((q ^ (p.1 : ℤ) : Rˣ) : R) * gap q (p.2 : ℤ)) • T p.1 p.2)
  have h0 : gap q ((0 : ℕ) : ℤ) = 0 := by simp [gap]
  simp only [h0, mul_zero, zero_smul, zero_add, Nat.cast_succ] at e₁ e₂
  rw [sum_add_distrib, ← e₁, ← e₂, ← sum_add_distrib, smul_sum]
  refine sum_congr rfl fun p hp => ?_
  rw [← add_smul, ← gap_split, show ((p.1 : ℤ) + p.2) = n + 1 by
    exact_mod_cast mem_antidiagonal.1 hp]

/-- The sum formula for Gaussian binomials with integer upper entries. -/
theorem sum_qChoose_mul_qChoose [IsDomain R] (hq : ∀ n : ℤ, n ≠ 0 → q ^ n ≠ 1) (α β : ℤ) :
    ∀ t : ℕ, ∑ p ∈ antidiagonal t,
      (((q ^ α) ^ (-(p.2 : ℤ)) : Rˣ) : R) * qChoose q α p.1 *
        ((((q ^ β) ^ (p.1 : ℤ) : Rˣ) : R) * qChoose q β p.2) = qChoose q (α + β) t
  | 0 => by simp
  | t + 1 => by
    have hg : gap q ((t : ℤ) + 1) ≠ 0 := by
      intro h
      refine hq (2 * ((t : ℤ) + 1)) (by omega) ?_
      rw [show 2 * ((t : ℤ) + 1) = ((t : ℤ) + 1) - -((t : ℤ) + 1) by ring, zpow_sub,
        Units.ext (sub_eq_zero.1 h), mul_inv_cancel]
    refine mul_left_cancel₀ hg ?_
    have hr := qChoose_succ_mul q (α + β) t
    rw [show gap q ((t : ℤ) + 1) * qChoose q (α + β) (t + 1) = _ from hr,
      ← sum_qChoose_mul_qChoose hq α β t]
    have key := sum_antidiagonal_gap q t fun a b : ℕ =>
      (((q ^ α) ^ (-(b : ℤ)) : Rˣ) : R) * qChoose q α a *
        ((((q ^ β) ^ (a : ℤ) : Rˣ) : R) * qChoose q β b)
    simp only [smul_eq_mul] at key
    rw [← key, mul_sum]
    refine sum_congr rfl fun p hp => ?_
    have ha := qChoose_succ_mul q α p.1
    have hb := qChoose_succ_mul q β p.2
    have ht : (t : ℤ) = p.1 + p.2 := by exact_mod_cast (mem_antidiagonal.1 hp).symm
    simp only [gap, ← zpow_mul] at ha hb ⊢
    rw [ht]
    push_cast at ha hb ⊢
    have e₁ : ((q ^ (β * ((p.1 : ℤ) + 1)) : Rˣ) : R) =
        ((q ^ (β * (p.1 : ℤ)) : Rˣ) : R) * ((q ^ β : Rˣ) : R) := by
      rw [← Units.val_mul, ← zpow_add]; ring_nf
    have e₂ : ((q ^ (α * -((p.2 : ℤ) + 1)) : Rˣ) : R) =
        ((q ^ (α * -(p.2 : ℤ)) : Rˣ) : R) * ((q ^ (-α) : Rˣ) : R) := by
      rw [← Units.val_mul, ← zpow_add]; ring_nf
    have e₃ : ((q ^ (α + β - (p.1 + p.2)) : Rˣ) : R) - ((q ^ ((p.1 : ℤ) + p.2 - (α + β)) : Rˣ) : R)
      =
        ((q ^ (-(p.2 : ℤ)) : Rˣ) : R) *
            (((q ^ (α - p.1) : Rˣ) : R) - ((q ^ ((p.1 : ℤ) - α) : Rˣ) : R)) * ((q ^ β : Rˣ) : R) +
          ((q ^ (p.1 : ℤ) : Rˣ) : R) * ((q ^ (-α) : Rˣ) : R) *
            (((q ^ (β - p.2) : Rˣ) : R) - ((q ^ ((p.2 : ℤ) - β) : Rˣ) : R)) := by
      simp only [mul_sub, sub_mul, ← Units.val_mul, ← zpow_add]
      ring_nf
    rw [e₁, e₂, e₃]
    linear_combination
      (((q ^ (-(p.2 : ℤ)) : Rˣ) : R) * ((q ^ (α * -(p.2 : ℤ)) : Rˣ) : R) *
        ((q ^ (β * (p.1 : ℤ)) : Rˣ) : R) * ((q ^ β : Rˣ) : R) * qChoose q β p.2) * ha +
      (((q ^ (p.1 : ℤ) : Rˣ) : R) * ((q ^ (α * -(p.2 : ℤ)) : Rˣ) : R) *
        ((q ^ (-α) : Rˣ) : R) * ((q ^ (β * (p.1 : ℤ)) : Rˣ) : R) * qChoose q α p.1) * hb

end Scalars

namespace QuantumGroup

variable {I : Type*} {D : CartanDatum I} {X : Type*} [AddCommGroup X] {R : RootDatum D X} (i : I)

private lemma commute_K_kBinom (γ : X) (a : ℕ) :
    Commute (K γ : QuantumGroup R qVar) (kBinom i 0 a) := by
  induction a with
  | zero => exact Commute.one_right _
  | succ a ih =>
    refine ih.mul_right (Commute.smul_right ?_ _)
    simp only [Ki_eq]
    refine Commute.sub_right ?_ ?_ <;> refine Commute.smul_right ?_ _ <;>
      simp [commute_iff_eq, K_mul_K, add_comm]

/-- The coproduct of the binomial element `[K_i; 0; t]`. -/
theorem comul_kBinom : ∀ t : ℕ,
    Coalgebra.comul (R := RatFunc ℚ) (kBinom i 0 t : QuantumGroup R qVar) =
      ∑ p ∈ antidiagonal t, ((K ((-(p.2 : ℤ)) • R.root i) * kBinom i 0 p.1) ⊗ₜ[RatFunc ℚ]
        (K ((p.1 : ℤ) • R.root i) * kBinom i 0 p.2) :
          QuantumGroup R qVar ⊗[RatFunc ℚ] QuantumGroup R qVar)
  | 0 => by simp [kBinom, Algebra.TensorProduct.one_def]
  | t + 1 => by
    set u : (RatFunc ℚ)ˣ := qVar ^ D.d i with hu
    have hg : gap u ((t : ℤ) + 1) ≠ 0 :=
      qGap_ne_zero (parameterIsGeneric_qVar (D := D) i) (by omega)
    have hrec : ∀ a : ℕ, gap u ((a : ℤ) + 1) • (kBinom i 0 (a + 1) : QuantumGroup R qVar) =
        kBinom i 0 a * (((u ^ (-(a : ℤ)) : (RatFunc ℚ)ˣ) : RatFunc ℚ) • K (R.root i) -
          ((u ^ (a : ℤ) : (RatFunc ℚ)ˣ) : RatFunc ℚ) • K (-R.root i)) := fun a => by
      rw [kBinom_succ, Ki_eq, gap, ← mul_smul_comm, smul_smul,
        mul_inv_cancel₀ (qGap_ne_zero (parameterIsGeneric_qVar (D := D) i) (by omega)), one_smul,
        zero_sub, sub_zero]
    refine smul_right_injective _ hg ?_
    show gap u ((t : ℤ) + 1) • _ = gap u ((t : ℤ) + 1) • _
    rw [← map_smul, hrec t, ← Bialgebra.comulAlgHom_apply, map_mul, map_sub, map_smul, map_smul,
      Bialgebra.comulAlgHom_apply, Bialgebra.comulAlgHom_apply, Bialgebra.comulAlgHom_apply,
      comul_kBinom t, comul_K, comul_K,
      ← sum_antidiagonal_gap u t fun a b : ℕ =>
        ((K ((-(b : ℤ)) • R.root i) * kBinom i 0 a) ⊗ₜ[RatFunc ℚ]
          (K ((a : ℤ) • R.root i) * kBinom i 0 b) :
            QuantumGroup R qVar ⊗[RatFunc ℚ] QuantumGroup R qVar), sum_mul]
    refine sum_congr rfl fun p hp => ?_
    have ht : (t : ℤ) = p.1 + p.2 := by exact_mod_cast (mem_antidiagonal.1 hp).symm
    have hc : ∀ (x : ℕ) (γ : X), (kBinom i 0 x : QuantumGroup R qVar) * K γ = K γ * kBinom i 0 x :=
      fun x γ => (commute_K_kBinom i γ x).eq.symm
    have hk : ∀ (γ δ : X) (x : QuantumGroup R qVar), K γ * (K δ * x) = K (γ + δ) * x :=
      fun γ δ x => by rw [← mul_assoc, K_mul_K]
    rw [TensorProduct.smul_tmul', TensorProduct.smul_tmul', mul_smul, mul_smul,
      TensorProduct.smul_tmul' (gap u _), ← TensorProduct.tmul_smul (gap u ((p.2 : ℤ) + 1)),
      ← mul_smul_comm, ← mul_smul_comm, hrec p.1, hrec p.2, ht, zpow_add, neg_add, zpow_add,
      Units.val_mul, Units.val_mul]
    simp only [mul_sub, TensorProduct.sub_tmul, TensorProduct.tmul_sub, mul_smul_comm,
      TensorProduct.tmul_smul, ← TensorProduct.smul_tmul', smul_sub, smul_smul,
      Algebra.TensorProduct.tmul_mul_tmul, mul_assoc, hc, hk, Nat.cast_succ, add_smul, neg_smul,
      one_smul, neg_add]
    rw [mul_comm ((u ^ (-(p.1 : ℤ)) : (RatFunc ℚ)ˣ) : RatFunc ℚ),
      mul_comm ((u ^ (p.1 : ℤ) : (RatFunc ℚ)ˣ) : RatFunc ℚ)
        ((u ^ (-(p.2 : ℤ)) : (RatFunc ℚ)ˣ) : RatFunc ℚ)]
    abel

end QuantumGroup

namespace lusztigForm

variable {I : Type*} {D : CartanDatum I}

attribute [local instance] laurentRatFuncAlgebra scalarTower_generic isFractionRing_laurent
  isDedekindDomain_laurent

/-- The coproduct of `[K_i; 0; t]` in the integral form. -/
theorem comul_kBinom (i : I) (t : ℕ) :
    Coalgebra.comul (R := LaurentPolynomial ℚ) (kBinom D i 0 t) =
      ∑ p ∈ antidiagonal t, (K D (Finsupp.single i (-(p.2 : ℤ))) * kBinom D i 0 p.1) ⊗ₜ
        (K D (Finsupp.single i (p.1 : ℤ)) * kBinom D i 0 p.2) := by
  refine HopfSubalgebra.includeTensor_injective (K := RatFunc ℚ) (lusztigForm D) ?_
  rw [includeTensor_comul, map_sum]
  show Coalgebra.comul (R := RatFunc ℚ) (QuantumGroup.kBinom i 0 t : GenericQuantumGroup D) = _
  rw [QuantumGroup.comul_kBinom]
  refine sum_congr rfl fun p _ => ?_
  rw [HopfSubalgebra.includeTensor_tmul]
  simp [K, kBinom, CartanDatum.rootLattice]
  rfl

end lusztigForm

namespace LusztigSpecialisation

variable {I : Type*} {D : CartanDatum I} {k : Type*} [Field k] [CharZero k] {ζ : kˣ}

/-- The coproduct of the image of an element of the integral form, from one of its expressions. -/
theorem comul_ofForm_of_eq_sum {ι : Type*} {S : Finset ι} {u : lusztigForm D}
    {a b : ι → lusztigForm D}
    (h : Coalgebra.comul (R := LaurentPolynomial ℚ) u = ∑ j ∈ S, a j ⊗ₜ b j) :
    Coalgebra.comul (R := k) (ofForm D ζ u) = ∑ j ∈ S, ofForm D ζ (a j) ⊗ₜ[k] ofForm D ζ (b j) := by
  let := (evalLaurent ζ).toAlgebra
  change Coalgebra.comul (R := k) ((1 : k) ⊗ₜ[LaurentPolynomial ℚ] u) = _
  rw [TensorProduct.comul_tmul, CommSemiring.comul_apply, h, TensorProduct.tmul_sum, map_sum]
  exact sum_congr rfl fun j _ => by
    rw [AlgebraTensorModule.tensorTensorTensorComm_tmul]
    rfl

/-- An element of the specialisation acts on a tensor product through its coproduct. -/
theorem smul_tmul_of_comul_eq_sum {ι : Type*} {S : Finset ι} {h : LusztigSpecialisation D ζ}
    {a b : ι → LusztigSpecialisation D ζ}
    (hh : Coalgebra.comul (R := k) h = ∑ j ∈ S, a j ⊗ₜ[k] b j)
    (X Y : FinDimModule k (LusztigSpecialisation D ζ)) (x : X) (y : Y) :
    (X ⊗ Y : FinDimModule k _).action h (x ⊗ₜ[k] y) =
      ∑ j ∈ S, X.action (a j) x ⊗ₜ[k] Y.action (b j) y := by
  show FinDimModule.tensorAction X Y h (x ⊗ₜ[k] y) = _
  simp [FinDimModule.tensorAction, hh, Module.endTensorEndAlgHom_apply]

/-- On a vector of weight `μ` the power `n` of `K_i` is `ζ_i ^ (μ i * n)`. -/
theorem K_single_smul_of_weight {V : Type*} [AddCommGroup V] [Module k V]
    [Module (LusztigSpecialisation D ζ) V] [IsScalarTower k (LusztigSpecialisation D ζ) V]
    {μ : I → ℤ} {v : V} (hv : v ∈ weightSpace D ζ V μ) (i : I) (n : ℤ) :
    ofForm D ζ (lusztigForm.K D (Finsupp.single i n)) • v =
      ((((ζ ^ D.d i) ^ μ i) ^ n : kˣ) : k) • v := by
  set c : kˣ := (ζ ^ D.d i) ^ μ i
  have hadd : ∀ m n : ℤ, ofForm D ζ (lusztigForm.K D (Finsupp.single i (m + n))) • v =
      ofForm D ζ (lusztigForm.K D (Finsupp.single i m)) •
        ofForm D ζ (lusztigForm.K D (Finsupp.single i n)) • v := fun m n => by
    rw [← mul_smul, ← map_mul]
    congr 2
    exact Subtype.ext ((QuantumGroup.K_mul_K _ _).trans
      (congrArg QuantumGroup.K (Finsupp.single_add i m n).symm)).symm
  have h1 : ofForm D ζ (lusztigForm.K D (Finsupp.single i 1)) • v = (c : k) • v :=
    (mem_weightSpace.1 hv).1 i
  have h0 : ofForm D ζ (lusztigForm.K D (Finsupp.single i 0)) • v = v := by
    rw [show lusztigForm.K D (Finsupp.single i 0) = 1 from
      Subtype.ext (by simp [lusztigForm.K, QuantumGroup.K_zero]), map_one, one_smul]
  induction n using Int.induction_on with
  | zero => simpa using h0
  | succ n ih =>
    rw [add_comm, hadd, ih, smul_comm, h1, smul_smul, ← Units.val_mul, ← zpow_add_one, add_comm]
  | pred n ih =>
    have e := hadd (-(n : ℤ) - 1) 1
    rw [show -(n : ℤ) - 1 + 1 = -n by ring, ih, h1, smul_comm, ← inv_smul_eq_iff₀ c.ne_zero] at e
    rw [← e, smul_smul, zpow_sub_one, Units.val_mul, Units.val_inv_eq_inv_val, mul_comm]

/-- A tensor of weight vectors has the sum of the weights, at every parameter. -/
theorem tmul_mem_weightSpace {X Y : FinDimModule k (LusztigSpecialisation D ζ)} {μ ν : I → ℤ}
    {x : X} (hx : x ∈ weightSpace D ζ X μ) {y : Y} (hy : y ∈ weightSpace D ζ Y ν) :
    (x ⊗ₜ[k] y : TensorProduct k X Y) ∈
      weightSpace D ζ (X ⊗ Y : FinDimModule k (LusztigSpecialisation D ζ)) (μ + ν) := by
  refine (mem_weightSpace (V := (X ⊗ Y : FinDimModule k (LusztigSpecialisation D ζ)))).2
    ⟨fun i => ?_, fun i t => ?_⟩
  · show (X ⊗ Y : FinDimModule k _).action _ (x ⊗ₜ[k] y) = _
    rw [smul_tmul_of_comul_eq_sum (S := ({()} : Finset Unit)) (a := fun _ => ofForm D ζ _)
      (b := fun _ => ofForm D ζ _) (by
        rw [sum_singleton]
        exact (isGroupLikeElem_ofForm (lusztigForm.isGroupLikeElem_K D _)).comul_eq_tmul_self)
      X Y x y, sum_singleton, ← FinDimModule.smul_def X, ← FinDimModule.smul_def Y,
      (mem_weightSpace.1 hx).1 i, (mem_weightSpace.1 hy).1 i, TensorProduct.smul_tmul_smul,
      ← Units.val_mul, ← zpow_add, Pi.add_apply]
  · show (X ⊗ Y : FinDimModule k _).action _ (x ⊗ₜ[k] y) = _
    rw [smul_tmul_of_comul_eq_sum (comul_ofForm_of_eq_sum (lusztigForm.comul_kBinom i t)) X Y x y]
    have hval : ∀ p : ℕ × ℕ,
        X.action (ofForm D ζ (lusztigForm.K D (Finsupp.single i (-(p.2 : ℤ))) *
            lusztigForm.kBinom D i 0 p.1)) x ⊗ₜ[k]
          Y.action (ofForm D ζ (lusztigForm.K D (Finsupp.single i (p.1 : ℤ)) *
            lusztigForm.kBinom D i 0 p.2)) y =
        (((((ζ ^ D.d i) ^ μ i) ^ (-(p.2 : ℤ)) : kˣ) : k) * qChoose (ζ ^ D.d i) (μ i) p.1 *
          (((((ζ ^ D.d i) ^ ν i) ^ (p.1 : ℤ) : kˣ) : k) * qChoose (ζ ^ D.d i) (ν i) p.2)) •
            (x ⊗ₜ[k] y) := fun p => by
      rw [← FinDimModule.smul_def X, ← FinDimModule.smul_def Y, map_mul, map_mul, mul_smul,
        mul_smul, (mem_weightSpace.1 hx).2 i, (mem_weightSpace.1 hy).2 i, smul_comm _
          (qChoose _ _ _),
        smul_comm _ (qChoose _ (ν i) _), K_single_smul_of_weight hx, K_single_smul_of_weight hy,
        smul_smul, smul_smul, TensorProduct.smul_tmul_smul]
      congr 1
      ring
    rw [sum_congr rfl fun p _ => hval p, ← sum_smul]
    congr 1
    let L : (LaurentPolynomial ℚ)ˣ := lusztigForm.laurentQ ^ D.d i
    have hL : Units.map (evalLaurent ζ : LaurentPolynomial ℚ →* k) L = ζ ^ D.d i := by
      rw [map_pow, lusztigForm.evalLaurent_map_laurentQ]
    have hgen : ∀ n : ℤ, n ≠ 0 → L ^ n ≠ 1 := fun n hn h => by
      have h' := congrArg (Units.map (rationalLaurentHom : LaurentPolynomial ℚ →* RatFunc ℚ)) h
      rw [map_zpow, map_one, map_pow, lusztigForm.map_laurentQ] at h'
      exact QuantumGroup.parameterIsGeneric_qVar i n hn h'
    have e := congrArg (evalLaurent ζ) (sum_qChoose_mul_qChoose L hgen (μ i) (ν i) t)
    rw [map_sum, map_qChoose, hL] at e
    rw [Pi.add_apply, ← e]
    refine sum_congr rfl fun p _ => ?_
    rw [map_mul, map_mul, map_mul, map_qChoose, map_qChoose, hL, ← hL, ← map_zpow, ← map_zpow,
      ← map_zpow, ← map_zpow, hL]
    rfl

/-- A tensor product of modules of type one is of type one. -/
theorem isTypeOne_tensor {X Y : FinDimModule k (LusztigSpecialisation D ζ)}
    (hX : IsTypeOne D ζ X) (hY : IsTypeOne D ζ Y) :
    IsTypeOne D ζ (X ⊗ Y : FinDimModule k _) := by
  refine eq_top_iff.2 ?_
  rintro (t : TensorProduct k X Y) -
  induction t with
  | zero => exact zero_mem _
  | add t t' ht ht' => exact add_mem ht ht'
  | tmul x y =>
    have hx : x ∈ ⨆ a, weightSpace D ζ X a := by rw [hX]; trivial
    have hy : y ∈ ⨆ b, weightSpace D ζ Y b := by rw [hY]; trivial
    induction hx using Submodule.iSup_induction' with
    | mem a x hx =>
      induction hy using Submodule.iSup_induction' with
      | mem b y hy => exact Submodule.mem_iSup_of_mem (a + b) (tmul_mem_weightSpace hx hy)
      | zero => rw [TensorProduct.tmul_zero]; exact zero_mem _
      | add y y' _ _ h h' => rw [TensorProduct.tmul_add]; exact add_mem h h'
    | zero => rw [TensorProduct.zero_tmul]; exact zero_mem _
    | add x x' _ _ h h' => rw [TensorProduct.add_tmul]; exact add_mem h h'

end LusztigSpecialisation

end Canon

end
