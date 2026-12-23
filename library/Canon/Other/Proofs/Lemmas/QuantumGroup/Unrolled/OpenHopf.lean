import Canon.Other.Proofs.Lemmas.QuantumGroup.Unrolled.TypicalModules
import Canon.Other.Proofs.Category.PartialTrace
import Canon.Other.Proofs.Category.Ribbon.Pivotal
import Canon.Other.Proofs.QuantumGroup.Unrolled.Ribbon
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.RingTheory.RootsOfUnity.Lemmas
import Mathlib.FieldTheory.KummerExtension

/-!
# The open Hopf link of two modules `V_α`, `V_β`

Closing `V_β` in the double braiding with `V_α` gives the scalar `∑ q^(α ν)`, over the weights
`ν` of `V_β`. Its product with the modified dimension of `α` is `(-1)^(r-1) r q^(α β)`, which is
symmetric in the two parameters.
-/

noncomputable section

open CategoryTheory MonoidalCategory Finset
open scoped TensorProduct

namespace Canon.UnrolledWeightModule

open UnrolledQuantumGroup

variable {r : ℕ} [r.AtLeastTwo]

lemma pivotalEvaluation_tmul (W : UnrolledWeightModule r) (w : W.obj) (φ : Module.Dual ℂ W.obj) :
    linearMap (pivotalEvaluation W) (w ⊗ₜ[ℂ] φ) = φ (W.obj.action (Kinv ^ (r - 1)) w) := by
  have e : (PivotalCategory.pivotalIso W).hom = (pivotIso W).hom := by
    show (twistIso W).hom ≫ drinfeldMorphism W = _
    rw [twistIso_eq_balancing]
    let := pivotal (r := r)
    exact pivotalBalancing_comp_drinfeldMorphism W
  rw [pivotalEvaluation, e]
  rfl

lemma coevaluation_highestWeightModule (β : ℂ) :
    linearMap (η_ (highestWeightModule r β) (highestWeightModule r β)ᘁ) (1 : ℂ) =
      ∑ j : Fin r, (Pi.single j 1 : Fin r → ℂ) ⊗ₜ[ℂ]
        (LinearMap.proj j : Module.Dual ℂ (Fin r → ℂ)) := by
  show coevaluation ℂ (Fin r → ℂ) 1 = _
  apply ((dualTensorHomEquiv ℂ (Fin r → ℂ) (Fin r → ℂ)).injective.comp
    (TensorProduct.comm ℂ (Fin r → ℂ) _).injective)
  show dualTensorHom ℂ _ _ (TensorProduct.comm ℂ _ _ _) =
    dualTensorHom ℂ _ _ (TensorProduct.comm ℂ _ _ _)
  ext v i
  simp [coevaluation_apply_one, map_sum, Pi.single_apply, Finset.sum_apply]
  have h := (Module.Basis.ofVectorSpace ℂ (Fin r → ℂ)).sum_repr (Pi.single v 1)
  refine (Eq.trans ?_ (congrFun h i)).trans ?_
  · simp [Finset.sum_apply]
  · simp [Pi.single_apply, apply_ite (fun f : Fin r → ℂ => f i), eq_comm]

/-- Closing up a factor through dual families, as a sum over them. -/
lemma closure_apply {V W ι : Type*} [Fintype ι] [AddCommGroup V] [Module ℂ V] [AddCommGroup W]
    [Module ℂ W] (f : V ⊗[ℂ] W →ₗ[ℂ] V ⊗[ℂ] W) (g : W →ₗ[ℂ] W)
    (ev : W ⊗[ℂ] Module.Dual ℂ W →ₗ[ℂ] ℂ) (hev : ∀ w φ, ev (w ⊗ₜ[ℂ] φ) = φ (g w)) (x : V)
    (b : ι → W) (φ : ι → Module.Dual ℂ W) :
    TensorProduct.rid ℂ V (LinearMap.lTensor V ev (TensorProduct.assoc ℂ V W (Module.Dual ℂ W)
      (LinearMap.rTensor (Module.Dual ℂ W) f ((TensorProduct.assoc ℂ V W (Module.Dual ℂ W)).symm
        (x ⊗ₜ[ℂ] ∑ j, b j ⊗ₜ[ℂ] φ j))))) =
      ∑ j, TensorProduct.rid ℂ V
        (TensorProduct.map LinearMap.id (φ j ∘ₗ g) (f (x ⊗ₜ[ℂ] b j))) := by
  simp only [TensorProduct.tmul_sum, map_sum, TensorProduct.assoc_symm_tmul,
    LinearMap.rTensor_tmul]
  refine Finset.sum_congr rfl fun j _ => congrArg _ ?_
  induction f (x ⊗ₜ[ℂ] b j) using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp [TensorProduct.add_tmul, ha, hb]
  | tmul a b => simp [hev]

/-- A closing functional that kills all terms but the first. -/
lemma rid_map_sum {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    {r : ℕ} (hr : 0 < r) (ψ : W →ₗ[ℂ] ℂ) (c : ℂ) (k : ℕ → ℂ) (a : ℕ → V) (b : ℕ → W) (z : ℂ)
    (h : ∀ n, ψ (b n) = if n = 0 then z else 0) :
    TensorProduct.rid ℂ V (TensorProduct.map LinearMap.id ψ
      (c • ∑ n ∈ range r, k n • (a n ⊗ₜ[ℂ] b n))) = (c * k 0 * z) • a 0 := by
  simp only [map_smul, map_sum, TensorProduct.map_tmul, TensorProduct.rid_tmul, h,
    LinearMap.id_apply, ite_smul, zero_smul, smul_ite, smul_zero, smul_smul, Finset.smul_sum,
    Finset.sum_ite_eq', mem_range.2 hr, if_true]

lemma apply_eq_zero_of_mem_weightSpace {β ν : ℂ} {j : Fin r} {v : Fin r → ℂ}
    (hv : v ∈ weightSpace (highestWeightModule r β).obj ν) (h : ν ≠ hwWeight r β j) : v j = 0 :=
  (mul_eq_mul_right_iff.1 ((hwDiag_apply (fun i => hwWeight r β i) v j).symm.trans
    (congrFun ((highestWeightModule_H v).symm.trans (mem_weightSpace.1 hv)) j))).resolve_left
      fun e => h e.symm

lemma E_pow_single_zero (α : ℂ) {n : ℕ} (hn : 0 < n) :
    (highestWeightModule r α).obj.action (E ^ n) (Pi.single ⟨0, NeZero.pos r⟩ 1 : Fin r → ℂ) =
      (0 : Fin r → ℂ) := by
  have h1 : (highestWeightModule r α).obj.action E (Pi.single ⟨0, NeZero.pos r⟩ 1 : Fin r → ℂ) =
      (0 : Fin r → ℂ) := by
    refine (highestWeightModule_E _).trans (funext fun i => ?_)
    by_cases hi : (i : ℕ) + 1 < r
    · exact (hwE_apply _ _ i hi).trans (by simp)
    · exact hwE_apply_last _ _ i (by omega)
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [Nat.succ_eq_add_one, add_comm, pow_succ, map_mul]
  exact (congrArg ((highestWeightModule r α).obj.action (E ^ m)) h1).trans (map_zero _)

/-- The two braidings of `v₀` past a standard vector of `V_β`. -/
lemma doubleBraiding_single (α β : ℂ) (j : Fin r) :
    linearMap ((β_ (highestWeightModule r α) (highestWeightModule r β)).hom ≫
        (β_ (highestWeightModule r β) (highestWeightModule r α)).hom)
      ((Pi.single ⟨0, NeZero.pos r⟩ 1 : Fin r → ℂ) ⊗ₜ[ℂ] (Pi.single j 1 : Fin r → ℂ)) =
      qPow r (hwWeight r α (0 : ℕ) * hwWeight r β j / 2) • ∑ n ∈ range r,
        (rMatrixCoeff r n *
          qPow r ((hwWeight r β j + 2 * n) * (hwWeight r α (0 : ℕ) - 2 * n) / 2)) •
          ((highestWeightModule r α).obj.action (F ^ n)
              (Pi.single ⟨0, NeZero.pos r⟩ 1 : Fin r → ℂ) ⊗ₜ[ℂ]
            (highestWeightModule r β).obj.action (E ^ n) (Pi.single j 1 : Fin r → ℂ)) := by
  have h0 := single_mem_weightSpace α (⟨0, NeZero.pos r⟩ : Fin r)
  have hj := single_mem_weightSpace β j
  rw [show linearMap ((β_ (highestWeightModule r α) (highestWeightModule r β)).hom ≫
        (β_ (highestWeightModule r β) (highestWeightModule r α)).hom) =
      linearMap (β_ (highestWeightModule r β) (highestWeightModule r α)).hom ∘ₗ
        linearMap (β_ (highestWeightModule r α) (highestWeightModule r β)).hom from rfl,
    LinearMap.comp_apply]
  refine (congrArg (linearMap (β_ (highestWeightModule r β) (highestWeightModule r α)).hom)
    ((rMatrixBraiding_tmul h0 hj).trans (Finset.sum_eq_single 0 ?_ ?_))).trans ?_
  · intro n _ hn
    rw [E_pow_single_zero α (Nat.pos_of_ne_zero hn)]
    exact (congrArg (_ • ·) (TensorProduct.tmul_zero _ _)).trans (smul_zero _)
  · exact fun h => absurd (mem_range.2 (NeZero.pos r)) h
  · refine (map_smul _ _ _).trans (congrArg₂ (· • ·) (by simp [rMatrixCoeff]) ?_)
    rw [pow_zero, pow_zero, map_one, map_one]
    exact rMatrixBraiding_tmul hj h0

/-- Closing `V_β` in the double braiding with `V_α` gives the scalar `∑ q^(α ν)`. -/
theorem rightPartialTrace_doubleBraiding (α β : ℂ) :
    rightPartialTrace (highestWeightModule r β)
        ((β_ (highestWeightModule r α) (highestWeightModule r β)).hom ≫
          (β_ (highestWeightModule r β) (highestWeightModule r α)).hom) =
      (∑ j : Fin r, qPow r (α * hwWeight r β j)) • 𝟙 (highestWeightModule r α) := by
  set V := highestWeightModule r α
  set W := highestWeightModule r β
  set e : Fin r → ℂ := Pi.single ⟨0, NeZero.pos r⟩ 1 with he
  set f := (β_ V W).hom ≫ (β_ W V).hom
  let ψ : Fin r → W.obj →ₗ[ℂ] ℂ := fun j =>
    (LinearMap.proj j : (Fin r → ℂ) →ₗ[ℂ] ℂ) ∘ₗ W.obj.action (Kinv ^ (r - 1))
  refine hom_ext_highest ?_
  have expand : linearMap (rightPartialTrace W f) e =
      ∑ j : Fin r, TensorProduct.rid ℂ V.obj (TensorProduct.map LinearMap.id (ψ j)
        (linearMap f (e ⊗ₜ[ℂ] (Pi.single j 1 : Fin r → ℂ)))) := by
    refine Eq.trans ?_ (closure_apply (V := V.obj) (W := W.obj) (linearMap f)
      (W.obj.action (Kinv ^ (r - 1))) (linearMap (pivotalEvaluation W))
      (pivotalEvaluation_tmul W) e (fun j : Fin r => (Pi.single j 1 : Fin r → ℂ))
      (fun j => (LinearMap.proj j : Module.Dual ℂ (Fin r → ℂ))))
    exact congrArg (fun u => TensorProduct.rid ℂ V.obj (LinearMap.lTensor V.obj
      (linearMap (pivotalEvaluation W)) (TensorProduct.assoc ℂ V.obj W.obj (Module.Dual ℂ W.obj)
        (LinearMap.rTensor (Module.Dual ℂ W.obj) (linearMap f)
          ((TensorProduct.assoc ℂ V.obj W.obj (Module.Dual ℂ W.obj)).symm (e ⊗ₜ[ℂ] u))))))
      (coevaluation_highestWeightModule β)
  have term : ∀ j : Fin r, TensorProduct.rid ℂ V.obj (TensorProduct.map LinearMap.id (ψ j)
      (linearMap f (e ⊗ₜ[ℂ] (Pi.single j 1 : Fin r → ℂ)))) =
      qPow r (α * hwWeight r β j) • e := by
    intro j
    have val : ∀ n : ℕ, ψ j (W.obj.action (E ^ n) (Pi.single j 1 : Fin r → ℂ)) =
        if n = 0 then qPow r (-hwWeight r β j) ^ (r - 1) else 0 := by
      intro n
      have hw := E_pow_mem_weightSpace (single_mem_weightSpace β j) n
      have hk : W.obj.action (Kinv ^ (r - 1)) (W.obj.action (E ^ n) (Pi.single j 1 : Fin r → ℂ)) =
          qPow r (-((r - 1 : ℕ) * (hwWeight r β j + 2 * n))) •
            W.obj.action (E ^ n) (Pi.single j 1 : Fin r → ℂ) := action_Kinv_pow W.property hw _
      refine (congrArg (LinearMap.proj j : (Fin r → ℂ) →ₗ[ℂ] ℂ) hk).trans
          ((map_smul _ _ _).trans ?_)
      split_ifs with hn
      · subst hn
        rw [pow_zero, map_one]
        show qPow r _ * (Pi.single j 1 : Fin r → ℂ) j = _
        rw [Pi.single_eq_same, mul_one, ← qPow_nat_mul]
        congr 1; push_cast; ring
      · show qPow r _ * _ = 0
        refine mul_eq_zero_of_right _ (apply_eq_zero_of_mem_weightSpace hw fun h => hn ?_)
        exact_mod_cast (show ((n : ℕ) : ℂ) = 0 by linear_combination h / 2)
    refine (congrArg (fun t => TensorProduct.rid ℂ V.obj (TensorProduct.map LinearMap.id (ψ j) t))
      (doubleBraiding_single α β j)).trans
          ((rid_map_sum (NeZero.pos r) (ψ j) _ _ _ _ _ val).trans ?_)
    rw [pow_zero, map_one]
    show _ • e = _ • e
    congr 1
    rw [rMatrixCoeff, ← qPow_nat_mul]
    simp only [mul_zero, pow_zero, Finset.range_zero, Finset.prod_empty, div_one, one_mul,
      Nat.cast_zero, zero_mul, zero_div, qPow_zero, add_zero, sub_zero, ← qPow_add]
    congr 1
    rw [Nat.cast_sub (NeZero.pos r), hwWeight]
    push_cast; ring
  refine (expand.trans (Finset.sum_congr rfl fun j _ => term j)).trans ?_
  exact (Finset.sum_smul).symm

/-- The product of the modified dimension and the scalar of the open Hopf link is symmetric. -/
theorem modifiedDim_mul_sum {α : ℂ} (hα : α ∈ typicalParameters r) (β : ℂ) :
    modifiedDim r α * ∑ j : Fin r, qPow r (α * hwWeight r β j) =
      (-1) ^ (r - 1) * r * qPow r (α * β) := by
  set X : ℂ := qPow r (-(2 * α))
  have hζ : IsPrimitiveRoot (qPow r 2) r := by
    rw [show qPow r 2 = Complex.exp (2 * Real.pi * Complex.I / r) by rw [qPow]; ring_nf]
    exact Complex.isPrimitiveRoot_exp r (NeZero.ne r)
  obtain ⟨n, hn⟩ : ∃ n, r = n + 1 := ⟨r - 1, by have := NeZero.pos r; omega⟩
  -- `∏ (1 - ζ^i X) = ∑ X^i`
  have hprod : ∏ i ∈ range (r - 1), (1 - qPow r 2 ^ (i + 1) * X) = ∑ i ∈ range r, X ^ i := by
    by_cases hX : X = 1
    · rw [hX, show r - 1 = n by omega]
      simp only [one_pow, sum_const, card_range, nsmul_eq_mul, mul_one]
      exact ((hn ▸ hζ : IsPrimitiveRoot (qPow r 2) (n + 1)).prod_one_sub_pow_eq_order).trans
        (by rw [hn]; push_cast; ring)
    · refine mul_left_cancel₀ (sub_ne_zero.2 (Ne.symm hX) : (1 : ℂ) - X ≠ 0) ?_
      rw [mul_neg_geom_sum]
      have h := congrArg (Polynomial.eval (1 : ℂ))
        (X_pow_sub_C_eq_prod hζ (NeZero.pos r) (rfl : X ^ r = X ^ r))
      simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C,
        one_pow, Polynomial.eval_prod] at h
      rw [h, hn, Nat.add_sub_cancel, prod_range_succ', pow_zero, one_mul, mul_comm]
  have hfac : ∀ x, qBracket r x = qPow r x * (1 - qPow r (-(2 * x))) := fun x => by
    rw [qBracket, mul_sub, mul_one, ← qPow_add]; ring_nf
  have hsum : ∑ j : Fin r, qPow r (α * hwWeight r β j) =
      qPow r (α * β + α * (r - 1)) * ∑ i ∈ range r, X ^ i := by
    rw [Fin.sum_univ_eq_sum_range (fun j => qPow r (α * hwWeight r β j)), mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [← qPow_nat_mul, ← qPow_add, hwWeight]; congr 1; ring
  have hper : ∀ (x : ℂ) (i : ℕ), qPow r (-(2 * (x + r - (i + 1 : ℕ)))) =
      qPow r 2 ^ (i + 1) * qPow r (-(2 * x)) := fun x i => by
    have h : qPow r (-(2 * (r : ℂ))) = 1 :=
      (qPow_eq_one_iff (NeZero.ne r)).2 ⟨-1, by push_cast; ring⟩
    rw [← qPow_nat_mul, ← qPow_add]
    conv_rhs => rw [← mul_one (qPow r _), ← h, ← qPow_add]
    congr 1; push_cast; ring
  have hden : ∏ i ∈ range (r - 1), qBracket r (α + r - (i + 1 : ℕ)) =
      (∏ i ∈ range (r - 1), qPow r ((r : ℂ) - (i + 1 : ℕ))) * qPow r (α * (r - 1)) *
        ∑ i ∈ range r, X ^ i := by
    rw [← hprod, show qPow r (α * ((r : ℂ) - 1)) = qPow r α ^ (r - 1) by
      rw [← qPow_nat_mul, Nat.cast_sub (NeZero.pos r)]; congr 1; push_cast; ring,
      ← card_range (r - 1), ← prod_const, card_range, ← prod_mul_distrib, ← prod_mul_distrib]
    refine prod_congr rfl fun i _ => ?_
    rw [hfac, hper, ← qPow_add]
    congr 2; ring
  have hnum : ∏ i ∈ range (r - 1), qBracket r (i + 1 : ℕ) =
      (∏ i ∈ range (r - 1), qPow r ((r : ℂ) - (i + 1 : ℕ))) * r := by
    rw [show (∏ i ∈ range (r - 1), qBracket r (i + 1 : ℕ)) =
        ∏ i ∈ range (r - 1), qBracket r ((r : ℂ) - (i + 1 : ℕ)) by
      rw [← prod_range_reflect]
      refine prod_congr rfl fun i hi => congrArg _ ?_
      have := mem_range.1 hi
      rw [show r - 1 - 1 - i + 1 = r - (i + 1) by omega, Nat.cast_sub (by omega)]]
    have h1 : ∏ i ∈ range (r - 1), (1 - qPow r 2 ^ (i + 1)) = (r : ℂ) := by
      rw [show r - 1 = n by omega]
      exact ((hn ▸ hζ : IsPrimitiveRoot (qPow r 2) (n + 1)).prod_one_sub_pow_eq_order).trans
        (by rw [hn]; push_cast; ring)
    refine Eq.trans ?_ (congrArg ((∏ i ∈ range (r - 1), qPow r ((r : ℂ) - (i + 1 : ℕ))) * ·) h1)
    rw [← prod_mul_distrib]
    refine prod_congr rfl fun i _ => ?_
    have := hper 0 i
    simp only [zero_add, mul_zero, neg_zero, qPow_zero, mul_one] at this
    rw [hfac, this]
  have hne : ∏ i ∈ range (r - 1), qBracket r (α + r - (i + 1 : ℕ)) ≠ 0 := by
    refine prod_ne_zero_iff.2 fun i hi => ?_
    have hi' : i + 1 < r := by have := mem_range.1 hi; omega
    rw [ne_eq, qBracket_eq_zero_iff (NeZero.ne r)]
    rintro ⟨m, hm⟩
    rcases hα with h | ⟨k, rfl⟩
    · exact h (r * m - r + (i + 1 : ℕ)) (by push_cast at hm ⊢; linear_combination hm)
    · have h1 : (k * r + r - (i + 1 : ℕ) : ℤ) = r * m := by exact_mod_cast hm
      have h2 : (r : ℤ) ∣ (i + 1 : ℕ) := ⟨k + 1 - m, by linear_combination -h1⟩
      exact absurd (Nat.le_of_dvd i.succ_pos (Int.natCast_dvd_natCast.1 h2)) (by omega)
  rw [hden] at hne
  have hP := left_ne_zero_of_mul (left_ne_zero_of_mul hne)
  have hQ := right_ne_zero_of_mul (left_ne_zero_of_mul hne)
  have hS := right_ne_zero_of_mul hne
  rw [modifiedDim, prod_div_distrib, hsum, hnum, hden, qPow_add]
  generalize ∏ i ∈ range (r - 1), qPow r ((r : ℂ) - (i + 1 : ℕ)) = P at *
  generalize qPow r (α * ((r : ℂ) - 1)) = Q at *
  generalize ∑ i ∈ range r, X ^ i = S at *
  field_simp

lemma sum_qPow_ne_zero {α : ℂ} (hα : α ∈ typicalParameters r) (β : ℂ) :
    ∑ j : Fin r, qPow r (α * hwWeight r β j) ≠ 0 := fun h => by
  have e := modifiedDim_mul_sum hα β
  rw [h, mul_zero] at e
  exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero))
    (Nat.cast_ne_zero.2 (NeZero.ne r))) (qPow_ne_zero _ _) e.symm

/-- At `r = 2` the modified dimension of `1 / 2` is `-√2`. -/
lemma modifiedDim_two_half : modifiedDim 2 (1 / 2) = -(Real.sqrt 2 : ℂ) := by
  have hmem : (1 / 2 : ℂ) ∈ typicalParameters 2 := by
    refine Or.inl fun n h => ?_
    have : (2 * n : ℤ) = 1 := by exact_mod_cast (show (2 : ℂ) * n = 1 by rw [← h]; norm_num)
    omega
  have e := modifiedDim_mul_sum hmem 0
  have hs : qPow 2 (1 / 2) + qPow 2 (-(1 / 2)) = (Real.sqrt 2 : ℂ) := by
    have h := Complex.two_cos (Real.pi / 4 : ℂ)
    have hc : Complex.cos (Real.pi / 4 : ℂ) = ((Real.sqrt 2 / 2 : ℝ) : ℂ) := by
      rw [← Real.cos_pi_div_four]; push_cast; rfl
    rw [hc] at h
    push_cast at h
    rw [qPow, qPow]
    refine Eq.trans ?_ (h.symm.trans (by ring))
    congr 1 <;> congr 1 <;> ring
  simp only [Fin.sum_univ_two, Fin.val_zero, Fin.val_one, hwWeight] at e
  norm_num at e
  norm_num at hs
  rw [hs] at e
  have hsq : (Real.sqrt 2 : ℂ) * Real.sqrt 2 = 2 := by
    exact_mod_cast Real.mul_self_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have hne : (Real.sqrt 2 : ℂ) ≠ 0 := fun h0 => by rw [h0] at hsq; norm_num at hsq
  norm_num
  refine mul_right_cancel₀ hne ?_
  rw [e, neg_mul, hsq]

end Canon.UnrolledWeightModule
