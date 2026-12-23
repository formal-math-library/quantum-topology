import Canon.Other.Proofs.Lemmas.QuantumGroup.Unrolled.OpenHopf

/-!
# The negative open Hopf link of two modules `V_α`, `V_β`

Closing `V_β` in the inverse double braiding with `V_α` gives the scalar `∑ q^(-α ν)` over the
weights `ν` of `V_β`. It is read off at the lowest vector of `V_α`, which `F` kills.
-/

noncomputable section

open CategoryTheory MonoidalCategory Finset
open scoped TensorProduct

namespace Canon.UnrolledWeightModule

open UnrolledQuantumGroup

variable {r : ℕ} [r.AtLeastTwo]

variable (r) in
/-- The index of the lowest standard vector. -/
abbrev lastIndex : Fin r := ⟨r - 1, Nat.sub_lt (NeZero.pos r) one_pos⟩

/-- The coordinate functional `e_i* ⊗ e_j*` of `V_α ⊗ V_β`. -/
def coordPair (i j : Fin r) : (Fin r → ℂ) ⊗[ℂ] (Fin r → ℂ) →ₗ[ℂ] ℂ :=
  TensorProduct.lift ((LinearMap.mul ℂ ℂ).compl₁₂
    (LinearMap.proj i : (Fin r → ℂ) →ₗ[ℂ] ℂ) (LinearMap.proj j : (Fin r → ℂ) →ₗ[ℂ] ℂ))

omit [r.AtLeastTwo] in
@[simp] lemma coordPair_tmul (i j : Fin r) (v w : Fin r → ℂ) :
    coordPair i j (v ⊗ₜ[ℂ] w) = v i * w j := rfl

lemma F_pow_single_last (α : ℂ) {n : ℕ} (hn : 0 < n) :
    (highestWeightModule r α).obj.action (F ^ n) (Pi.single (lastIndex r) 1 : Fin r → ℂ) =
      (0 : Fin r → ℂ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [Nat.succ_eq_add_one, add_comm, pow_succ, map_mul]
  refine (congrArg ((highestWeightModule r α).obj.action (F ^ m)) ?_).trans (map_zero _)
  refine (highestWeightModule_F _).trans (funext fun ⟨j, hj⟩ => ?_)
  cases j with
  | zero => exact hwF_apply_zero _ ⟨0, hj⟩ rfl
  | succ j =>
    refine (hwF_apply_succ _ j hj).trans ?_
    have hne : (⟨j, by omega⟩ : Fin r) ≠ lastIndex r := fun h => by
      have := Fin.ext_iff.1 h
      simp at this
      omega
    exact Pi.single_eq_of_ne hne _

/-- The last coordinate of `Eⁿ v` only sees `n = 0`. -/
lemma E_pow_apply_last (α : ℂ) {n : ℕ} (hn : 0 < n) (v : Fin r → ℂ) :
    ((highestWeightModule r α).obj.action (E ^ n) v : Fin r → ℂ) (lastIndex r) = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [Nat.succ_eq_add_one, pow_add, pow_one, map_mul]
  exact (congrFun (highestWeightModule_E _) _).trans
    (hwE_apply_last _ _ _ (by have := NeZero.pos r; simp; omega))

/-- The inverse of the other braiding at the lowest vector. -/
lemma braiding_inv_single_last (α β : ℂ) (j : Fin r) :
    linearMap (β_ (highestWeightModule r β) (highestWeightModule r α)).inv
        ((Pi.single (lastIndex r) 1 : Fin r → ℂ) ⊗ₜ[ℂ] (Pi.single j 1 : Fin r → ℂ)) =
      qPow r (-(hwWeight r β j * hwWeight r α (lastIndex r) / 2)) •
        ((Pi.single j 1 : Fin r → ℂ) ⊗ₜ[ℂ] (Pi.single (lastIndex r) 1 : Fin r → ℂ)) := by
  let V := highestWeightModule r α
  let W := highestWeightModule r β
  let x : (W ⊗ V).obj :=
    (Pi.single j 1 : Fin r → ℂ) ⊗ₜ[ℂ] (Pi.single (lastIndex r) 1 : Fin r → ℂ)
  let y : (V ⊗ W).obj :=
    (Pi.single (lastIndex r) 1 : Fin r → ℂ) ⊗ₜ[ℂ] (Pi.single j 1 : Fin r → ℂ)
  let c := qPow r (hwWeight r β j * hwWeight r α (lastIndex r) / 2)
  have h : linearMap (β_ W V).hom x =
      c • y := by
    refine (rMatrixBraiding_tmul (single_mem_weightSpace β j)
      (single_mem_weightSpace α (lastIndex r))).trans ((Finset.sum_eq_single 0 ?_ ?_).trans ?_)
    · intro n _ hn
      rw [F_pow_single_last α (Nat.pos_of_ne_zero hn)]
      exact (congrArg (_ • ·) (TensorProduct.zero_tmul _ _)).trans (smul_zero _)
    · exact fun h => absurd (mem_range.2 (NeZero.pos r)) h
    · refine congrArg₂ (· • ·) ?_ ?_
      · simp [c, rMatrixCoeff_zero]
      · rw [pow_zero, pow_zero, map_one, map_one]; rfl
  have h' : linearMap (β_ W V).inv (linearMap (β_ W V).hom x) = x :=
    congrArg (fun g => linearMap g x) (β_ W V).hom_inv_id
  rw [h] at h'
  rw [map_smul] at h'
  show linearMap (β_ W V).inv y = qPow r _ • x
  rw [← h', smul_smul]
  refine ((one_smul ℂ _).symm.trans (congrArg (· • _) ?_))
  rw [← qPow_add, neg_add_cancel, qPow_zero]

/-- A coordinate at the lowest vector of `V_α` passes through the braiding as a scalar. -/
lemma coordPair_braiding (α β : ℂ) (j : Fin r)
    (t : (highestWeightModule r α ⊗ highestWeightModule r β).obj) :
    (coordPair j (lastIndex r) :
        (highestWeightModule r β ⊗ highestWeightModule r α).obj →ₗ[ℂ] ℂ)
        (linearMap (β_ (highestWeightModule r α) (highestWeightModule r β)).hom t) =
      qPow r (hwWeight r α (lastIndex r) * hwWeight r β j / 2) *
        (coordPair (lastIndex r) j :
          (highestWeightModule r α ⊗ highestWeightModule r β).obj →ₗ[ℂ] ℂ) t := by
  refine LinearMap.congr_fun
    (f := (coordPair j (lastIndex r) :
        (highestWeightModule r β ⊗ highestWeightModule r α).obj →ₗ[ℂ] ℂ) ∘ₗ
      linearMap (β_ (highestWeightModule r α) (highestWeightModule r β)).hom)
    (g := qPow r (hwWeight r α (lastIndex r) * hwWeight r β j / 2) • (coordPair (lastIndex r) j :
          (highestWeightModule r α ⊗ highestWeightModule r β).obj →ₗ[ℂ] ℂ)) ?_ t
  refine ((Pi.basisFun ℂ (Fin r)).tensorProduct (Pi.basisFun ℂ (Fin r))).ext fun p => ?_
  obtain ⟨i, l⟩ := p
  rw [Module.Basis.tensorProduct_apply, Pi.basisFun_apply, Pi.basisFun_apply]
  refine Eq.trans ?_ (congrArg (qPow r _ * ·) (coordPair_tmul (lastIndex r) j _ _).symm)
  refine (congrArg (coordPair j (lastIndex r))
    (rMatrixBraiding_tmul (single_mem_weightSpace α i) (single_mem_weightSpace β l))).trans ?_
  refine (map_sum _ _ _).trans ((Finset.sum_eq_single 0 ?_ ?_).trans ?_)
  · intro n _ hn
    refine (map_smul _ _ _).trans (mul_eq_zero_of_right _ ?_)
    exact (coordPair_tmul _ _ _ _).trans
      (mul_eq_zero_of_right _ (E_pow_apply_last α (Nat.pos_of_ne_zero hn) _))
  · exact fun h => absurd (mem_range.2 (NeZero.pos r)) h
  · refine (map_smul _ _ _).trans ?_
    rw [pow_zero, pow_zero, map_one, map_one, rMatrixCoeff_zero, one_mul, Nat.cast_zero,
      mul_zero, add_zero, sub_zero]
    show qPow r _ * (((Pi.single l 1 : Fin r → ℂ) j) * (Pi.single i 1 : Fin r → ℂ) (lastIndex r))
      = _
    by_cases hi : lastIndex r = i
    · by_cases hl : j = l
      · subst hi hl; simp
      · simp [Pi.single_eq_of_ne hl]
    · simp [Pi.single_eq_of_ne hi]

/-- The diagonal coordinate of the inverse double braiding at the lowest vector. -/
lemma inverseDoubleBraiding_coord (α β : ℂ) (j : Fin r) :
    coordPair (lastIndex r) j
        (linearMap ((β_ (highestWeightModule r β) (highestWeightModule r α)).inv ≫
          (β_ (highestWeightModule r α) (highestWeightModule r β)).inv)
          ((Pi.single (lastIndex r) 1 : Fin r → ℂ) ⊗ₜ[ℂ] (Pi.single j 1 : Fin r → ℂ))) =
      qPow r (-(hwWeight r α (lastIndex r) * hwWeight r β j)) := by
  have comp : ∀ {X Y Z : UnrolledWeightModule r} (f : X ⟶ Y) (g : Y ⟶ Z) (v : X.obj),
      linearMap (f ≫ g) v = linearMap g (linearMap f v) := fun f g v => rfl
  have eval : ∀ {X Y : UnrolledWeightModule r} (e : X ≅ Y) (y : Y.obj),
      linearMap e.hom (linearMap e.inv y) = y := fun e y =>
    congrArg (fun g => linearMap g y) e.inv_hom_id
  have step : ∀ w : (highestWeightModule r β ⊗ highestWeightModule r α).obj,
      qPow r (hwWeight r α (lastIndex r) * hwWeight r β j / 2) *
          (coordPair (lastIndex r) j :
            (highestWeightModule r α ⊗ highestWeightModule r β).obj →ₗ[ℂ] ℂ)
            (linearMap (β_ (highestWeightModule r α) (highestWeightModule r β)).inv w) =
        (coordPair j (lastIndex r) :
          (highestWeightModule r β ⊗ highestWeightModule r α).obj →ₗ[ℂ] ℂ) w := fun w =>
    (coordPair_braiding α β j _).symm.trans (congrArg _ (eval _ w))
  rw [show qPow r (-(hwWeight r α (lastIndex r) * hwWeight r β j)) =
      qPow r (-(hwWeight r β j * hwWeight r α (lastIndex r) / 2)) *
        qPow r (-(hwWeight r α (lastIndex r) * hwWeight r β j / 2)) by
    rw [← qPow_add]; congr 1; ring]
  refine mul_left_cancel₀ (qPow_ne_zero r (hwWeight r α (lastIndex r) * hwWeight r β j / 2)) ?_
  refine Eq.trans ?_ ((step (qPow r (-(hwWeight r β j * hwWeight r α (lastIndex r) / 2)) •
    ((Pi.single j 1 : Fin r → ℂ) ⊗ₜ[ℂ] (Pi.single (lastIndex r) 1 : Fin r → ℂ)))).trans ?_)
  · exact congrArg (fun v => qPow r (hwWeight r α (lastIndex r) * hwWeight r β j / 2) *
        coordPair (lastIndex r) j v)
      ((comp _ _ _).trans (congrArg _ (braiding_inv_single_last α β j)))
  · refine (map_smul _ _ _).trans ((congrArg (_ * ·) (coordPair_tmul _ _ _ _)).trans ?_)
    rw [Pi.single_eq_same, Pi.single_eq_same, one_mul, mul_one, mul_comm (qPow r (-_)),
      ← mul_assoc, qPow_mul_neg, one_mul]

/-- Closing `V_β` in the inverse double braiding with `V_α` gives the scalar `∑ q^(-α ν)`. -/
theorem rightPartialTrace_inverseDoubleBraiding (α β : ℂ) :
    rightPartialTrace (highestWeightModule r β)
        ((β_ (highestWeightModule r β) (highestWeightModule r α)).inv ≫
          (β_ (highestWeightModule r α) (highestWeightModule r β)).inv) =
      (∑ j : Fin r, qPow r (-(α * hwWeight r β j))) • 𝟙 (highestWeightModule r α) := by
  have := hasScalarEnd_highestWeightModule (r := r) α
  set V := highestWeightModule r α
  set W := highestWeightModule r β
  set f := (β_ W V).inv ≫ (β_ V W).inv
  set e : Fin r → ℂ := Pi.single (lastIndex r) 1 with he
  let ψ : Fin r → W.obj →ₗ[ℂ] ℂ := fun j =>
    (LinearMap.proj j : (Fin r → ℂ) →ₗ[ℂ] ℂ) ∘ₗ W.obj.action (Kinv ^ (r - 1))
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
  have hψ : ∀ (j : Fin r) (w : Fin r → ℂ),
      ψ j w = qPow r (-((r - 1 : ℕ) * hwWeight r β j)) * w j := by
    intro j w
    refine LinearMap.congr_fun (f := ψ j) (g := qPow r (-((r - 1 : ℕ) * hwWeight r β j)) •
      (LinearMap.proj j : (Fin r → ℂ) →ₗ[ℂ] ℂ)) ((Pi.basisFun ℂ (Fin r)).ext fun k => ?_) w
    rw [Pi.basisFun_apply]
    refine (congrArg (LinearMap.proj j : (Fin r → ℂ) →ₗ[ℂ] ℂ)
      (action_Kinv_pow W.property (single_mem_weightSpace β k) _)).trans ?_
    show qPow r (-((r - 1 : ℕ) * hwWeight r β k)) * (Pi.single k 1 : Fin r → ℂ) j =
      qPow r (-((r - 1 : ℕ) * hwWeight r β j)) * (Pi.single k 1 : Fin r → ℂ) j
    by_cases hk : j = k
    · subst hk; rfl
    · rw [Pi.single_eq_of_ne hk, mul_zero, mul_zero]
  have hcoord : ∀ (j : Fin r) (t : (Fin r → ℂ) ⊗[ℂ] (Fin r → ℂ)),
      (TensorProduct.rid ℂ V.obj (TensorProduct.map LinearMap.id (ψ j) t) : Fin r → ℂ)
          (lastIndex r) =
        qPow r (-((r - 1 : ℕ) * hwWeight r β j)) * coordPair (lastIndex r) j t := by
    intro j t
    induction t using TensorProduct.induction_on with
    | zero => simp only [map_zero, mul_zero]; rfl
    | add a b ha hb =>
      rw [map_add, mul_add, ← ha, ← hb]
      exact congrFun ((congrArg _ (map_add _ a b)).trans (map_add _ _ _)) _
    | tmul v w =>
      show ψ j w * v (lastIndex r) = _
      rw [hψ, coordPair_tmul]; ring
  have term : ∀ j : Fin r,
      (TensorProduct.rid ℂ V.obj (TensorProduct.map LinearMap.id (ψ j)
        (linearMap f (e ⊗ₜ[ℂ] (Pi.single j 1 : Fin r → ℂ)))) : Fin r → ℂ) (lastIndex r) =
        qPow r (-(α * hwWeight r β j)) := by
    intro j
    refine (hcoord j _).trans ?_
    rw [he, inverseDoubleBraiding_coord, ← qPow_add, Nat.cast_sub (show 1 ≤ r from NeZero.pos r)]
    congr 1
    simp only [hwWeight, Nat.cast_sub (show 1 ≤ r from NeZero.pos r)]
    push_cast; ring
  have hs := endScalar_smul_id (k := ℂ) (rightPartialTrace W f)
  rw [← hs]
  congr 1
  have hc : (linearMap (endScalar ℂ (rightPartialTrace W f) • 𝟙 V) e : Fin r → ℂ) (lastIndex r) =
      endScalar ℂ (rightPartialTrace W f) := by
    show endScalar ℂ (rightPartialTrace W f) * e (lastIndex r) = _
    rw [he, Pi.single_eq_same, mul_one]
  rw [hs, expand] at hc
  rw [← hc]
  exact (Finset.sum_apply (lastIndex r) _ _).trans (Finset.sum_congr rfl fun j _ => term j)

end Canon.UnrolledWeightModule
