import Canon.Other.Proofs.Category.ModifiedTrace
import Canon.Other.Proofs.Category.Ribbon.Pivotal
import Canon.Other.Proofs.Lemmas.QuantumGroup.Unrolled.BracketSum
import Canon.Other.Proofs.Lemmas.QuantumGroup.Unrolled.OpenHopf

/-!
# Encircling by the Kirby colour of a degree without integers

Encircling by `V_β` acts on a vector of weight `μ` by a combination of the `Fⁿ Eⁿ`. For an even
integral weight the combinations over the Kirby colour cancel for `n < r - 1`, as sums of
brackets over a coset, so that only `F^(r-1) E^(r-1)` on the weights divisible by `r` is left.
-/

noncomputable section

open CategoryTheory MonoidalCategory Finset
open scoped TensorProduct

namespace Canon.UnrolledWeightModule

open UnrolledQuantumGroup

variable {r : ℕ} [r.AtLeastTwo]

/-- The identity of `W` encircled by a trivial circle coloured `U`: the partial trace over `U`
of the double braiding of `W` and `U`. -/
def encircle (U W : UnrolledWeightModule r) : W ⟶ W :=
  rightPartialTrace U ((β_ W U).hom ≫ (β_ U W).hom)

omit [r.AtLeastTwo] in
lemma hwE_pow_coord (β : ℂ) : ∀ (n : ℕ) (v : Fin r → ℂ) (i : ℕ) (hi : i + n < r),
    (hwE r β ^ n) v ⟨i, by omega⟩ =
      (∏ t ∈ range n, hwCoeff r β (i + t + 1)) * v ⟨i + n, hi⟩
  | 0, v, i, hi => by simp
  | n + 1, v, i, hi => by
    rw [pow_succ', Module.End.mul_apply, hwE_apply β _ i (by omega),
      hwE_pow_coord β n v (i + 1) (by omega), prod_range_succ']
    simp only [add_zero, show ∀ t, i + (t + 1) + 1 = i + 1 + t + 1 from fun t => by omega,
      show i + 1 + n = i + (n + 1) by omega]
    ring

omit [r.AtLeastTwo] in
lemma hwF_pow_coord : ∀ (n : ℕ) (v : Fin r → ℂ) (i : ℕ) (hi : i + n < r),
    (hwF r ^ n) v ⟨i + n, hi⟩ = v ⟨i, by omega⟩
  | 0, v, i, hi => rfl
  | n + 1, v, i, hi => by
    rw [pow_succ', Module.End.mul_apply]
    exact (hwF_apply_succ _ (i + n) hi).trans (hwF_pow_coord n v i (by omega))

lemma action_E_pow_coord (β : ℂ) (n : ℕ) (v : Fin r → ℂ) :
    ((highestWeightModule r β).obj.action (E ^ n) v : Fin r → ℂ) = (hwE r β ^ n) v := by
  rw [map_pow]
  exact LinearMap.congr_fun (congrArg (· ^ n) (lift_E _ _ _ _ _ (hw_rel r β))) v

lemma action_F_pow_coord (β : ℂ) (n : ℕ) (v : Fin r → ℂ) :
    ((highestWeightModule r β).obj.action (F ^ n) v : Fin r → ℂ) = (hwF r ^ n) v := by
  rw [map_pow]
  exact LinearMap.congr_fun (congrArg (· ^ n) (lift_F _ _ _ _ _ (hw_rel r β))) v

/-- The diagonal coordinates of `Eⁿ Fⁿ`. -/
lemma E_pow_F_pow_coord (β : ℂ) (n : ℕ) (j : Fin r) :
    ((highestWeightModule r β).obj.action (E ^ n)
      ((highestWeightModule r β).obj.action (F ^ n) (Pi.single j 1 : Fin r → ℂ)) : Fin r → ℂ) j =
        ∏ t ∈ range n, hwCoeff r β (j + t + 1) := by
  refine (congrFun (action_E_pow_coord β n _) j).trans ?_
  obtain ⟨j, hj⟩ := j
  by_cases h : j + n < r
  · refine (hwE_pow_coord β n _ j h).trans ?_
    refine (congrArg (_ * ·) ((congrFun (action_F_pow_coord β n _) _).trans
      (hwF_pow_coord n _ j h))).trans ?_
    simp
  · refine (hwE_pow_apply β n _ ⟨j, hj⟩ (by dsimp; omega)).trans ?_
    refine (prod_eq_zero (mem_range.2 (show r - j - 1 < n by omega)) ?_).symm
    rw [show j + (r - j - 1) + 1 = r by omega, hwCoeff_self]

/-- The coefficient of `Fⁿ Eⁿ` in the encircling by `V_β` of a vector of weight `μ`. -/
def encircleCoeff (r : ℕ) (β μ : ℂ) (n : ℕ) : ℂ :=
  ∑ j ∈ range r, rMatrixCoeff r n ^ 2 *
    qPow r (hwWeight r β j * (μ + n + 1 - r) - n * μ - 2 * n ^ 2) *
      ∏ t ∈ range n, hwCoeff r β (j + t + 1)

/-- The two braidings of a weight vector past a standard vector of `V_β`. -/
lemma doubleBraiding_weight (W : UnrolledWeightModule r) (β : ℂ) {μ : ℂ} {x : W.obj}
    (hx : x ∈ weightSpace W.obj μ) (j : Fin r) :
    linearMap ((β_ W (highestWeightModule r β)).hom ≫ (β_ (highestWeightModule r β) W).hom)
        (x ⊗ₜ[ℂ] (Pi.single j 1 : Fin r → ℂ)) =
      ∑ n ∈ range r, (rMatrixCoeff r n * qPow r ((μ + 2 * n) * (hwWeight r β j - 2 * n) / 2)) •
        ∑ m ∈ range r, (rMatrixCoeff r m *
          qPow r ((hwWeight r β j - 2 * n + 2 * m) * (μ + 2 * n - 2 * m) / 2)) •
          (W.obj.action (F ^ m) (W.obj.action (E ^ n) x) ⊗ₜ[ℂ]
            (highestWeightModule r β).obj.action (E ^ m)
              ((highestWeightModule r β).obj.action (F ^ n) (Pi.single j 1 : Fin r → ℂ))) := by
  refine (congrArg (linearMap (β_ (highestWeightModule r β) W).hom)
    (rMatrixBraiding_tmul hx (single_mem_weightSpace β j))).trans ?_
  refine (map_sum _ _ _).trans (sum_congr rfl fun n _ => ?_)
  refine (map_smul _ _ _).trans (congrArg _ ?_)
  exact rMatrixBraiding_tmul (F_pow_mem_weightSpace (single_mem_weightSpace β j) n)
    (E_pow_mem_weightSpace hx n)

omit [r.AtLeastTwo] in
/-- Closing the other factor of a double sum with a functional that only sees the diagonal. -/
lemma rid_map_sum_sum {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (ψ : W →ₗ[ℂ] ℂ) (c : ℕ → ℂ) (k : ℕ → ℕ → ℂ) (a : ℕ → ℕ → V) (b : ℕ → ℕ → W) (z : ℕ → ℂ)
    (h : ∀ n m, ψ (b n m) = if m = n then z n else 0) :
    TensorProduct.rid ℂ V (TensorProduct.map LinearMap.id ψ
      (∑ n ∈ range r, c n • ∑ m ∈ range r, k n m • (a n m ⊗ₜ[ℂ] b n m))) =
      ∑ n ∈ range r, (c n * k n n * z n) • a n n := by
  simp only [map_smul, map_sum, TensorProduct.map_tmul, TensorProduct.rid_tmul, h,
    LinearMap.id_apply, ite_smul, zero_smul, smul_ite, smul_zero, smul_smul, Finset.smul_sum,
    Finset.sum_ite_eq', mul_assoc]
  exact sum_congr rfl fun n hn => if_pos hn

/-- Encircling by `V_β` on a weight vector. -/
theorem encircle_highestWeightModule_apply (W : UnrolledWeightModule r) (β : ℂ) {μ : ℂ}
    {x : W.obj} (hx : x ∈ weightSpace W.obj μ) :
    linearMap (encircle (highestWeightModule r β) W) x =
      ∑ n ∈ range r, encircleCoeff r β μ n • W.obj.action (F ^ n) (W.obj.action (E ^ n) x) := by
  set U := highestWeightModule r β
  set f := (β_ W U).hom ≫ (β_ U W).hom
  let ψ : Fin r → U.obj →ₗ[ℂ] ℂ := fun j =>
    (LinearMap.proj j : (Fin r → ℂ) →ₗ[ℂ] ℂ) ∘ₗ U.obj.action (Kinv ^ (r - 1))
  have expand : linearMap (encircle U W) x =
      ∑ j : Fin r, TensorProduct.rid ℂ W.obj (TensorProduct.map LinearMap.id (ψ j)
        (linearMap f (x ⊗ₜ[ℂ] (Pi.single j 1 : Fin r → ℂ)))) := by
    refine Eq.trans ?_ (closure_apply (V := W.obj) (W := U.obj) (linearMap f)
      (U.obj.action (Kinv ^ (r - 1))) (linearMap (pivotalEvaluation U))
      (pivotalEvaluation_tmul U) x (fun j : Fin r => (Pi.single j 1 : Fin r → ℂ))
      (fun j => (LinearMap.proj j : Module.Dual ℂ (Fin r → ℂ))))
    exact congrArg (fun u => TensorProduct.rid ℂ W.obj (LinearMap.lTensor W.obj
      (linearMap (pivotalEvaluation U)) (TensorProduct.assoc ℂ W.obj U.obj (Module.Dual ℂ U.obj)
        (LinearMap.rTensor (Module.Dual ℂ U.obj) (linearMap f)
          ((TensorProduct.assoc ℂ W.obj U.obj (Module.Dual ℂ U.obj)).symm (x ⊗ₜ[ℂ] u))))))
      (coevaluation_highestWeightModule β)
  have term : ∀ j : Fin r, TensorProduct.rid ℂ W.obj (TensorProduct.map LinearMap.id (ψ j)
      (linearMap f (x ⊗ₜ[ℂ] (Pi.single j 1 : Fin r → ℂ)))) =
      ∑ n ∈ range r, (rMatrixCoeff r n ^ 2 *
        qPow r (hwWeight r β j * (μ + n + 1 - r) - n * μ - 2 * n ^ 2) *
          ∏ t ∈ range n, hwCoeff r β (j + t + 1)) •
        W.obj.action (F ^ n) (W.obj.action (E ^ n) x) := by
    intro j
    have val : ∀ n m : ℕ, ψ j (U.obj.action (E ^ m)
        (U.obj.action (F ^ n) (Pi.single j 1 : Fin r → ℂ))) =
        if m = n then qPow r (-((r - 1 : ℕ) * hwWeight r β j)) *
          ∏ t ∈ range n, hwCoeff r β (j + t + 1) else 0 := by
      intro n m
      have hw := E_pow_mem_weightSpace (F_pow_mem_weightSpace (single_mem_weightSpace β j) n) m
      refine (congrArg (LinearMap.proj j : (Fin r → ℂ) →ₗ[ℂ] ℂ)
        (action_Kinv_pow U.property hw (r - 1))).trans ((map_smul _ _ _).trans ?_)
      split_ifs with hm
      · subst hm
        refine congrArg₂ (· * ·) ?_ (E_pow_F_pow_coord β m j)
        rw [sub_add_cancel]
      · refine mul_eq_zero_of_right _ (apply_eq_zero_of_mem_weightSpace hw fun h => hm ?_)
        exact_mod_cast (show ((m : ℕ) : ℂ) = n by linear_combination h / 2)
    refine (congrArg (fun t => TensorProduct.rid ℂ W.obj (TensorProduct.map LinearMap.id (ψ j) t))
      (doubleBraiding_weight W β hx j)).trans
        ((rid_map_sum_sum (ψ j) _ _ _ _ _ val).trans (sum_congr rfl fun n _ => ?_))
    congr 1
    have e : qPow r ((μ + 2 * n) * (hwWeight r β j - 2 * n) / 2) *
        qPow r ((hwWeight r β j - 2 * n + 2 * n) * (μ + 2 * n - 2 * n) / 2) *
        qPow r (-((r - 1 : ℕ) * hwWeight r β j)) =
        qPow r (hwWeight r β j * (μ + n + 1 - r) - n * μ - 2 * n ^ 2) := by
      rw [← qPow_add, ← qPow_add, Nat.cast_sub (NeZero.pos r)]
      congr 1; push_cast; ring
    rw [← e]
    ring
  refine expand.trans ((sum_congr rfl fun j _ => term j).trans ?_)
  rw [sum_comm]
  refine sum_congr rfl fun n _ => ?_
  rw [encircleCoeff, Finset.sum_smul,
    ← Fin.sum_univ_eq_sum_range (fun j => (rMatrixCoeff r n ^ 2 *
      qPow r (hwWeight r β j * (μ + n + 1 - r) - n * μ - 2 * n ^ 2) *
        ∏ t ∈ range n, hwCoeff r β (j + t + 1)) •
      W.obj.action (F ^ n) (W.obj.action (E ^ n) x)) r]

/-- The modified dimension of a parameter without integral shifts, cleared of denominators. -/
lemma modifiedDim_mul_qBracket {α : ℂ} (hα : ∀ n : ℤ, α ≠ n) :
    modifiedDim r α * qBracket r (r * α) = (-1) ^ (r - 1) * r * qBracket r α := by
  have h := modifiedDim_mul_sum (r := r) (Or.inl hα) 0
  rw [mul_zero, qPow_zero, mul_one, Fin.sum_univ_eq_sum_range
      (fun j => qPow r (α * hwWeight r 0 j))]
    at h
  have hs : (∑ j ∈ range r, qPow r (α * hwWeight r 0 j)) * qBracket r α = qBracket r (r * α) := by
    have e : ∀ j : ℕ, qPow r (α * hwWeight r 0 j) * qBracket r α =
        qPow r (α * ((r : ℂ) - 2 * j)) - qPow r (α * ((r : ℂ) - 2 * (j + 1 : ℕ))) := fun j => by
      simp only [qBracket, mul_sub, ← qPow_add, hwWeight]
      push_cast; ring_nf
    rw [Finset.sum_mul, sum_congr rfl fun j _ => e j,
      sum_range_sub' (fun j : ℕ => qPow r (α * ((r : ℂ) - 2 * j))), qBracket]
    push_cast; ring_nf
  rw [← hs, ← mul_assoc, h]

lemma qBracket_mul_self_ne_zero {α : ℂ} (hα : ∀ n : ℤ, α ≠ n) : qBracket r (r * α) ≠ 0 := by
  rw [ne_eq, qBracket_eq_zero_iff (NeZero.ne r)]
  rintro ⟨n, hn⟩
  exact hα n (mul_left_cancel₀ (Nat.cast_ne_zero.2 (NeZero.ne r) : (r : ℂ) ≠ 0) hn)

variable (r) in
/-- The scalar `r' r² c² q^(-2 (r-1)²) / {1}^(2 (r-1))`, with `c` the top R-matrix coefficient. -/
def kirbyConst : ℂ :=
  halfOrder r * (r : ℂ) ^ 2 * rMatrixCoeff r (r - 1) ^ 2 *
    qPow r (-(2 * ((r - 1 : ℕ) : ℂ) ^ 2)) / qBracket r 1 ^ (2 * (r - 1))

lemma kirbyConst_ne_zero : kirbyConst r ≠ 0 := by
  have hr : 2 ≤ r := Nat.AtLeastTwo.prop
  refine div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (Nat.cast_ne_zero.2 ?_) (pow_ne_zero _
    (Nat.cast_ne_zero.2 (NeZero.ne r)))) (pow_ne_zero _ (mul_ne_zero (div_ne_zero
      (pow_ne_zero _ qBracket_one_ne_zero) (prod_ne_zero_iff.2 fun j hj => ?_))
        (qPow_ne_zero _ _)))) (qPow_ne_zero _ _)) (pow_ne_zero _ qBracket_one_ne_zero)
  · rw [halfOrder]; split_ifs <;> omega
  · exact qBracket_natCast_ne_zero j.succ_pos (by have := mem_range.1 hj; omega)

/-- The coefficient of a single colour, as a sum of the bracket terms. -/
lemma modifiedDim_mul_encircleCoeff {b : ℂ} (hb : ∀ n : ℤ, b ≠ n) (i : ℕ) (m : ℤ) (n : ℕ) :
    modifiedDim r (b + 2 * i) * encircleCoeff r (b + 2 * i) (2 * m) n * qBracket r (r * b) =
      (-1) ^ (r - 1) * r * rMatrixCoeff r n ^ 2 *
        (qPow r (((r : ℂ) - 1) * ((2 * m + n + 1 - r : ℤ) : ℂ) - n * (2 * m) - 2 * n ^ 2) *
          ((-1) ^ n / qBracket r 1 ^ (2 * n))) *
        ∑ j ∈ range r, bracketTerm r (2 * m + n + 1 - r) n (b + 2 * i) j := by
  set β : ℂ := b + 2 * i with hβ
  have hb' : ∀ k : ℤ, β ≠ k := fun k hk =>
    hb (k - 2 * i) (by push_cast; rw [hβ] at hk; linear_combination hk)
  have hper : qBracket r (r * β) = qBracket r (r * b) := by
    simp only [qBracket, hβ]
    rw [show (r : ℂ) * (b + 2 * i) = r * b + 2 * r * (i : ℤ) by push_cast; ring, qPow_add_two_mul,
      show -((r : ℂ) * b + 2 * r * (i : ℤ)) = -(r * b) + 2 * r * ((-i : ℤ) : ℂ) by push_cast; ring,
      qPow_add_two_mul]
  have hd : modifiedDim r β * qBracket r (r * b) = (-1) ^ (r - 1) * r * qBracket r β :=
    hper ▸ modifiedDim_mul_qBracket hb'
  rw [mul_right_comm, hd, encircleCoeff, mul_sum, mul_sum]
  refine sum_congr rfl fun j _ => ?_
  have hc : ∀ t : ℕ, hwCoeff r β (j + t + 1) =
      -1 / qBracket r 1 ^ 2 * (qBracket r ((j : ℂ) + (t + 1 : ℕ)) *
        qBracket r (β - j - (t + 1 : ℕ))) := fun t => by
    rw [hwCoeff, show (β : ℂ) + r - ((j + t + 1 : ℕ) : ℂ) = β - j - (t + 1 : ℕ) + r by
      push_cast; ring, qBracket_add_self]
    push_cast
    ring_nf
  rw [prod_congr rfl fun t _ => hc t, prod_mul_distrib, prod_const, card_range, div_pow, ← pow_mul,
    bracketTerm,
    show qPow r (hwWeight r β j * (2 * (m : ℂ) + n + 1 - r) - n * (2 * m) - 2 * n ^ 2) =
      qPow r (((r : ℂ) - 1) * ((2 * m + n + 1 - r : ℤ) : ℂ) - n * (2 * m) - 2 * n ^ 2) *
        qPow r (((2 * m + n + 1 - r : ℤ) : ℂ) * (β - 2 * j)) by
      rw [← qPow_add, hwWeight]; congr 1; push_cast; ring]
  ring

/-- Over the Kirby colour of the class of `b` the coefficients leave only `F^(r-1) E^(r-1)`. -/
lemma sum_modifiedDim_mul_encircleCoeff {b : ℂ} (hb : ∀ n : ℤ, b ≠ n) (m : ℤ) {n : ℕ}
    (hn : n < r) :
    ∑ i ∈ range (halfOrder r), modifiedDim r (b + 2 * i) * encircleCoeff r (b + 2 * i) (2 * m) n =
      if n + 1 = r ∧ (r : ℤ) ∣ 2 * m then kirbyConst r * qPow r (2 * m * b) else 0 := by
  refine mul_right_cancel₀ (qBracket_mul_self_ne_zero (r := r) hb) ?_
  rw [Finset.sum_mul, sum_congr rfl fun i _ => modifiedDim_mul_encircleCoeff hb i m n, ← mul_sum,
    sum_bracketTerm_halfOrder m hn b]
  by_cases h1 : n + 1 = r
  · have hn1 : n = r - 1 := by omega
    have hA : (2 * m + n + 1 - r : ℤ) = 2 * m := by omega
    rw [hA]
    by_cases h2 : (r : ℤ) ∣ 2 * m
    · rw [if_pos ⟨h1, h2⟩, if_pos ⟨h1, h2⟩, kirbyConst, ← hn1]
      have hr : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne r)
      have hq : qPow r (((r : ℂ) - 1) * ((2 * m : ℤ) : ℂ) - n * (2 * m) - 2 * n ^ 2) =
          qPow r (-(2 * (n : ℂ) ^ 2)) := by
        congr 1
        rw [show (r : ℂ) = n + 1 by exact_mod_cast h1.symm]
        push_cast; ring
      rw [hq, show ((2 * m : ℤ) : ℂ) * b = 2 * m * b by push_cast; ring]
      have hsq : ((-1 : ℂ) ^ n) * (-1) ^ n = 1 := by rw [← mul_pow]; simp
      have hrr : (r : ℂ) * (r : ℂ)⁻¹ = 1 := mul_inv_cancel₀ hr
      simp only [div_eq_mul_inv]
      linear_combination (rMatrixCoeff r n ^ 2 * qPow r (-(2 * (n : ℂ) ^ 2)) * (halfOrder r : ℂ) *
        (r : ℂ) ^ 3 * (r : ℂ)⁻¹ * (qBracket r 1 ^ (2 * n))⁻¹ * qBracket r (r * b) *
          qPow r (2 * m * b)) * hsq +
        (rMatrixCoeff r n ^ 2 * qPow r (-(2 * (n : ℂ) ^ 2)) * (halfOrder r : ℂ) * (r : ℂ) ^ 2 *
          (qBracket r 1 ^ (2 * n))⁻¹ * qBracket r (r * b) * qPow r (2 * m * b)) * hrr
    · rw [if_neg (fun h => h2 h.2), if_neg (fun h => h2 h.2)]
      simp
  · rw [if_neg (fun h => h1 h.1), if_neg (fun h => h1 h.1)]
    simp

/-- Encircling by the Kirby colour of the class of `b`, on a vector of even integral weight. -/
theorem sum_modifiedDim_encircle_apply (W : UnrolledWeightModule r) {b : ℂ}
    (hb : ∀ n : ℤ, b ≠ n) (m : ℤ) {x : W.obj} (hx : x ∈ weightSpace W.obj (2 * m : ℂ)) :
    ∑ i ∈ range (halfOrder r), modifiedDim r (b + 2 * i) •
        linearMap (encircle (highestWeightModule r (b + 2 * i)) W) x =
      if (r : ℤ) ∣ 2 * m then
        (kirbyConst r * qPow r (2 * m * b)) •
          W.obj.action (F ^ (r - 1)) (W.obj.action (E ^ (r - 1)) x)
      else 0 := by
  simp only [encircle_highestWeightModule_apply W _ hx, Finset.smul_sum, smul_smul]
  rw [sum_comm, sum_congr rfl fun n hn => (Finset.sum_smul).symm.trans (congrArg (· • _)
    (sum_modifiedDim_mul_encircleCoeff hb m (mem_range.1 hn)))]
  have hr : r - 1 + 1 = r := by have := NeZero.pos r; omega
  rw [Finset.sum_eq_single (r - 1)]
  · by_cases h : (r : ℤ) ∣ 2 * m
    · rw [if_pos ⟨hr, h⟩, if_pos h]
    · rw [if_neg (fun h' => h h'.2), if_neg h, zero_smul]
  · intro n hn hne
    rw [if_neg fun h => hne (by omega), zero_smul]
  · exact fun h => absurd (mem_range.2 (by omega)) h

end Canon.UnrolledWeightModule
