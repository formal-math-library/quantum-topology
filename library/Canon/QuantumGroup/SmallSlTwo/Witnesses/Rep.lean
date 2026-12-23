/-
The simple modules of the small quantum group of sl₂ and the quantum trace in ω.
-/
import Canon.Hopf.Irreducible
import Canon.Lemmas.Hopf.QuantumTrace
import Canon.QuantumGroup.SmallSlTwo.Witnesses.RMatrix

/-!
# The modules `V_n` of `u_ζ(sl₂)` and the functional `tr_q^ω`

The module `simpleRep ζ ℓ n` is simple, the ribbon element acts on `V_{2s}` by `ζ^(2s(s+1))`,
and these give the values of the quantum trace in `ω` on `1`, `r` and `r⁻¹`.

## Main results

* `QuantumGroup.SmallSlTwo.isIrreducibleRep_simpleRep`: `V_n` is simple.
* `QuantumGroup.SmallSlTwo.simpleRep_ribbonElement`: the scalar of the ribbon element.
* `QuantumGroup.SmallSlTwo.omegaTrace_one`, `omegaTrace_ribbonElement`,
  `omegaTrace_inverse_ribbonElement`: the values of `tr_q^ω`.
-/

noncomputable section

open TensorProduct

universe u

namespace QuantumGroup

namespace SmallSlTwo

attribute [local instance] isSmallRoot

variable {k : Type u} [Field k] (ζ : kˣ) (ℓ : ℕ)
  [hodd : Fact (Odd ℓ)] [hζ : Fact (IsPrimitiveRoot (ζ : k) ℓ)]

/-- The action of `K` on `V_n`: the weights `ζ^(n - 2i)`. -/
theorem simpleRep_K_apply (n : ℕ) (hn : n < ℓ) (v : Fin (n + 1) → k) (i : Fin (n + 1)) :
    simpleRep ζ ℓ n hn (K ζ ℓ) v i = ((ζ ^ ((n : ℤ) - 2 * (i : ℤ)) : kˣ) : k) * v i := by
  simp [simpleRep, kMatrix, Matrix.mulVec_diagonal]

/-- The action of `E` on `V_n`. -/
theorem simpleRep_E_apply (n : ℕ) (hn : n < ℓ) (v : Fin (n + 1) → k) (i : Fin (n + 1)) :
    simpleRep ζ ℓ n hn (E ζ ℓ) v i =
      if h : (i : ℕ) + 1 < n + 1 then eWeight ζ n (i + 1) * v ⟨i + 1, h⟩ else 0 := by
  rw [simpleRep, AlgHom.comp_apply, lift_E]
  show Matrix.toLinAlgEquiv' _ v i = _
  simp only [Matrix.toLinAlgEquiv'_apply, Matrix.mulVec, dotProduct, eMatrix, Matrix.of_apply]
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨(i : ℕ) + 1, h⟩
      (fun j _ hj => by rw [if_neg (fun e => hj (Fin.ext e.symm)), zero_mul]) (by simp)]
    simp
  · exact Finset.sum_eq_zero fun j _ => by rw [if_neg (by omega), zero_mul]

/-- The action of `F` on `V_n`. -/
theorem simpleRep_F_apply (n : ℕ) (hn : n < ℓ) (v : Fin (n + 1) → k) (i : Fin (n + 1)) :
    simpleRep ζ ℓ n hn (F ζ ℓ) v i =
      if 0 < (i : ℕ) then v ⟨i - 1, by omega⟩ else 0 := by
  rw [simpleRep, AlgHom.comp_apply, lift_F]
  show Matrix.toLinAlgEquiv' _ v i = _
  simp only [Matrix.toLinAlgEquiv'_apply, Matrix.mulVec, dotProduct, fMatrix, Matrix.of_apply]
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨(i : ℕ) - 1, by omega⟩
      (fun j _ hj => by
        rw [if_neg (fun e => hj (Fin.ext (show (j : ℕ) = (i : ℕ) - 1 by omega))), zero_mul])
      (by simp)]
    simp [Nat.sub_add_cancel h]
  · exact Finset.sum_eq_zero fun j _ => by rw [if_neg (by omega), zero_mul]

/-- `K v_i = ζ^(n - 2i) v_i`. -/
theorem simpleRep_K_single (n : ℕ) (hn : n < ℓ) (i : Fin (n + 1)) :
    simpleRep ζ ℓ n hn (K ζ ℓ) (Pi.single i 1) =
      ((ζ ^ ((n : ℤ) - 2 * (i : ℤ)) : kˣ) : k) • Pi.single i 1 := by
  ext j
  rw [simpleRep_K_apply, Pi.smul_apply, smul_eq_mul]
  by_cases h : j = i
  · subst h; rfl
  · simp [Pi.single_eq_of_ne h]

/-- `E v_(i+1) = [i+1] [n-i] v_i`. -/
theorem simpleRep_E_single_succ (n : ℕ) (hn : n < ℓ) (i : ℕ) (hi : i + 1 < n + 1) :
    simpleRep ζ ℓ n hn (E ζ ℓ) (Pi.single ⟨i + 1, hi⟩ 1) =
      eWeight ζ n (i + 1) • Pi.single ⟨i, by omega⟩ 1 := by
  ext j
  rw [simpleRep_E_apply, Pi.smul_apply, smul_eq_mul]
  by_cases h : (j : ℕ) = i
  · obtain rfl : j = ⟨i, Nat.lt_of_succ_lt hi⟩ := Fin.ext h
    simp [hi]
  · rw [Pi.single_eq_of_ne (show j ≠ ⟨i, Nat.lt_of_succ_lt hi⟩ from fun e =>
      h (congrArg Fin.val e)), mul_zero]
    split_ifs with h'
    · rw [Pi.single_eq_of_ne (show (⟨(j : ℕ) + 1, h'⟩ : Fin (n + 1)) ≠ ⟨i + 1, hi⟩ from fun e =>
        h (Nat.succ_injective (congrArg Fin.val e))), mul_zero]
    · rfl

/-- `E v_0 = 0`. -/
theorem simpleRep_E_single_zero (n : ℕ) (hn : n < ℓ) :
    simpleRep ζ ℓ n hn (E ζ ℓ) (Pi.single ⟨0, by omega⟩ 1) = 0 := by
  ext j
  rw [simpleRep_E_apply, Pi.zero_apply]
  split_ifs with h'
  · rw [Pi.single_eq_of_ne (fun e => by simpa using congrArg Fin.val e), mul_zero]
  · rfl

/-- `F v_i = v_(i+1)`. -/
theorem simpleRep_F_single (n : ℕ) (hn : n < ℓ) (i : ℕ) (hi : i + 1 < n + 1) :
    simpleRep ζ ℓ n hn (F ζ ℓ) (Pi.single ⟨i, by omega⟩ 1) = Pi.single ⟨i + 1, hi⟩ 1 := by
  ext j
  rw [simpleRep_F_apply]
  by_cases h : (j : ℕ) = i + 1
  · obtain rfl : j = ⟨i + 1, hi⟩ := Fin.ext h
    simp
  · rw [Pi.single_eq_of_ne (show j ≠ ⟨i + 1, hi⟩ from fun e => h (congrArg Fin.val e))]
    split_ifs with h'
    · rw [Pi.single_eq_of_ne (show (⟨(j : ℕ) - 1, by omega⟩ : Fin (n + 1)) ≠ ⟨i, by omega⟩ from
        fun e => h (by have := congrArg Fin.val e; simp only at this; omega))]
    · rfl

/-- `F v_n = 0`. -/
theorem simpleRep_F_single_last (n : ℕ) (hn : n < ℓ) :
    simpleRep ζ ℓ n hn (F ζ ℓ) (Pi.single (Fin.last n) 1) = 0 := by
  ext j
  rw [simpleRep_F_apply, Pi.zero_apply]
  split_ifs with h'
  · rw [Pi.single_eq_of_ne (fun e => by
      have := congrArg Fin.val e; simp at this; omega)]
  · rfl

omit hodd in
/-- `[m] ≠ 0` for `0 < m < ℓ`. -/
theorem balancedInt_ne_zero [Fact (Odd ℓ)] {m : ℕ} (h0 : 0 < m) (hm : m < ℓ) :
    balancedInt ζ (m : ℤ) ≠ 0 := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h0.ne'
  rw [balancedInt_eq_pow_mul_qInt]
  exact mul_ne_zero (pow_ne_zero _ ζ.ne_zero)
    (UqSl2.Gaussian.qInt_ne_zero (UqSl2.SmallR.qm_isPrimitiveRoot (ℓ := ℓ)) h0 hm)

/-- `[i] [n + 1 - i] ≠ 0` for `1 ≤ i ≤ n < ℓ`. -/
theorem eWeight_ne_zero {n i : ℕ} (hn : n < ℓ) (h0 : 0 < i) (hi : i ≤ n) : eWeight ζ n i ≠ 0 :=
  mul_ne_zero (balancedInt_ne_zero ζ ℓ h0 (by omega))
    (balancedInt_ne_zero ζ ℓ (by omega) (by omega))

/-- **`V_n` is simple** for `n < ℓ`. -/
theorem isIrreducibleRep_simpleRep (n : ℕ) (hn : n < ℓ) :
    Hopf.IsIrreducibleRep (simpleRep ζ ℓ n hn) := by
  refine ⟨inferInstance, fun W hW => ?_⟩
  rw [or_iff_not_imp_left]
  intro hne
  obtain ⟨w, hw, hw0⟩ := (Submodule.ne_bot_iff W).mp hne
  have h0 : ∀ b : ℕ, ∀ x ∈ W, x ≠ 0 → (∀ i : Fin (n + 1), b < (i : ℕ) → x i = 0) →
      (Pi.single ⟨0, by omega⟩ 1 : Fin (n + 1) → k) ∈ W := by
    intro b
    induction b with
    | zero =>
      intro x hx hx0 hb
      have hxe : x = x ⟨0, by omega⟩ • (Pi.single ⟨0, by omega⟩ 1 : Fin (n + 1) → k) := by
        ext i
        by_cases hi : i = ⟨0, by omega⟩
        · subst hi; simp
        · rw [Pi.smul_apply, Pi.single_eq_of_ne hi, smul_zero,
            hb i (Nat.pos_of_ne_zero fun e => hi (Fin.ext e))]
      have hc : x ⟨0, by omega⟩ ≠ 0 := fun h => hx0 (by rw [hxe, h, zero_smul])
      have := W.smul_mem (x ⟨0, by omega⟩)⁻¹ hx
      rwa [hxe, smul_smul, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one,
        inv_mul_cancel₀ hc, one_smul] at this
    | succ b ih =>
      intro x hx hx0 hb
      by_cases hbn : b + 1 < n + 1
      · by_cases hxb : x ⟨b + 1, hbn⟩ = 0
        · refine ih x hx hx0 fun i hi => ?_
          by_cases hib : (i : ℕ) = b + 1
          · rwa [show i = ⟨b + 1, hbn⟩ from Fin.ext hib]
          · exact hb i (by omega)
        · refine ih _ (hW (E ζ ℓ) x hx) (fun h => hxb ?_) fun i hi => ?_
          · have := congrFun h ⟨b, by omega⟩
            rw [simpleRep_E_apply, dif_pos hbn, Pi.zero_apply, mul_eq_zero] at this
            exact this.resolve_left (show eWeight ζ n (b + 1) ≠ 0 from
              eWeight_ne_zero ζ ℓ hn (by omega) (by omega))
          · rw [simpleRep_E_apply]
            split_ifs with h'
            · rw [hb ⟨(i : ℕ) + 1, h'⟩ (show b + 1 < (i : ℕ) + 1 by omega), mul_zero]
            · rfl
      · exact ih x hx hx0 fun i hi => absurd i.isLt (by omega)
  have hall : ∀ (i : ℕ) (hi : i < n + 1), (Pi.single ⟨i, hi⟩ 1 : Fin (n + 1) → k) ∈ W := by
    intro i
    induction i with
    | zero => exact fun _ => h0 n w hw hw0 fun j hj => absurd j.isLt (by omega)
    | succ i ih =>
      intro hi
      rw [← simpleRep_F_single ζ ℓ n hn i hi]
      exact hW _ _ (ih (by omega))
  refine Submodule.eq_top_iff'.mpr fun x => ?_
  rw [pi_eq_sum_univ' x]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hall i i.isLt)

/-- A power of `F K^i` beyond `0` kills the lowest weight vector. -/
theorem simpleRep_F_pow_mul_K_pow_last (n : ℕ) (hn : n < ℓ) {m : ℕ} (hm : m ≠ 0) (i : ℕ) :
    simpleRep ζ ℓ n hn (F ζ ℓ ^ m * K ζ ℓ ^ i) (Pi.single (Fin.last n) 1) = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
  have hK : ∀ i : ℕ, simpleRep ζ ℓ n hn (K ζ ℓ ^ i) (Pi.single (Fin.last n) 1) =
      ((ζ ^ ((n : ℤ) - 2 * (n : ℤ)) : kˣ) : k) ^ i • Pi.single (Fin.last n) 1 := fun i => by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ, map_mul, Module.End.mul_apply, simpleRep_K_single, map_smul, ih, smul_smul,
        Fin.val_last, ← pow_succ']
  rw [pow_succ, map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply, hK, map_smul,
    simpleRep_F_single_last, smul_zero, map_zero]

/-- `K^i` on the lowest weight vector. -/
theorem simpleRep_K_pow_last (n : ℕ) (hn : n < ℓ) (i : ℕ) :
    simpleRep ζ ℓ n hn (K ζ ℓ ^ i) (Pi.single (Fin.last n) 1) =
      ((ζ : k)⁻¹) ^ (n * i) • Pi.single (Fin.last n) 1 := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ, map_mul, Module.End.mul_apply, simpleRep_K_single, map_smul, ih, smul_smul,
      Fin.val_last, show ((n : ℤ) - 2 * (n : ℤ)) = -(n : ℤ) by ring, zpow_neg, zpow_natCast,
      Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val, ← inv_pow, ← pow_add]
    congr 2
    ring

omit hodd hζ in
/-- The sum of the powers of `x` with `x ^ ℓ = 1`: `ℓ` for `x = 1`, otherwise `0`. -/
theorem sum_pow_eq_ite {x : k} (hx : x ^ ℓ = 1) [Decidable (x = 1)] :
    ∑ i ∈ Finset.range ℓ, x ^ i = if x = 1 then (ℓ : k) else 0 := by
  split_ifs with h
  · simp [h]
  · have h2 := geom_sum_mul x ℓ
    rw [hx, sub_self] at h2
    exact (mul_eq_zero.mp h2).resolve_right (sub_ne_zero.mpr h)

include hodd hζ in
/-- `ℓ ≠ 0` in `k`. -/
theorem natCast_order_ne_zero : (ℓ : k) ≠ 0 :=
  UqSl2.SmallR.ell_ne_zero ζ ℓ

/-- The terms of the Drinfeld element on the lowest weight vector: only those without `E` and
`F` contribute. -/
theorem simpleRep_term_last (n : ℕ) (hn : n < ℓ) (m i j : ℕ) :
    simpleRep ζ ℓ n hn (HopfAlgebra.antipode k (E ζ ℓ ^ m * K ζ ℓ ^ j) * (F ζ ℓ ^ m * K ζ ℓ ^ i))
        (Pi.single (Fin.last n) 1) =
      if m = 0 then ((ζ : k) ^ (n * j) * ((ζ : k)⁻¹) ^ (n * i)) • Pi.single (Fin.last n) 1
      else 0 := by
  rw [map_mul, Module.End.mul_apply]
  split_ifs with hm
  · subst hm
    have hg : IsGroupLikeElem k (K ζ ℓ) := ⟨counit_K ζ ℓ, comul_K ζ ℓ⟩
    have hS : HopfAlgebra.antipode k (K ζ ℓ ^ j) = K ζ ℓ ^ ((ℓ - 1) * j) := by
      refine left_inv_eq_right_inv (hg.pow (n := j)).antipode_mul_cancel ?_
      rw [← pow_add, show j + (ℓ - 1) * j = ℓ * j by
        rw [Nat.sub_mul, one_mul, Nat.add_sub_cancel' (Nat.le_mul_of_pos_left j (order_pos ℓ))],
        pow_mul, K_pow, one_pow]
    rw [pow_zero, pow_zero, one_mul, one_mul, hS, simpleRep_K_pow_last, map_smul,
      simpleRep_K_pow_last, smul_smul, mul_comm ((ζ : k) ^ (n * j))]
    congr 2
    rw [inv_pow]
    refine inv_eq_of_mul_eq_one_left ?_
    rw [← pow_add, show n * j + n * ((ℓ - 1) * j) = ℓ * (n * j) by
      obtain ⟨m, rfl⟩ : ∃ m, ℓ = m + 1 := ⟨ℓ - 1, by have := order_pos ℓ; omega⟩
      rw [Nat.add_sub_cancel]; ring, pow_mul, hζ.out.pow_eq_one, one_pow]
  · rw [simpleRep_F_pow_mul_K_pow_last ζ ℓ _ hn hm, map_zero]

/-- The Drinfeld element on the lowest weight vector of `V_{2s}`. -/
theorem simpleRep_drinfeldElement_last (s : ℕ) (hs : 2 * s < ℓ) :
    simpleRep ζ ℓ (2 * s) hs (Hopf.drinfeldElement k (rMatrix ζ ℓ))
        (Pi.single (Fin.last (2 * s)) 1) =
      (ζ : k) ^ (2 * s * s) • Pi.single (Fin.last (2 * s)) 1 := by
  classical
  set w : Fin (2 * s + 1) → k := Pi.single (Fin.last (2 * s)) 1
  let L : SmallSlTwo ζ ℓ ⊗[k] SmallSlTwo ζ ℓ →ₗ[k] (Fin (2 * s + 1) → k) :=
    LinearMap.applyₗ w ∘ₗ (simpleRep ζ ℓ (2 * s) hs).toLinearMap ∘ₗ
      LinearMap.mul' k (SmallSlTwo ζ ℓ) ∘ₗ (TensorProduct.comm k _ _).toLinearMap ∘ₗ
        (HopfAlgebra.antipode k).lTensor _
  have hL : ∀ a b : SmallSlTwo ζ ℓ, L (a ⊗ₜ[k] b) =
      simpleRep ζ ℓ (2 * s) hs (HopfAlgebra.antipode k b * a) w := fun a b => by simp [L]
  change L (rMatrix ζ ℓ) = _
  rw [rMatrix, Finset.sum_mul, map_sum]
  simp only [Finset.smul_sum, smul_smul, Finset.mul_sum, smul_mul_smul_comm,
    Algebra.TensorProduct.tmul_mul_tmul, map_sum, map_smul, hL, simpleRep_term_last, w]
  rw [Finset.sum_eq_single 0 (fun m _ hm => by simp [hm])
    (fun h => absurd (Finset.mem_range.mpr (order_pos ℓ)) h)]
  simp only [if_true, QuantumGroup.qFactorial, Finset.range_zero, Finset.prod_empty, pow_zero, mul_one,
    Nat.zero_mul, Nat.zero_div, div_one, one_mul, smul_smul, ← Finset.sum_smul]
  congr 1
  have hz0 : (ζ : k) ≠ 0 := ζ.ne_zero
  have hp := isPrimitiveRoot_sq ζ ℓ
  have hsum : ∀ j ∈ Finset.range ℓ,
      ∑ i ∈ Finset.range ℓ, (ℓ : k)⁻¹ * (ζ : k) ^ (2 * i * j) *
          ((ζ : k) ^ (2 * s * j) * ((ζ : k)⁻¹) ^ (2 * s * i)) =
        if j = s then (ζ : k) ^ (2 * s * s) else 0 := by
    intro j hj
    have hx : ((((ζ : k) ^ 2) ^ j) / (((ζ : k) ^ 2) ^ s)) ^ ℓ = 1 := by
      rw [div_pow, ← pow_mul _ j, ← pow_mul _ s, mul_comm j, mul_comm s, pow_mul, pow_mul,
        hp.pow_eq_one, one_pow, one_pow, div_one]
    have hterm' : ∀ i, (ℓ : k)⁻¹ * (ζ : k) ^ (2 * i * j) *
        ((ζ : k) ^ (2 * s * j) * ((ζ : k)⁻¹) ^ (2 * s * i)) =
        ((ℓ : k)⁻¹ * (ζ : k) ^ (2 * s * j)) * ((((ζ : k) ^ 2) ^ j) / (((ζ : k) ^ 2) ^ s)) ^ i := by
      intro i
      rw [inv_pow, div_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul,
        show 2 * (j * i) = 2 * i * j by ring, show 2 * (s * i) = 2 * s * i by ring, div_eq_mul_inv]
      ring
    rw [Finset.sum_congr rfl fun i _ => hterm' i, ← Finset.mul_sum, sum_pow_eq_ite ℓ hx]
    by_cases hjs : j = s
    · subst hjs
      rw [if_pos rfl, if_pos (div_self (pow_ne_zero _ (pow_ne_zero _ hz0))), mul_comm ((ℓ : k)⁻¹),
        mul_assoc, inv_mul_cancel₀ (natCast_order_ne_zero ζ ℓ), mul_one]
    · rw [if_neg hjs, if_neg (fun h => hjs (hp.pow_inj (Finset.mem_range.mp hj) (by omega)
        (eq_of_div_eq_one h))), mul_zero]
  rw [Finset.sum_comm, Finset.sum_congr rfl hsum, Finset.sum_ite_eq',
    if_pos (Finset.mem_range.mpr (by omega))]

/-- **The ribbon element acts on `V_{2s}` by `ζ^(2s(s+1))`.** -/
theorem simpleRep_ribbonElement (s : ℕ) (hs : 2 * s < ℓ) :
    simpleRep ζ ℓ (2 * s) hs (ribbonElement ζ ℓ) = (ζ : k) ^ (2 * s * (s + 1)) • 1 := by
  set ρ := simpleRep ζ ℓ (2 * s) hs
  set c : k := (ζ : k) ^ (2 * s * (s + 1))
  have hlast : ρ (ribbonElement ζ ℓ) (Pi.single (Fin.last (2 * s)) 1) =
      c • Pi.single (Fin.last (2 * s)) 1 := by
    rw [ribbonElement, map_mul, Module.End.mul_apply, simpleRep_drinfeldElement_last, map_smul,
      simpleRep_K_pow_last, smul_smul]
    congr 1
    show _ = (ζ : k) ^ (2 * s * (s + 1))
    rw [inv_pow, show 2 * s * (s + 1) = 2 * s * s + 2 * s by ring, pow_add]
    congr 1
    refine inv_eq_of_mul_eq_one_left ?_
    rw [← pow_add, show 2 * s + 2 * s * (ℓ - 1) = ℓ * (2 * s) by
      obtain ⟨m, rfl⟩ : ∃ m, ℓ = m + 1 := ⟨ℓ - 1, by have := order_pos ℓ; omega⟩
      rw [Nat.add_sub_cancel]; ring, pow_mul, hζ.out.pow_eq_one, one_pow]
  have hall : ∀ (t : ℕ) (ht : t ≤ 2 * s),
      ρ (ribbonElement ζ ℓ) (Pi.single ⟨2 * s - t, by omega⟩ 1) =
        c • Pi.single ⟨2 * s - t, by omega⟩ 1 := by
    intro t
    induction t with
    | zero => exact fun _ => hlast
    | succ t ih =>
      intro ht
      have hE := simpleRep_E_single_succ ζ ℓ (2 * s) hs (2 * s - (t + 1)) (by omega)
      have he : (⟨2 * s - (t + 1) + 1, by omega⟩ : Fin (2 * s + 1)) = ⟨2 * s - t, by omega⟩ :=
        Fin.ext (show 2 * s - (t + 1) + 1 = 2 * s - t by omega)
      rw [he] at hE
      have h := congrArg (fun T : Module.End k (Fin (2 * s + 1) → k) =>
        T (Pi.single ⟨2 * s - t, by omega⟩ 1))
        (congrArg ρ (ribbonElement_central ζ ℓ (E ζ ℓ)))
      simp only [map_mul, Module.End.mul_apply] at h
      rw [ih (by omega), map_smul, hE, map_smul, smul_comm] at h
      exact smul_right_injective _ (eWeight_ne_zero ζ ℓ hs (by omega) (by omega)) h
  refine LinearMap.pi_ext fun i x => ?_
  have hx : (Pi.single i x : Fin (2 * s + 1) → k) = x • Pi.single i 1 := by
    rw [← Pi.single_smul, smul_eq_mul, mul_one]
  have hi : i = ⟨2 * s - (2 * s - (i : ℕ)), by omega⟩ :=
    Fin.ext (show (i : ℕ) = 2 * s - (2 * s - (i : ℕ)) by omega)
  rw [hx, map_smul, map_smul, hi, hall _ (by omega)]
  rfl

/-- The inverse of the ribbon element acts on `V_{2s}` by `ζ^(-2s(s+1))`. -/
theorem simpleRep_inverse_ribbonElement (s : ℕ) (hs : 2 * s < ℓ) :
    simpleRep ζ ℓ (2 * s) hs (Ring.inverse (ribbonElement ζ ℓ)) =
      (((ζ : k) ^ (2 * s * (s + 1)))⁻¹) • 1 := by
  have h := congrArg (simpleRep ζ ℓ (2 * s) hs)
    (Ring.mul_inverse_cancel _ (isUnit_ribbonElement ζ ℓ))
  rw [map_mul, map_one, simpleRep_ribbonElement, smul_mul_assoc, one_mul] at h
  rw [← h, smul_smul, inv_mul_cancel₀ (pow_ne_zero _ ζ.ne_zero), one_smul]

/-- The trace of `K` on `V_{2s}` is `[2s + 1]`. -/
theorem trace_simpleRep_K (s : ℕ) (hs : 2 * s < ℓ) :
    LinearMap.trace k (Fin (2 * s + 1) → k) (simpleRep ζ ℓ (2 * s) hs (K ζ ℓ)) =
      balancedInt ζ (2 * (s : ℤ) + 1) := by
  rw [show simpleRep ζ ℓ (2 * s) hs (K ζ ℓ) = Matrix.toLin' (kMatrix ζ (2 * s)) by
    simp [simpleRep]; rfl, Matrix.trace_toLin'_eq, kMatrix,
    Matrix.trace_diagonal, show (2 * (s : ℤ) + 1) = ((2 * s + 1 : ℕ) : ℤ) by push_cast; ring,
    balancedInt, Int.sign_eq_one_of_pos (by omega), Int.cast_one, one_mul, Int.natAbs_natCast,
    Finset.sum_range]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 2
  push_cast
  ring

/-- `tr_q^ω(x)` as a sum of traces. -/
theorem omegaTrace_apply (x : SmallSlTwo ζ ℓ) :
    omegaTrace ζ ℓ x = ∑ i : Fin ((ℓ - 1) / 2), balancedInt ζ (2 * (i : ℤ) + 1) *
      LinearMap.trace k (Fin (2 * (i : ℕ) + 1) → k)
        (simpleRep ζ ℓ (2 * (i : ℕ)) (by have := i.isLt; omega) (K ζ ℓ * x)) := by
  simp [omegaTrace, Hopf.quantumCharacter_apply']

/-- On an element that acts on each `V_{2i}` by a scalar `c i`,
`tr_q^ω = ∑ c i [2i + 1]²`. -/
theorem omegaTrace_of_scalar {x : SmallSlTwo ζ ℓ} {c : ℕ → k}
    (h : ∀ (i : ℕ) (hi : 2 * i < ℓ), simpleRep ζ ℓ (2 * i) hi x = c i • 1) :
    omegaTrace ζ ℓ x =
      ∑ i ∈ Finset.range ((ℓ - 1) / 2), c i * balancedInt ζ (2 * (i : ℤ) + 1) ^ 2 := by
  rw [omegaTrace_apply, Finset.sum_range]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, h, mul_smul_comm, mul_one, map_smul, trace_simpleRep_K, smul_eq_mul]
  ring

/-- `tr_q^ω(1) = ∑ [2i + 1]²`. -/
theorem omegaTrace_one :
    omegaTrace ζ ℓ 1 =
      ∑ i ∈ Finset.range ((ℓ - 1) / 2), balancedInt ζ (2 * (i : ℤ) + 1) ^ 2 := by
  rw [omegaTrace_of_scalar ζ ℓ (c := fun _ => 1) fun i hi => by rw [map_one, one_smul]]
  simp

/-- `tr_q^ω(r) = ∑ ζ^(2i(i+1)) [2i + 1]²`. -/
theorem omegaTrace_ribbonElement :
    omegaTrace ζ ℓ (ribbonElement ζ ℓ) = ∑ i ∈ Finset.range ((ℓ - 1) / 2),
      (ζ : k) ^ (2 * i * (i + 1)) * balancedInt ζ (2 * (i : ℤ) + 1) ^ 2 :=
  omegaTrace_of_scalar ζ ℓ fun i hi => simpleRep_ribbonElement ζ ℓ i hi

/-- `tr_q^ω(r⁻¹) = ∑ ζ^(-2i(i+1)) [2i + 1]²`. -/
theorem omegaTrace_inverse_ribbonElement :
    omegaTrace ζ ℓ (Ring.inverse (ribbonElement ζ ℓ)) = ∑ i ∈ Finset.range ((ℓ - 1) / 2),
      ((ζ : k) ^ (2 * i * (i + 1)))⁻¹ * balancedInt ζ (2 * (i : ℤ) + 1) ^ 2 :=
  omegaTrace_of_scalar ζ ℓ fun i hi => simpleRep_inverse_ribbonElement ζ ℓ i hi

/-- The twisted cyclicity `tr_q^ω(x y) = tr_q^ω(y S²(x))`. -/
theorem omegaTrace_mul (x y : SmallSlTwo ζ ℓ) :
    omegaTrace ζ ℓ (x * y) =
      omegaTrace ζ ℓ (y * HopfAlgebra.antipode k (HopfAlgebra.antipode k x)) := by
  simp only [omegaTrace_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  rw [antipode_antipode_eq, ← mul_assoc (K ζ ℓ), ← mul_assoc y, ← mul_assoc y, ← mul_assoc,
    ← mul_assoc, ← mul_assoc]
  conv_rhs => rw [map_mul, LinearMap.trace_mul_comm, ← map_mul, ← mul_assoc, ← mul_assoc,
    ← mul_assoc, K_pow_mul_K, one_mul]
  rw [map_mul, LinearMap.trace_mul_comm, ← map_mul]
  congr 2
  simp only [mul_assoc]

/-- For `ℓ = 3` the quantum trace in `ω = V_0` is the counit. -/
theorem omegaTrace_eq_counit [Fact (Odd (3 : ℕ))] {ξ : kˣ} [Fact (IsPrimitiveRoot (ξ : k) 3)]
    (x : SmallSlTwo ξ 3) : omegaTrace ξ 3 x = Coalgebra.counit (R := k) x := by
  set ρ := simpleRep ξ 3 0 (by norm_num)
  have h : ρ = (Algebra.ofId k (Module.End k (Fin 1 → k))).comp (Bialgebra.counitAlgHom k _) :=
    algHom_ext ξ 3
      (LinearMap.ext fun v => funext fun i => by
        simp [ρ, simpleRep_E_apply, counit_E, Algebra.ofId_apply])
      (LinearMap.ext fun v => funext fun i => by
        simp [ρ, simpleRep_F_apply, counit_F, Algebra.ofId_apply])
      (LinearMap.ext fun v => funext fun i => by
        simp [ρ, simpleRep_K_apply, counit_K, Algebra.ofId_apply])
  rw [omegaTrace_apply, Fin.sum_univ_one]
  have hb : balancedInt ξ (2 * ((0 : Fin 1) : ℤ) + 1) = 1 := by simp [balancedInt]
  rw [hb, one_mul]
  show LinearMap.trace k _ (ρ (K ξ 3 * x)) = _
  rw [h, AlgHom.comp_apply, Algebra.ofId_apply, Algebra.algebraMap_eq_smul_one, map_smul,
    LinearMap.trace_one, Module.finrank_fin_fun, Bialgebra.counitAlgHom_apply,
    Bialgebra.counit_mul, counit_K, one_mul]
  simp

end SmallSlTwo

end QuantumGroup

end
