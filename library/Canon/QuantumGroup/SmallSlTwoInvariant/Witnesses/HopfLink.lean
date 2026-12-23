/-
The Hopf link in the SO(3) invariant of the small quantum group of sl₂.
-/
import Canon.Lemmas.Hopf.QuantumTrace
import Canon.Lemmas.Hopf.TwistForm
import Canon.Lemmas.Hopf.UniversalInvariant
import Canon.Lemmas.Hopf.UniversalInvariantMoves
import Canon.QuantumGroup.SmallSlTwoInvariant.Witnesses.GaussValues

/-!
# The quantum traces in `ω` of the clasp

With `R⁻¹ = (S ⊗ id)(R)`, the element `z = (id ⊗ tr_q^ω)((S ⊗ id)(R⁻¹ R₂₁⁻¹))` is central. Only the
Cartan part of `R` contributes to its value on a lowest weight vector, which shows that `z` acts
on `V_{2s}` by `tr_q^ω(K^{2s})`. So the number of the clasp with both crossings changed is the
double Gauss sum `tr_q^ω(r⁻¹) tr_q^ω(r)`.

## Main results

* `QuantumGroup.SmallSlTwo.apply_omegaTrace_claspElement_inverse`
-/

noncomputable section

open TensorProduct HenningsSmall

namespace QuantumGroup.SmallSlTwo

attribute [local instance] isSmallRoot

variable {k : Type*} [Field k] (ζ : kˣ) (ℓ : ℕ) [hodd : Fact (Odd ℓ)]
  [hζ : Fact (IsPrimitiveRoot (ζ : k) ℓ)]

/-- The quantum trace in `ω` is invariant under the adjoint action. -/
theorem omegaTrace_isAdInvariant : Hopf.IsAdInvariant k (omegaTrace ζ ℓ) := fun x y => by
  have hK : Hopf.IsPivotalElem k (K ζ ℓ) :=
    { isGroupLikeElem := ⟨counit_K ζ ℓ, comul_K ζ ℓ⟩
      antipode_antipode := fun x => by rw [antipode_antipode_eq, antipode_K] }
  simp only [omegaTrace, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, Finset.mul_sum,
    (hK.isAdInvariant_quantumCharacter _) x y]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- The antipode at a power of `K`. -/
theorem antipode_K_pow (j : ℕ) :
    HopfAlgebra.antipode k (K ζ ℓ ^ j) = K ζ ℓ ^ ((ℓ - 1) * j) := by
  have hg : IsGroupLikeElem k (K ζ ℓ) := ⟨counit_K ζ ℓ, comul_K ζ ℓ⟩
  refine left_inv_eq_right_inv (hg.pow (n := j)).antipode_mul_cancel ?_
  rw [← pow_add, show j + (ℓ - 1) * j = ℓ * j by
    rw [Nat.sub_mul, one_mul, Nat.add_sub_cancel' (Nat.le_mul_of_pos_left j (order_pos ℓ))],
    pow_mul, K_pow, one_pow]

/-- A vector moved by `E` has no component at the lowest weight. -/
theorem simpleRep_antipode_E_last (n : ℕ) (hn : n < ℓ) {m : ℕ} (hm : m ≠ 0) (d : ℕ)
    (v : Fin (n + 1) → k) :
    simpleRep ζ ℓ n hn (HopfAlgebra.antipode k (E ζ ℓ ^ m * K ζ ℓ ^ d)) v (Fin.last n) = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
  have hKv : ∀ (j : ℕ) (w : Fin (n + 1) → k), w (Fin.last n) = 0 →
      simpleRep ζ ℓ n hn (K ζ ℓ ^ j) w (Fin.last n) = 0 := by
    intro j
    induction j with
    | zero => exact fun w hw => by simpa using hw
    | succ j ih =>
      intro w hw
      rw [pow_succ, map_mul, Module.End.mul_apply]
      exact ih _ (by rw [simpleRep_K_apply, hw, mul_zero])
  rw [pow_succ, HopfAlgebra.antipode_mul_antidistrib, HopfAlgebra.antipode_mul_antidistrib,
    antipode_K_pow, antipode_E, map_mul, Module.End.mul_apply]
  refine hKv _ _ ?_
  rw [neg_mul, map_neg, LinearMap.neg_apply, Pi.neg_apply, neg_eq_zero, mul_assoc, map_mul,
    Module.End.mul_apply, simpleRep_E_apply, dif_neg (by simp)]

/-- `[2a+1] tr(K^(2s+1) | V_{2a}) [2s+1]² = [2s+1] [2a+1] [(2s+1)(2a+1)]`. -/
theorem trace_simpleRep_K_pow_mul [NeZero ℓ] (hℓ : 3 ≤ ℓ) {a s : ℕ} {ha : 2 * a < ℓ} :
    balancedInt ζ (2 * (a : ℤ) + 1) *
        LinearMap.trace k (Fin (2 * a + 1) → k) (simpleRep ζ ℓ (2 * a) ha (K ζ ℓ ^ (2 * s + 1))) *
        balancedInt ζ (2 * (s : ℤ) + 1) ^ 2 =
      quantumNumber ζ ((2 * s + 1 : ℕ) : ZMod ℓ) * quantumNumber ζ ((2 * a + 1 : ℕ) : ZMod ℓ) *
        quantumNumber ζ (((2 * s + 1 : ℕ) : ZMod ℓ) * ((2 * a + 1 : ℕ) : ZMod ℓ)) := by
  have hmat : simpleRep ζ ℓ (2 * a) ha (K ζ ℓ) = Matrix.toLinAlgEquiv' (kMatrix ζ (2 * a)) := by
    simp [simpleRep]
  have htr : LinearMap.trace k (Fin (2 * a + 1) → k)
      (simpleRep ζ ℓ (2 * a) ha (K ζ ℓ ^ (2 * s + 1))) =
      balancedInt (ζ ^ (2 * s + 1)) ((2 * a + 1 : ℕ) : ℤ) := by
    rw [map_pow, hmat, ← map_pow]
    show LinearMap.trace k _ (Matrix.toLin' _) = _
    rw [Matrix.trace_toLin'_eq, kMatrix, Matrix.diagonal_pow, Matrix.trace_diagonal, balancedInt,
      Int.sign_eq_one_of_pos (by omega), Int.cast_one, one_mul, Int.natAbs_natCast,
      Finset.sum_range]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Pi.pow_apply, ← Units.val_pow_eq_pow_val]
    congr 1
    rw [← zpow_natCast (ζ ^ _) (2 * s + 1), ← zpow_natCast ζ (2 * s + 1), ← zpow_mul, ← zpow_mul]
    congr 1
    push_cast
    ring
  have hq := hζ.out.pow_eq_one
  have hd := rootExp_sub_inv_ne_zero (ℓ := ℓ) hζ.out hℓ
  have e := balancedInt_natCast_mul_sub (ζ ^ (2 * s + 1)) (2 * a + 1)
  have hA := balancedInt_eq_quantumNumber_natCast (ζ := ζ) hℓ (2 * a + 1)
  have hS := balancedInt_eq_quantumNumber_natCast (ζ := ζ) hℓ (2 * s + 1)
  have hS' := balancedInt_natCast_mul_sub ζ (2 * s + 1)
  rw [htr, show (2 * (a : ℤ) + 1) = ((2 * a + 1 : ℕ) : ℤ) by push_cast; ring,
    show (2 * (s : ℤ) + 1) = ((2 * s + 1 : ℕ) : ℤ) by push_cast; ring, hA, ← Nat.cast_mul, ← hS]
  simp only [Units.val_pow_eq_pow_val, ← inv_pow] at e
  simp only [Units.val_inv_eq_inv_val, inv_pow, ← pow_mul] at e hS'
  rw [show quantumNumber ζ (((2 * s + 1) * (2 * a + 1) : ℕ) : ZMod ℓ) =
      (rootExp ζ (((2 * s + 1) * (2 * a + 1) : ℕ) : ZMod ℓ) -
        rootExp ζ (-(((2 * s + 1) * (2 * a + 1) : ℕ) : ZMod ℓ))) / ((ζ : k) - (ζ : k)⁻¹) from rfl,
    rootExp_neg hq, rootExp_natCast hq, mul_div_assoc', eq_div_iff hd]
  linear_combination (quantumNumber ζ ((2 * a + 1 : ℕ) : ZMod ℓ) *
      balancedInt ζ ((2 * s + 1 : ℕ) : ℤ)) * e +
    (quantumNumber ζ ((2 * a + 1 : ℕ) : ZMod ℓ) * balancedInt ζ ((2 * s + 1 : ℕ) : ℤ) *
      balancedInt (ζ ^ (2 * s + 1)) ((2 * a + 1 : ℕ) : ℤ)) * hS'

/-- An element that commutes with the algebra acts on `V_n` by the scalar that is its diagonal
entry at the lowest weight vector. -/
theorem simpleRep_eq_smul_one (n : ℕ) (hn : n < ℓ) {z : SmallSlTwo ζ ℓ}
    (hz : ∀ x, x * z = z * x) {c : k}
    (hc : simpleRep ζ ℓ n hn z (Pi.single (Fin.last n) 1) (Fin.last n) = c) :
    simpleRep ζ ℓ n hn z = c • 1 := by
  set ρ := simpleRep ζ ℓ n hn
  set w : Fin (n + 1) → k := Pi.single (Fin.last n) 1
  have hcomm : ∀ x v, ρ z (ρ x v) = ρ x (ρ z v) := fun x v => by
    rw [← Module.End.mul_apply, ← map_mul, ← hz, map_mul, Module.End.mul_apply]
  have hlast : ρ z w = c • w := by
    have hF : ρ (F ζ ℓ) (ρ z w) = 0 := by
      rw [← hcomm, simpleRep_F_single_last, map_zero]
    funext i
    by_cases hi : i = Fin.last n
    · subst hi; simp [hc, w]
    · have hlt : (i : ℕ) < n := Fin.val_lt_last hi
      have h := congrFun hF ⟨(i : ℕ) + 1, by omega⟩
      rw [simpleRep_F_apply, if_pos (Nat.succ_pos _), Pi.zero_apply] at h
      simpa [w, hi] using h
  have hall : ∀ (t : ℕ) (ht : t ≤ n), ρ z (Pi.single ⟨n - t, by omega⟩ 1) =
      c • Pi.single ⟨n - t, by omega⟩ 1 := by
    intro t
    induction t with
    | zero => exact fun _ => hlast
    | succ t ih =>
      intro ht
      have hE := simpleRep_E_single_succ ζ ℓ n hn (n - (t + 1)) (by omega)
      have he : (⟨n - (t + 1) + 1, by omega⟩ : Fin (n + 1)) = ⟨n - t, by omega⟩ :=
        Fin.ext (show n - (t + 1) + 1 = n - t by omega)
      rw [he] at hE
      have h := hcomm (E ζ ℓ) (Pi.single ⟨n - t, by omega⟩ 1)
      rw [ih (by omega), map_smul, hE, map_smul, smul_comm] at h
      exact smul_right_injective _ (eWeight_ne_zero ζ ℓ hn (by omega) (by omega)) h
  refine LinearMap.pi_ext fun i x => ?_
  have hx : (Pi.single i x : Fin (n + 1) → k) = x • Pi.single i 1 := by
    rw [← Pi.single_smul, smul_eq_mul, mul_one]
  have hi : i = ⟨n - (n - (i : ℕ)), by omega⟩ :=
    Fin.ext (show (i : ℕ) = n - (n - (i : ℕ)) by omega)
  rw [hx, map_smul, map_smul, hi, hall _ (by omega)]
  rfl

/-- The element got by evaluating `tr_q^ω` on the second component of the clasp with both
crossings changed acts on the lowest weight vector of `V_{2s}` by `tr_q^ω(K^{2s})`. -/
theorem simpleRep_claspElement_last (s : ℕ) (hs : 2 * s < ℓ) :
    simpleRep ζ ℓ (2 * s) hs (TensorProduct.rid k _ ((omegaTrace ζ ℓ).lTensor _
        (Hopf.claspElement k (TensorProduct.comm k _ _ (Ring.inverse (rMatrix ζ ℓ))))))
        (Pi.single (Fin.last (2 * s)) 1) (Fin.last (2 * s)) =
      omegaTrace ζ ℓ (K ζ ℓ ^ (2 * s)) := by
  classical
  set ω := omegaTrace ζ ℓ
  set w : Fin (2 * s + 1) → k := Pi.single (Fin.last (2 * s)) 1
  let L : SmallSlTwo ζ ℓ ⊗[k] SmallSlTwo ζ ℓ →ₗ[k] k :=
    LinearMap.proj (Fin.last (2 * s)) ∘ₗ LinearMap.applyₗ w ∘ₗ
      (simpleRep ζ ℓ (2 * s) hs).toLinearMap ∘ₗ (TensorProduct.rid k _).toLinearMap ∘ₗ
        ω.lTensor _ ∘ₗ (HopfAlgebra.antipode k).rTensor _
  have hterm : ∀ m a b n d e : ℕ,
      L ((HopfAlgebra.antipode k (F ζ ℓ ^ m * K ζ ℓ ^ a) * (E ζ ℓ ^ n * K ζ ℓ ^ d)) ⊗ₜ[k]
          (E ζ ℓ ^ m * K ζ ℓ ^ b * HopfAlgebra.antipode k (F ζ ℓ ^ n * K ζ ℓ ^ e))) =
        if m = 0 then (if n = 0 then
          ((ζ : k)⁻¹) ^ (2 * s * (a + (ℓ - 1) * d)) * ω (K ζ ℓ ^ (b + (ℓ - 1) * e))
          else 0) else 0 := by
    intro m a b n d e
    simp only [L, LinearMap.comp_apply, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul,
      LinearEquiv.coe_coe, TensorProduct.rid_tmul, AlgHom.toLinearMap_apply,
      LinearMap.applyₗ_apply_apply, LinearMap.proj_apply, map_smul, smul_eq_mul]
    rw [HopfAlgebra.antipode_mul_antidistrib
      (a := HopfAlgebra.antipode k (F ζ ℓ ^ m * K ζ ℓ ^ a)), antipode_antipode_eq,
      mul_assoc (K ζ ℓ),
      mul_assoc (F ζ ℓ ^ m), ← pow_add, map_mul (simpleRep ζ ℓ (2 * s) hs),
      Module.End.mul_apply, map_mul (simpleRep ζ ℓ (2 * s) hs), Module.End.mul_apply]
    split_ifs with hm hn
    · subst hm hn
      rw [pow_zero, pow_zero, one_mul, one_mul, one_mul, one_mul, antipode_K_pow,
        antipode_K_pow, simpleRep_K_pow_last, map_smul, simpleRep_K_single, map_smul, map_smul,
        simpleRep_K_pow_last, Fin.val_last, ← pow_add]
      simp only [Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]
      rw [show ((2 * s : ℕ) : ℤ) - 2 * ((2 * s : ℕ) : ℤ) = -((2 * s : ℕ) : ℤ) by ring, zpow_neg,
        zpow_natCast, Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val, ← inv_pow,
        ← pow_add, ← pow_add, mul_comm (ω _)]
      congr 1
      rw [inv_pow, inv_pow, inv_inj,
        show 2 * s * (a + (ℓ - 1)) + (2 * s + 2 * s * ((ℓ - 1) * d)) =
          2 * s * (a + (ℓ - 1) * d) + ℓ * (2 * s) by
        obtain ⟨p, rfl⟩ : ∃ p, ℓ = p + 1 := ⟨ℓ - 1, by have := order_pos ℓ; omega⟩
        rw [Nat.add_sub_cancel]; ring, pow_add _ _ (ℓ * (2 * s)), pow_mul (ζ : k) ℓ,
        hζ.out.pow_eq_one, one_pow, mul_one]
    · rw [simpleRep_antipode_E_last ζ ℓ _ hs hn, mul_zero]
    · rw [simpleRep_F_pow_mul_K_pow_last ζ ℓ _ hs hm, map_zero, map_zero, Pi.zero_apply, mul_zero]
  have hR := isUniversalRMatrix ζ ℓ
  rw [Hopf.claspElement, TensorProduct.comm_comm, hR.ringInverse_eq]
  change L _ = _
  rw [rMatrix]
  simp only [Finset.sum_mul, Finset.smul_sum, Finset.mul_sum, smul_smul, smul_mul_smul_comm,
    Algebra.TensorProduct.tmul_mul_tmul, map_sum, map_smul, LinearMap.rTensor_tmul,
    TensorProduct.comm_tmul, hterm, smul_eq_mul, mul_ite, mul_zero]
  simp only [Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq',
    Finset.mem_range, order_pos ℓ, if_true, pow_zero, QuantumGroup.qFactorial, Finset.range_zero,
    Finset.prod_empty, Nat.zero_mul, Nat.zero_div, div_one, one_mul]
  have hz0 : (ζ : k) ≠ 0 := ζ.ne_zero
  have hp := isPrimitiveRoot_sq ζ ℓ
  have horth : ∀ (t u : ℕ), t < ℓ → u < ℓ →
      ∑ i ∈ Finset.range ℓ, ((((ζ : k) ^ 2) ^ t) / (((ζ : k) ^ 2) ^ u)) ^ i =
        if t = u then (ℓ : k) else 0 := by
    intro t u ht hu
    have hx : ((((ζ : k) ^ 2) ^ t) / (((ζ : k) ^ 2) ^ u)) ^ ℓ = 1 := by
      rw [div_pow, ← pow_mul _ t, ← pow_mul _ u, mul_comm t, mul_comm u, pow_mul, pow_mul,
        hp.pow_eq_one, one_pow, one_pow, div_one]
    rw [sum_pow_eq_ite ℓ hx]
    refine if_congr ⟨fun h => hp.pow_inj ht hu (eq_of_div_eq_one h), fun h => ?_⟩ rfl rfl
    rw [h, div_self (pow_ne_zero _ (pow_ne_zero _ hz0))]
  set e₀ := (ℓ - s) % ℓ
  have he₀ : e₀ < ℓ := Nat.mod_lt _ (order_pos ℓ)
  have hpe : ((ζ : k) ^ 2) ^ e₀ * ((ζ : k) ^ 2) ^ s = 1 := by
    rw [← pow_eq_pow_mod _ hp.pow_eq_one, ← pow_add, Nat.sub_add_cancel (by omega),
      hp.pow_eq_one]
  calc _ = (ℓ : k)⁻¹ * (ℓ : k)⁻¹ * ∑ e ∈ Finset.range ℓ, ∑ b ∈ Finset.range ℓ,
        (∑ a ∈ Finset.range ℓ, ((((ζ : k) ^ 2) ^ b) / (((ζ : k) ^ 2) ^ s)) ^ a) *
          (∑ d ∈ Finset.range ℓ, ((((ζ : k) ^ 2) ^ e) / (((ζ : k) ^ 2) ^ e₀)) ^ d) *
          ω (K ζ ℓ ^ (b + (ℓ - 1) * e)) := by
        refine (Finset.sum_congr rfl fun e _ => ?_).trans (Finset.mul_sum _ _ _).symm
        rw [Finset.mul_sum]
        refine ((Finset.sum_congr rfl fun _ _ => Finset.sum_comm).trans Finset.sum_comm).trans ?_
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.sum_comm, Finset.sum_mul_sum, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun d _ => ?_
        rw [eq_inv_of_mul_eq_one_left hpe]
        have hX : (((ζ : k) ^ 2) ^ s) ^ (ℓ - 1) = (((ζ : k) ^ 2) ^ s)⁻¹ := by
          refine eq_inv_of_mul_eq_one_left ?_
          rw [← pow_succ, Nat.sub_add_cancel (order_pos ℓ), ← pow_mul, mul_comm, pow_mul,
            hp.pow_eq_one, one_pow]
        rw [show ((ζ : k)⁻¹) ^ (2 * s * (a + (ℓ - 1) * d)) =
            ((((ζ : k) ^ 2) ^ s) ^ a)⁻¹ * (((((ζ : k) ^ 2) ^ s) ^ (ℓ - 1)) ^ d)⁻¹ by
          rw [inv_pow, ← mul_inv, ← pow_mul _ (ℓ - 1), ← pow_add, ← pow_mul, ← pow_mul,
            mul_assoc], hX, div_pow, div_pow, ← pow_mul _ 2 b, ← pow_mul _ (2 * b),
          ← pow_mul _ 2 e, ← pow_mul _ (2 * e), show 2 * b * a = 2 * a * b by ring]
        simp only [div_eq_mul_inv]
        ring
    _ = _ := by
        rw [Finset.sum_eq_single e₀ (fun e he hne => Finset.sum_eq_zero fun b _ => by
            rw [horth e e₀ (Finset.mem_range.1 he) he₀, if_neg hne, mul_zero, zero_mul])
            (fun h => absurd (Finset.mem_range.2 he₀) h),
          Finset.sum_eq_single s (fun b hb hne => by
            rw [horth b s (Finset.mem_range.1 hb) (by omega), if_neg hne, zero_mul, zero_mul])
            (fun h => absurd (Finset.mem_range.2 (by omega)) h),
          horth s s (by omega) (by omega), horth e₀ e₀ he₀ he₀, if_pos rfl, if_pos rfl]
        have hl := natCast_order_ne_zero ζ ℓ
        rw [show K ζ ℓ ^ (s + (ℓ - 1) * e₀) = K ζ ℓ ^ (2 * s) by
          rw [pow_eq_pow_mod _ (K_pow ζ ℓ), pow_eq_pow_mod (2 * s) (K_pow ζ ℓ)]
          congr 1
          refine (ZMod.natCast_eq_natCast_iff' _ _ ℓ).1 ?_
          rw [Nat.cast_add, Nat.cast_mul, ZMod.natCast_mod, Nat.cast_mul,
            Nat.cast_sub (order_pos ℓ : 1 ≤ ℓ), Nat.cast_sub (show s ≤ ℓ by omega),
            ZMod.natCast_self]
          push_cast
          ring]
        field_simp

/-- The value of the clasp with both crossings changed in `tr_q^ω ⊗ tr_q^ω` is
`tr_q^ω(r⁻¹) tr_q^ω(r)`. -/
theorem apply_omegaTrace_claspElement_inverse (hℓ : 3 ≤ ℓ) (h2 : (2 : k) ≠ 0) :
    omegaTrace ζ ℓ (TensorProduct.lid k _ ((omegaTrace ζ ℓ).rTensor _
        (Hopf.claspElement k (TensorProduct.comm k _ _ (Ring.inverse (rMatrix ζ ℓ)))))) =
      omegaTrace ζ ℓ (Ring.inverse (ribbonElement ζ ℓ)) *
        omegaTrace ζ ℓ (ribbonElement ζ ℓ) := by
  have : NeZero ℓ := ⟨(order_pos ℓ).ne'⟩
  have hR := isUniversalRMatrix ζ ℓ
  have hR' : Hopf.IsUniversalRMatrix k
      (TensorProduct.comm k _ _ (Ring.inverse (rMatrix ζ ℓ))) :=
    hR.comm_inv (Ring.mul_inverse_cancel _ hR.isUnit) (Ring.inverse_mul_cancel _ hR.isUnit)
  rw [Hopf.apply_lid_rTensor_eq_apply_rid_lTensor]
  set z := TensorProduct.rid k _ ((omegaTrace ζ ℓ).lTensor _
    (Hopf.claspElement k (TensorProduct.comm k _ _ (Ring.inverse (rMatrix ζ ℓ))))) with hz
  have hc : ∀ x, x * z = z * x :=
    hR'.rid_lTensor_claspElement_central (omegaTrace_isAdInvariant ζ ℓ)
  have hscalar : ∀ (i : ℕ) (hi : 2 * i < ℓ),
      simpleRep ζ ℓ (2 * i) hi z = omegaTrace ζ ℓ (K ζ ℓ ^ (2 * i)) • 1 := fun i hi =>
    simpleRep_eq_smul_one ζ ℓ (2 * i) hi hc (simpleRep_claspElement_last ζ ℓ i hi)
  rw [omegaTrace_of_scalar ζ ℓ hscalar, ← sum_hopfLink hℓ h2]
  refine Finset.sum_congr rfl fun s hs => ?_
  rw [Finset.mem_range] at hs
  rw [omegaTrace_apply, Finset.sum_mul, Finset.sum_range]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← pow_succ', trace_simpleRep_K_pow_mul ζ ℓ hℓ (a := (a : ℕ)) (s := s)]

end QuantumGroup.SmallSlTwo

end
