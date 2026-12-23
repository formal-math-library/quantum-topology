import Canon.RepresentationTheory.QuantumGroup.HabiroLe.CartanDatum.CablingYangBaxter
import Canon.Models.QuantumSlTwoWeights

noncomputable section

namespace CablingYangBaxterSanity

open QuantumGroup QuantumGroup.DrinfeldJimbo QuantumGroup.WeightCartan
  QuantumGroup.CablingYangBaxter TensorProduct
open scoped Matrix
open SlTwoQuasiRModel (sl2 gram_sl2 sl2QuasiR cc
  theta gs)
open SlTwoWeightsModel (det_sl2_ne wt wts proj isWeightDecomposition proj_single)

/-- At `sl₃` (Gram matrix `!![2, -1; -1, 2]`): `(α₁ + A (1, 1), α₂) = (α₁, α₂) + (1, 1) · α₂`,
that is `0 = -1 + 1`.
See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
theorem cartanExponent_add_mulVec_left_sl3 :
    cartanExponent !![(2 : ℤ), -1; -1, 2]
        (![2, -1] + !![(2 : ℤ), -1; -1, 2] *ᵥ ![1, 1]) ![-1, 2] = 0 := by
  rw [cartanExponent_add_mulVec_left _ (by ext i j; fin_cases i <;> fin_cases j <;> rfl)
    (by simp [Matrix.det_fin_two_of])]
  simp [cartanExponent, Matrix.det_fin_two_of, Matrix.adjugate_fin_two_of, Matrix.mulVec,
    dotProduct, Fin.sum_univ_two]

/-- At `sl₃`: `(α₁, α₂ + A (1, 0)) = (α₁, α₂) + α₁ · (1, 0) = -1 + 2 = 1`.
See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
theorem cartanExponent_add_mulVec_right_sl3 :
    cartanExponent !![(2 : ℤ), -1; -1, 2] ![2, -1]
        (![-1, 2] + !![(2 : ℤ), -1; -1, 2] *ᵥ ![1, 0]) = 1 := by
  rw [cartanExponent_add_mulVec_right _ (by simp [Matrix.det_fin_two_of])]
  simp [cartanExponent, Matrix.det_fin_two_of, Matrix.adjugate_fin_two_of, Matrix.mulVec,
    dotProduct, Fin.sum_univ_two]

/-- The weight of `e_0` in `V_3` is `2`; proved by unfolding `wt` and `SlTwoModule.weight`.
See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
theorem wt_three_zero : wt 3 0 = fun _ => 2 := by
  funext u
  simp [wt, SlTwoModule.weight]

/-- The weight of `e_2` in `V_3` is `-2`; proved by unfolding `wt` and `SlTwoModule.weight`.
See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
theorem wt_three_two : wt 3 2 = fun _ => -2 := by
  funext u
  simp [wt, SlTwoModule.weight]

/-- `M_2 e_0 = v^{-(2, 2)} e_0 = v^{-2} e_0` on `V_3` (`(2, 2) = 2·2/2`).
See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
theorem weightRow_two_single_zero :
    weightRow (Matrix.of sl2.pairing) (wts 3) (proj 3) (wt 3 0) (Pi.single 0 1 : Fin 3 → RatFunc ℚ) =
      ((ratParam ℚ ^ (-2 : ℤ) : (RatFunc ℚ)ˣ) : RatFunc ℚ) •
        (Pi.single 0 1 : Fin 3 → RatFunc ℚ) := by
  have hm : wt 3 0 ∈ wts 3 := Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have h := LinearMap.congr_fun (weightRow_mul_proj (isWeightDecomposition 3) (Matrix.of sl2.pairing) (wt 3 0) hm)
    (Pi.single 0 1 : Fin 3 → RatFunc ℚ)
  simp only [Module.End.mul_apply, proj_single, LinearMap.smul_apply] at h
  rw [h, wt_three_zero]
  congr 3
  simp [cartanExponent, Matrix.adjugate_subsingleton, dotProduct, gram_sl2]

/-- `M_{-2} e_0 = v^{-(2, -2)} e_0 = v^{2} e_0` on `V_3`: the sign of the exponent (a reading with
`v^{+(a, b)}` gives `v^{-2}` here and `v^{2}` above).
See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
theorem weightRow_neg_two_single_zero :
    weightRow (Matrix.of sl2.pairing) (wts 3) (proj 3) (wt 3 2) (Pi.single 0 1 : Fin 3 → RatFunc ℚ) =
      ((ratParam ℚ ^ (2 : ℤ) : (RatFunc ℚ)ˣ) : RatFunc ℚ) •
        (Pi.single 0 1 : Fin 3 → RatFunc ℚ) := by
  have hm : wt 3 0 ∈ wts 3 := Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have h := LinearMap.congr_fun (weightRow_mul_proj (isWeightDecomposition 3) (Matrix.of sl2.pairing) (wt 3 2) hm)
    (Pi.single 0 1 : Fin 3 → RatFunc ℚ)
  simp only [Module.End.mul_apply, proj_single, LinearMap.smul_apply] at h
  rw [h, wt_three_zero, wt_three_two]
  congr 3
  simp [cartanExponent, Matrix.adjugate_subsingleton, dotProduct, gram_sl2]

section Coeff

variable {k : Type*} [Field k]

/-- `v_i = v` for `sl₂`, over any field.
See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
theorem param_sl2_val : ((SlTwoModule.param (k := k) sl2 : (RatFunc k)ˣ) : RatFunc k) =
    RatFunc.X := by
  rw [SlTwoModule.param, Matrix.of_apply, gram_sl2]
  norm_num
  rfl

/-- `v^{n+1} - v^{-(n+1)} ≠ 0`.
See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
theorem X_pow_sub_inv_ne_zero (n : ℕ) :
    (RatFunc.X : RatFunc k) ^ (n + 1) - ((RatFunc.X : RatFunc k) ^ (n + 1))⁻¹ ≠ 0 := by
  have h := SlTwoRMatrix.param_pow_sub_inv_ne_zero (k := k) sl2 n
  rwa [param_sl2_val] at h

/-- The hypothesis `hgen` of the q-binomial formula at `x = v⁻¹`.
See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
theorem X_inv_pow_sub_inv_ne_zero (n : ℕ) :
    (RatFunc.X : RatFunc k)⁻¹ ^ (n + 1) - ((RatFunc.X : RatFunc k)⁻¹ ^ (n + 1))⁻¹ ≠ 0 := by
  have h := X_pow_sub_inv_ne_zero (k := k) n
  rw [inv_pow, inv_inv]
  intro h'
  apply h
  rw [← neg_eq_zero, neg_sub, h']

/-- The ratio of consecutive coefficients, in plain variables (`t = v`, `p = v^n`,
`g = [n+1]_{v²}`).
See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
theorem ratio_eq {F : Type*} [Field F] (t p g c : F) (ht : t ≠ 0) (hp : p ≠ 0)
    (ht2 : t ^ 2 - 1 ≠ 0) (hq : (p * t) ^ 2 - 1 ≠ 0) (hg : g * (t ^ 2 - 1) = (p * t) ^ 2 - 1) :
    -c / ((t - t⁻¹)⁻¹ * g) = c * ((t⁻¹ - t) ^ 2 * p⁻¹ / ((p * t)⁻¹ - p * t)) := by
  have hgv : g = ((p * t) ^ 2 - 1) / (t ^ 2 - 1) := by
    rw [eq_div_iff ht2]
    exact hg
  subst hgv
  have hpt : p * t ≠ 0 := mul_ne_zero hp ht
  have hq' : 1 - (p * t) ^ 2 ≠ 0 := by
    intro h
    apply hq
    linear_combination -h
  have ht2' : t * t - 1 ≠ 0 := by
    intro h
    apply ht2
    linear_combination h
  have hq2 : p * t * (p * t) - 1 ≠ 0 := by
    intro h
    apply hq
    linear_combination h
  field_simp
  ring_nf
  rw [show (1 - t ^ 2 * p ^ 2) = -(-1 + t ^ 2 * p ^ 2) by ring, inv_neg]
  ring

/-- The coefficients of Lusztig's `Θ` in the support model are `SlTwoRMatrix.thetaCoeff` at
`x = v⁻¹`:
`c_n = thetaCoeff (v⁻¹) n` (both ratios are `-(v - v⁻¹)(v² - 1)/(v^{2n+2} - 1)`).
See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
theorem cc_eq_thetaCoeff (n : ℕ) :
    cc (k := k) n = SlTwoRMatrix.thetaCoeff (RatFunc.X : RatFunc k)⁻¹ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [SlTwoYangBaxter.thetaCoeff_succ, ← ih]
    show -cc n / ((RatFunc.X - (RatFunc.X : RatFunc k)⁻¹)⁻¹ * gs (n + 1)) = _
    have ht : (RatFunc.X : RatFunc k) ≠ 0 := RatFunc.X_ne_zero
    have hg : gs (k := k) (n + 1) * ((RatFunc.X : RatFunc k) ^ 2 - 1) =
        ((RatFunc.X : RatFunc k) ^ 2) ^ (n + 1) - 1 := geom_sum_mul _ _
    have hD' := X_pow_sub_inv_ne_zero (k := k) n
    have hxx : (RatFunc.X : RatFunc k) - (RatFunc.X : RatFunc k)⁻¹ ≠ 0 := by
      intro h
      apply hD'
      have h2 : (RatFunc.X : RatFunc k)⁻¹ = RatFunc.X := (sub_eq_zero.1 h).symm
      rw [← inv_pow, h2, sub_self]
    have ht2 : (RatFunc.X : RatFunc k) ^ 2 - 1 ≠ 0 := by
      have e : (RatFunc.X : RatFunc k) ^ 2 - 1 =
          RatFunc.X * (RatFunc.X - (RatFunc.X : RatFunc k)⁻¹) := by
        field_simp
      rw [e]
      exact mul_ne_zero ht hxx
    have hg' : gs (k := k) (n + 1) * ((RatFunc.X : RatFunc k) ^ 2 - 1) =
        ((RatFunc.X : RatFunc k) ^ n * RatFunc.X) ^ 2 - 1 := by
      rw [hg]
      ring
    have hpn : (RatFunc.X : RatFunc k) ^ n ≠ 0 := pow_ne_zero _ ht
    rw [pow_succ] at hD'
    have hpx : (RatFunc.X : RatFunc k) ^ n * RatFunc.X ≠ 0 := mul_ne_zero hpn ht
    have hq : ((RatFunc.X : RatFunc k) ^ n * RatFunc.X) ^ 2 - 1 ≠ 0 := by
      intro h
      apply hD'
      field_simp
      linear_combination h
    have e1 : (RatFunc.X : RatFunc k)⁻¹ ^ n = ((RatFunc.X : RatFunc k) ^ n)⁻¹ := inv_pow _ _
    have e2 : (RatFunc.X : RatFunc k)⁻¹ ^ (n + 1) =
        ((RatFunc.X : RatFunc k) ^ n * RatFunc.X)⁻¹ := by
      rw [inv_pow, pow_succ]
    rw [inv_inv, e1, e2, inv_inv]
    exact ratio_eq _ _ _ _ ht hpn ht2 hq hg'

end Coeff

section Assembly

variable {k : Type*} [Field k] (N : ℕ)

/-- `ρ(K_{nα}) = ρ(K_α)^n`.
See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
theorem rep_K_nat (n : ℕ) :
    SlTwoModule.rep k sl2 N (K (fun _ => (n : ℤ))) =
      SlTwoModule.rep k sl2 N (K ((1 : Matrix Unit Unit ℤ) ())) ^ n := by
  induction n with
  | zero =>
    rw [pow_zero, ← map_one (SlTwoModule.rep k sl2 N), ← HopfWitness.K_zero_eq_one]
    congr 2
  | succ n ih =>
    rw [pow_succ, ← ih, ← map_mul, HopfWitness.K_mul_K]
    congr 2

/-- A `finsum` over `ν : Unit → ℤ` of a family that vanishes in negative degree and from degree
`N` on is the sum over `range N`.
See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
theorem finsum_unit_eq_sum {M : Type*} [AddCommMonoid M] (G : ℤ → M) (g : ℕ → M)
    (hG : ∀ n : ℕ, G n = g n) (hneg : ∀ n : ℕ, G (Int.negSucc n) = 0)
    (hN : ∀ n, N ≤ n → g n = 0) :
    ∑ᶠ ν : Unit → ℤ, G (ν ()) = ∑ n ∈ Finset.range N, g n := by
  rw [show (∑ᶠ ν : Unit → ℤ, G (ν ())) = ∑ᶠ z, G z from
    finsum_comp_equiv (Equiv.funUnique Unit ℤ)]
  rw [finsum_eq_sum_of_support_subset G (s := (Finset.range N).map Nat.castEmbedding) ?_]
  · rw [Finset.sum_map]
    exact Finset.sum_congr rfl fun n _ => hG n
  · intro z hz
    rcases z with n | n
    · simp only [Finset.coe_map, Set.mem_image, Finset.mem_coe, Finset.mem_range]
      refine ⟨n, ?_, rfl⟩
      by_contra h
      exact hz (by rw [Int.ofNat_eq_natCast, hG]; exact hN n (not_lt.1 h))
    · exact absurd (hneg n) hz

/-- `ρ_N(F)^n = 0` for `n ≥ N`.
See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
theorem rep_F_pow_of_le {n : ℕ} (hn : N ≤ n) : SlTwoModule.rep k sl2 N (F ()) ^ n = 0 :=
  pow_eq_zero_of_le hn (SlTwoRMatrix.rep_F_pow sl2 N)

/-- `Θ_V = Σ_{n<N} (c_n ρ(F)^n) ⊗ ρ(E)^n` on `V_N ⊗ V_N` for Lusztig's `Θ`.

See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
theorem thetaAction_sl2 :
    QuasiRAction.thetaAction (SlTwoModule.rep k sl2 N) sl2QuasiR =
      ∑ n ∈ Finset.range N, TensorProduct.map
        (cc (k := k) n • SlTwoModule.rep k sl2 N (F ()) ^ n)
        (SlTwoModule.rep k sl2 N (E ()) ^ n) := by
  refine finsum_unit_eq_sum N (fun z => (Module.endTensorEndAlgHom.comp
    (Algebra.TensorProduct.map (SlTwoModule.rep k sl2 N) (SlTwoModule.rep k sl2 N)) :
      UqRoot k (Matrix.of sl2.pairing) ⊗[RatFunc k] UqRoot k (Matrix.of sl2.pairing) →ₐ[RatFunc k] Module.End (RatFunc k)
        ((Fin N → RatFunc k) ⊗[RatFunc k] (Fin N → RatFunc k))) (theta z)) _
    (fun n => ?_) (fun n => ?_) (fun n hn => ?_)
  · rw [SlTwoQuasiRModel.theta_ofNat, map_smul, QuasiRAction.pair_tmul, map_pow, map_pow,
      TensorProduct.map_smul_left]
  · show _ = (0 : Module.End (RatFunc k) _)
    rw [show theta (k := k) (Int.negSucc n) = 0 from rfl, map_zero]
  · rw [rep_F_pow_of_le N hn, smul_zero, TensorProduct.map_zero_left]

/-- `Θ̃₁₃ = Σ_{n<N} (c_n ρ(F)^n) ⊗ ρ(K_α)^n ⊗ ρ(E)^n` on `V_N ⊗ (V_N ⊗ V_N)`.

See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
theorem twistedTheta_sl2 :
    twistedTheta (SlTwoModule.rep k sl2 N) sl2QuasiR =
      ∑ n ∈ Finset.range N, TensorProduct.map
        (cc (k := k) n • SlTwoModule.rep k sl2 N (F ()) ^ n)
        (TensorProduct.map (SlTwoModule.rep k sl2 N (K ((1 : Matrix Unit Unit ℤ) ())) ^ n)
          (SlTwoModule.rep k sl2 N (E ()) ^ n)) := by
  refine finsum_unit_eq_sum N (fun z => twistPair (SlTwoModule.rep k sl2 N) (fun _ => z)
    (theta z)) _ (fun n => ?_) (fun n => ?_) (fun n hn => ?_)
  · rw [SlTwoQuasiRModel.theta_ofNat, map_smul, twistPair_tmul, map_pow, map_pow,
      rep_K_nat, TensorProduct.map_smul_left]
  · rw [show theta (k := k) (Int.negSucc n) = 0 from rfl, map_zero]
  · rw [rep_F_pow_of_le N hn, smul_zero, TensorProduct.map_zero_left]

/-- On `V_N ⊗ V_N`: `Y X = v² X Y` for `X = ρ(E) ⊗ 1`, `Y = ρ(K_α) ⊗ ρ(E)`, the two halves of
`Δ_V(E)`, in the form of the q-binomial formula `SlTwoYangBaxter.thetaCoeff_smul_add_pow` at
`x = v⁻¹`.

See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
theorem comulE_parts_comm :
    TensorProduct.map (SlTwoModule.rep k sl2 N (K ((1 : Matrix Unit Unit ℤ) ())))
        (SlTwoModule.rep k sl2 N (E ())) *
        TensorProduct.map (SlTwoModule.rep k sl2 N (E ())) 1 =
      (((RatFunc.X : RatFunc k)⁻¹) ^ 2)⁻¹ •
        (TensorProduct.map (SlTwoModule.rep k sl2 N (E ())) 1 *
          TensorProduct.map (SlTwoModule.rep k sl2 N (K ((1 : Matrix Unit Unit ℤ) ())))
            (SlTwoModule.rep k sl2 N (E ()))) := by
  rw [← TensorProduct.map_mul, ← TensorProduct.map_mul, SlTwoRMatrix.rep_K_mul_E, mul_one,
    one_mul, TensorProduct.map_smul_left, inv_pow, inv_inv]
  congr 1
  rw [show (2 * (1 : Matrix Unit Unit ℤ) () () : ℤ) = ((2 : ℕ) : ℤ) by simp,
    Units.val_zpow_eq_zpow_val, zpow_natCast, param_sl2_val]

end Assembly

end CablingYangBaxterSanity
