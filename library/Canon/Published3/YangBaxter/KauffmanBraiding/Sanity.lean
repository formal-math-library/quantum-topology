import Canon.Published3.YangBaxter.KauffmanBraiding
import Canon.Published3.YangBaxter.VectorOperator

/-!
# Tests for Kauffman braidings

* The flip of `V ⊗ V` with a symmetric form is a Kauffman braiding for `q = r = 1`.
* The Kauffman bracket: on a plane there is a Kauffman braiding for `r = -q ^ 3`, with the loop
  value `-q ^ 2 - q ^ (-2)`.
* On a line there is one for `r = 1` and every `q`, and the kink value is `1` or `-1`.
* The loop value, the two kinks, the cubic equation of the crossing, and the crossing on the cap.
-/

namespace Published3.KauffmanBraiding.Sanity

open TensorProduct

section Examples

variable {K : Type*} [Field K]

/-- The flip of the two factors, with a symmetric form, is a Kauffman braiding with the parameters
`q = r = 1`. -/
theorem exists_flip (n : ℕ) : ∃ D : KauffmanBraiding K (Fin n → K) 1 1,
    D.crossing = TensorProduct.comm K (Fin n → K) (Fin n → K) ∧
      ∀ x y, D.cap (x ⊗ₜ y) = ∑ i, x i * y (Fin.rev i) := by
  have h : ∀ r : Kˣ, vectorTwist 1 n 1 = r → ∃ D : KauffmanBraiding K (Fin n → K) 1 r,
      D.crossing = TensorProduct.comm K (Fin n → K) (Fin n → K) ∧
        ∀ x y, D.cap (x ⊗ₜ y) = ∑ i, x i * y (Fin.rev i) := by
    rintro _ rfl
    refine ⟨vectorKauffman 1 n 1 (Or.inl rfl), LinearEquiv.toLinearMap_injective
      (((Pi.basisFun K (Fin n)).tensorProduct (Pi.basisFun K (Fin n))).ext fun ⟨a, b⟩ => ?_),
      fun x y => ?_⟩
    · rw [Module.Basis.tensorProduct_apply, Pi.basisFun_apply, Pi.basisFun_apply]
      refine (vectorCrossing_single_of_sq one_ne_zero (Or.inl rfl) (one_pow 2) a b).trans ?_
      simp [flipSign]
    · refine (vectorCap_tmul (q := (1 : K)) x y).trans (Finset.sum_congr rfl fun i _ => ?_)
      simp [YangBaxter.vectorWeight]
  exact h 1 (by simp [vectorTwist, signUnit])

/-- The Kauffman bracket is a Kauffman braiding on a plane, with the kink value `-q ^ 3` and the
loop value `-q ^ 2 - q ^ (-2)`. -/
theorem exists_bracket (q : Kˣ) : ∃ D : KauffmanBraiding K (Fin 2 → K) q (-q ^ 3),
    D.cap D.cup = -(q : K) ^ 2 - ((q : K) ^ 2)⁻¹ := by
  have h : ∀ r : Kˣ, vectorTwist (-1) 2 q = r → ∃ D : KauffmanBraiding K (Fin 2 → K) q r,
      D.cap D.cup = -(q : K) ^ 2 - ((q : K) ^ 2)⁻¹ := by
    rintro _ rfl
    refine ⟨vectorKauffman (-1) 2 q (Or.inr even_two), ?_⟩
    change vectorCap (-1) 2 (q : K) (vectorCup (-1) 2 (q : K)) = _
    simp only [vectorCup, Fin.sum_univ_two, map_add, map_smul, vectorCap_single]
    simp [YangBaxter.vectorWeight, YangBaxter.vectorRho]
    rw [sub_eq_add_neg]
  refine h _ ?_
  ext
  simp [vectorTwist, signUnit]

/-- On the plane over `ℚ` the flip has the symmetric form `x₀ y₁ + x₁ y₀` as its cap. -/
theorem exists_flip_plane : ∃ D : KauffmanBraiding ℚ (Fin 2 → ℚ) 1 1,
    D.crossing = TensorProduct.comm ℚ (Fin 2 → ℚ) (Fin 2 → ℚ) ∧
      ∀ x y, D.cap (x ⊗ₜ y) = x 0 * y 1 + x 1 * y 0 := by
  obtain ⟨D, h1, h2⟩ := exists_flip (K := ℚ) 2
  exact ⟨D, h1, fun x y => by rw [h2, Fin.sum_univ_two]; rfl⟩

/-- The Kauffman bracket for `q = 2`: the kink value is `-8` and the loop value `-17/4`. -/
theorem exists_bracket_two : ∃ D : KauffmanBraiding ℚ (Fin 2 → ℚ) (Units.mk0 2 two_ne_zero)
    (Units.mk0 (-8) (by norm_num)), D.cap D.cup = -17 / 4 := by
  have h : ∀ r, -(Units.mk0 (2 : ℚ) two_ne_zero) ^ 3 = r →
      ∃ D : KauffmanBraiding ℚ (Fin 2 → ℚ) (Units.mk0 2 two_ne_zero) r, D.cap D.cup = -17 / 4 := by
    rintro _ rfl
    obtain ⟨D, hD⟩ := exists_bracket (Units.mk0 (2 : ℚ) two_ne_zero)
    exact ⟨D, by rw [hD, Units.val_mk0]; norm_num⟩
  refine h _ (Units.ext ?_)
  rw [Units.val_neg, Units.val_pow_eq_pow_val, Units.val_mk0, Units.val_mk0]
  norm_num

/-- On a line there is a Kauffman braiding with the kink value `1` for every `q`. -/
theorem nonempty_line (q : Kˣ) : Nonempty (KauffmanBraiding K (Fin 1 → K) q 1) := by
  have h : vectorTwist (K := K) 1 1 q = 1 := by simp [vectorTwist, signUnit]
  exact ⟨h ▸ vectorKauffman 1 1 q (Or.inl rfl)⟩

end Examples

section Values

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {q r : Kˣ}

/-- On a line the kink value is a sign. -/
theorem eq_one_or_eq_neg_one (D : KauffmanBraiding K V q r) (hV : Module.finrank K V = 1) :
    r = 1 ∨ r = -1 := by
  obtain ⟨v, hv, h⟩ := finrank_eq_one_iff'.1 hV
  have h1 : ∀ x : V ⊗[K] V, ∃ c : K, x = c • (v ⊗ₜ[K] v) := fun x => by
    induction x using TensorProduct.induction_on with
    | zero => exact ⟨0, (zero_smul K _).symm⟩
    | tmul x y =>
      obtain ⟨a, rfl⟩ := h x
      obtain ⟨b, rfl⟩ := h y
      exact ⟨a * b, by rw [tmul_smul, ← smul_tmul', smul_smul, mul_comm]⟩
    | add x y hx hy =>
      obtain ⟨a, rfl⟩ := hx
      obtain ⟨b, rfl⟩ := hy
      exact ⟨a + b, (add_smul a b _).symm⟩
  obtain ⟨c, hc⟩ := h1 D.cup
  have h2 := D.capRight_cup v
  rw [hc, ← smul_tmul', map_smul, capRight_tmul, smul_smul] at h2
  have h3 : c ≠ 0 ∧ D.cap (v ⊗ₜ v) ≠ 0 := by
    rw [← mul_ne_zero_iff]
    exact fun h4 => hv (by rw [← h2, h4, zero_smul])
  have h4 : D.crossing (v ⊗ₜ v) = (r : K)⁻¹ • (v ⊗ₜ v) := by
    have h5 := D.crossing_cup
    rw [hc, map_smul, smul_comm] at h5
    exact smul_right_injective _ h3.1 h5
  have h5 := D.cap_slide_apply v v v
  rw [(D.crossing.symm_apply_eq).2 (by rw [map_smul, h4, smul_smul, mul_inv_cancel₀ r.ne_zero,
      one_smul] : v ⊗ₜ[K] v = D.crossing ((r : K) • v ⊗ₜ[K] v)), h4, ← smul_tmul', map_smul,
    tmul_smul, map_smul, map_smul, TensorProduct.assoc_symm_tmul, capLeft_tmul, capRight_tmul] at h5
  have h6 : (r : K)⁻¹ = r := smul_left_injective K (smul_ne_zero h3.2 hv) h5
  rw [← Units.val_inv_eq_inv_val, Units.val_inj, inv_eq_iff_mul_eq_one] at h6
  rcases mul_self_eq_one_iff.1 (congrArg Units.val h6 : (r : K) * r = 1) with h7 | h7
  · exact Or.inl (Units.ext h7)
  · exact Or.inr (Units.ext h7)

/-- The value of a closed loop. -/
theorem cap_cup [Nontrivial V] (D : KauffmanBraiding K V q r) (hq : (q : K) ^ 2 ≠ 1) :
    D.cap D.cup = 1 + ((r : K) - (r : K)⁻¹) / ((q : K) - (q : K)⁻¹) := by
  have h0 : D.cup ≠ 0 := fun h => by
    obtain ⟨v, hv⟩ := exists_ne (0 : V)
    exact hv (by rw [← D.capRight_cup v, h, zero_tmul, map_zero])
  have hz : (q : K) - (q : K)⁻¹ ≠ 0 := fun h => hq (by
    rw [sub_eq_zero] at h
    nth_rewrite 1 [sq, h]
    exact inv_mul_cancel₀ q.ne_zero)
  have h1 := D.skein D.cup
  have h2 : ((r : K)⁻¹ - r - ((q : K) - (q : K)⁻¹) * (1 - D.cap D.cup)) • D.cup = 0 := by
    rw [D.crossing_cup, D.crossing_symm_cup] at h1
    rw [sub_smul, sub_smul _ (r : K), h1, mul_smul, sub_smul 1, one_smul, sub_self]
  have h3 := (smul_eq_zero.1 h2).resolve_right h0
  rw [← sub_eq_iff_eq_add', eq_div_iff hz]
  linear_combination h3

/-- The cap of a crossing is a kink. -/
theorem cap_crossing (D : KauffmanBraiding K V q r) (x : V ⊗[K] V) :
    D.cap (D.crossing x) = (r : K)⁻¹ * D.cap x :=
  D.cap_crossing x

/-- The eigenvalues of the crossing are `q`, `-q⁻¹` and `r⁻¹`. -/
theorem cubic (D : KauffmanBraiding K V q r) (x : V ⊗[K] V) :
    let A (c : K) (y : V ⊗[K] V) := D.crossing y - c • y
    A q (A (-(q : K)⁻¹) (A (r : K)⁻¹ x)) = 0 := by
  intro A
  have h1 : D.cap (A (r : K)⁻¹ x) = 0 := by
    rw [map_sub, D.cap_crossing, map_smul, smul_eq_mul, sub_self]
  have h2 := congrArg D.crossing (D.skein (A (r : K)⁻¹ x))
  rw [h1, zero_smul, sub_zero, map_sub, LinearEquiv.apply_symm_apply, map_smul] at h2
  generalize A (r : K)⁻¹ x = y at h2
  change D.crossing (D.crossing y - -(q : K)⁻¹ • y) - (q : K) • (D.crossing y - -(q : K)⁻¹ • y) = 0
  rw [map_sub, map_smul, eq_add_of_sub_eq h2, smul_sub, smul_smul, mul_neg,
    mul_inv_cancel₀ q.ne_zero]
  module

/-- A strand with a positive kink is `r` times the strand. -/
theorem kink (D : KauffmanBraiding K V q r) (v : V) :
    capRight D.cap (D.crossing.toLinearMap.rTensor V
      ((TensorProduct.assoc K V V V).symm (v ⊗ₜ D.cup))) = (r : K) • v := by
  have h := LinearMap.congr_fun D.cap_slide ((TensorProduct.assoc K V V V).symm (v ⊗ₜ D.cup))
  rw [LinearMap.comp_apply, LinearMap.comp_apply] at h
  rw [h, YangBaxter.lTensorAssoc, LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply, LinearMap.lTensor_tmul, LinearEquiv.coe_coe,
    D.crossing_symm_cup, tmul_smul, map_smul, map_smul, D.capLeft_cup]

/-- The crossing is the flip of the two factors only for `q ^ 2 = 1`, or on a line. -/
theorem crossing_ne_comm (D : KauffmanBraiding K V q r) (hq : (q : K) ^ 2 ≠ 1) (v w : V)
    (h : LinearIndependent K ![v, w]) : D.crossing ≠ TensorProduct.comm K V V := by
  intro hD
  have hz : (q : K) - (q : K)⁻¹ ≠ 0 := fun h => hq (by
    rw [sub_eq_zero] at h
    nth_rewrite 1 [sq, h]
    exact inv_mul_cancel₀ q.ne_zero)
  have h1 : ∀ x : V ⊗[K] V, x = D.cap x • D.cup := fun x => by
    have h2 := D.skein x
    rw [hD, TensorProduct.comm_symm, sub_self] at h2
    exact sub_eq_zero.1 ((smul_eq_zero.1 h2.symm).resolve_left hz)
  have hv : v ≠ 0 := h.ne_zero 0
  obtain ⟨f, hf⟩ : ∃ f : Module.Dual K V, f v ≠ 0 := by
    by_contra hc
    exact hv ((Module.forall_dual_apply_eq_zero_iff K v).1 fun f => not_not.1 fun h => hc ⟨f, h⟩)
  have h2 : ∀ x y : V, D.cap (v ⊗ₜ y) • x = D.cap (v ⊗ₜ x) • y := fun x y => by
    have h3 : D.cap (v ⊗ₜ y) • (v ⊗ₜ[K] x) = D.cap (v ⊗ₜ x) • (v ⊗ₜ[K] y) :=
      (congrArg _ (h1 (v ⊗ₜ x))).trans ((smul_comm _ _ _).trans (congrArg _ (h1 (v ⊗ₜ y)).symm))
    have h4 := congrArg ((TensorProduct.lid K V).toLinearMap ∘ₗ f.rTensor V) h3
    rw [map_smul, map_smul] at h4
    exact smul_right_injective V hf
      ((smul_comm (f v) _ x).trans (h4.trans (smul_comm _ (f v) y)))
  have h3 := LinearIndependent.pair_iff.1 h _ (-D.cap (v ⊗ₜ v))
    (by rw [h2 v w, neg_smul, add_neg_cancel])
  have h4 := congrArg ((TensorProduct.lid K V).toLinearMap ∘ₗ f.rTensor V) (h1 (v ⊗ₜ v))
  rw [neg_eq_zero.1 h3.2, zero_smul, map_zero] at h4
  exact (smul_ne_zero hf hv) h4

end Values

end Published3.KauffmanBraiding.Sanity
