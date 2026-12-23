import Canon.RepresentationTheory.QuantumGroup.RootOfUnity.Basic

noncomputable section

open TensorProduct QuantumGroup QuantumGroup.DrinfeldJimbo

namespace RootOfUnitySanity

/-- `[[1, 2]]_v = [2]_v = v + v⁻¹` (balanced normalisation, not `1 + v²`).
Catalogue: rt-def-gaussian-binomial-coefficient. -/
theorem balancedBinomial_two_one {R : Type*} [CommRing R] (v : Rˣ) :
    balancedBinomial v 2 1 = (v : R) + ↑v⁻¹ := by
  have h : qBinomial (v ^ 2) 2 1 = 1 + (v : R) ^ 2 := by
    show qBinomialNat (v ^ 2) 2 1 = _
    simp [qBinomialNat]
  have e : v ^ (-(((1 : ℕ) : ℤ) * ((2 : ℤ) - ((1 : ℕ) : ℤ)))) = v⁻¹ := by norm_num
  have hv : (↑v⁻¹ : R) * ↑v = 1 := by simp
  show ((v ^ (-(((1 : ℕ) : ℤ) * ((2 : ℤ) - ((1 : ℕ) : ℤ)))) : Rˣ) : R) *
    qBinomial (v ^ 2) 2 1 = _
  rw [h, e]
  linear_combination (↑v : R) * hv

/-- At a root of unity the Gaussian binomial vanishes outside AJS's range: if `v²` is a primitive
cube root of unity (`1 + v² + v⁴ = 0`) then `[[1, 3]]_v = [3]_v = 0`.
Catalogue: rt-def-gaussian-binomial-coefficient. -/
theorem balancedBinomial_three_one_eq_zero {R : Type*} [CommRing R] (v : Rˣ)
    (h : 1 + (v : R) ^ 2 + (v : R) ^ 4 = 0) : balancedBinomial v 3 1 = 0 := by
  have h3 : qBinomial (v ^ 2) 3 1 = 0 := by
    show qBinomialNat (v ^ 2) 3 1 = 0
    simp [qBinomialNat]
    linear_combination h
  show ((v ^ (-(((1 : ℕ) : ℤ) * ((3 : ℤ) - ((1 : ℕ) : ℤ)))) : Rˣ) : R) *
    qBinomial (v ^ 2) 3 1 = 0
  rw [h3, mul_zero]

/-- The divided power `x^{(1)} = x / [1]! = x`.
Catalogue: rt-def-gaussian-binomial-coefficient. -/
theorem balancedDividedPower_one {K B : Type*} [Field K] [Ring B] [Algebra K B] (v : Kˣ) (d : ℤ)
    (x : B) : balancedDividedPower v d x 1 = x := by
  simp [balancedDividedPower, balancedFactorial, balancedInt]

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (A P C : Matrix ι ι ℤ)

/-- `X + X⁻¹ ≠ 0` in `ℚ(v)`.
Catalogue: rt-def-quantized-enveloping-algebra-root-unity. -/
theorem X_add_inv_ne_zero : (RatFunc.X : RatFunc ℚ) + RatFunc.X⁻¹ ≠ 0 := by
  intro h
  have h2 : algebraMap (Polynomial ℚ) (RatFunc ℚ) (Polynomial.X ^ 2 + 1) = 0 := by
    rw [map_add, map_pow, RatFunc.algebraMap_X, map_one]
    calc (RatFunc.X : RatFunc ℚ) ^ 2 + 1 = RatFunc.X * (RatFunc.X + RatFunc.X⁻¹) := by
          rw [mul_add, mul_inv_cancel₀ RatFunc.X_ne_zero]; ring
      _ = 0 := by rw [h, mul_zero]
  have h4 : (Polynomial.X ^ 2 + 1 : Polynomial ℚ) = 0 :=
    IsFractionRing.injective (Polynomial ℚ) (RatFunc ℚ) (by rw [h2, map_zero])
  have h5 := congrArg (Polynomial.eval 0) h4
  simp at h5

/-- `X - X⁻¹ ≠ 0` in `ℚ(v)`.
Catalogue: rt-def-de-concini-kac-quantum-algebra-root-unity. -/
theorem X_sub_inv_ne_zero : (RatFunc.X : RatFunc ℚ) - RatFunc.X⁻¹ ≠ 0 := by
  intro h
  have h2 : algebraMap (Polynomial ℚ) (RatFunc ℚ) (Polynomial.X ^ 2 - 1) = 0 := by
    rw [map_sub, map_pow, RatFunc.algebraMap_X, map_one]
    calc (RatFunc.X : RatFunc ℚ) ^ 2 - 1 = RatFunc.X * (RatFunc.X - RatFunc.X⁻¹) := by
          rw [mul_sub, mul_inv_cancel₀ RatFunc.X_ne_zero]; ring
      _ = 0 := by rw [h, mul_zero]
  have h4 : (Polynomial.X ^ 2 - 1 : Polynomial ℚ) = 0 :=
    IsFractionRing.injective (Polynomial ℚ) (RatFunc ℚ) (by rw [h2, map_zero])
  have h5 := congrArg (Polynomial.eval 0) h4
  simp at h5

/-- `v ∈ U_𝒜^DK`.
Catalogue: rt-def-de-concini-kac-quantum-algebra-root-unity. -/
theorem v_mem_deConciniKacIntegralForm :
    algebraMap (RatFunc ℚ) (DrinfeldJimbo ℚ A P C) (ratParam ℚ : RatFunc ℚ) ∈
      deConciniKacIntegralForm A P C :=
  Subring.subset_closure (Or.inl (Or.inl (Or.inl (Or.inl (Set.mem_insert _ _)))))

/-- `v⁻¹ ∈ U_𝒜^DK`.
Catalogue: rt-def-de-concini-kac-quantum-algebra-root-unity. -/
theorem v_inv_mem_deConciniKacIntegralForm :
    algebraMap (RatFunc ℚ) (DrinfeldJimbo ℚ A P C) (((ratParam ℚ)⁻¹ : (RatFunc ℚ)ˣ) : RatFunc ℚ) ∈
      deConciniKacIntegralForm A P C :=
  Subring.subset_closure
    (Or.inl (Or.inl (Or.inl (Or.inl (Set.mem_insert_of_mem _ (Set.mem_singleton _))))))

/-- `E_i ∈ U_𝒜^DK`.
Catalogue: rt-def-de-concini-kac-quantum-algebra-root-unity. -/
theorem E_mem_deConciniKacIntegralForm (i : ι) :
    (E i : DrinfeldJimbo ℚ A P C) ∈ deConciniKacIntegralForm A P C :=
  Subring.subset_closure (Or.inl (Or.inl (Or.inl (Or.inr ⟨i, rfl⟩))))

/-- `F_i ∈ U_𝒜^DK` (the form is not just the Borel part).
Catalogue: rt-def-de-concini-kac-quantum-algebra-root-unity. -/
theorem F_mem_deConciniKacIntegralForm (i : ι) :
    (F i : DrinfeldJimbo ℚ A P C) ∈ deConciniKacIntegralForm A P C :=
  Subring.subset_closure (Or.inl (Or.inl (Or.inr ⟨i, rfl⟩)))

/-- `K_{α_i} ∈ U_𝒜^DK`.
Catalogue: rt-def-de-concini-kac-quantum-algebra-root-unity. -/
theorem K_mem_deConciniKacIntegralForm (i : ι) :
    (K (C i) : DrinfeldJimbo ℚ A P C) ∈ deConciniKacIntegralForm A P C :=
  Subring.subset_closure (Or.inl (Or.inr ⟨i, rfl⟩))

/-- `K_{α_i}⁻¹ ∈ U_𝒜^DK`.
Catalogue: rt-def-de-concini-kac-quantum-algebra-root-unity. -/
theorem K_neg_mem_deConciniKacIntegralForm (i : ι) :
    (K (-C i) : DrinfeldJimbo ℚ A P C) ∈ deConciniKacIntegralForm A P C :=
  Subring.subset_closure (Or.inr ⟨i, rfl⟩)

/-- `K_0 = 1` in `U_q`.
Catalogue: rt-def-l-center-quantum-group-root-unity. -/
theorem K_zero_eq_one : (K 0 : DrinfeldJimbo ℚ A P C) = 1 := by
  rw [← map_one (RingQuot.mkAlgHom (RatFunc ℚ) (DrinfeldJimbo.Rel ℚ A P C))]
  exact RingQuot.mkAlgHom_rel _ DrinfeldJimbo.Rel.K_zero

variable {A P C}

/-- `K_μ K_ν = K_{μ + ν}` in `U_q`.
Catalogue: rt-def-l-center-quantum-group-root-unity. -/
theorem K_mul_K (μ ν : ι → ℤ) : (K μ * K ν : DrinfeldJimbo ℚ A P C) = K (μ + ν) := by
  have h := RingQuot.mkAlgHom_rel (RatFunc ℚ) (Rel.K_add (k := ℚ) (A := A) (P := P) (C := C) μ ν)
  rw [map_mul] at h
  exact h

/-- `K_{n μ} = K_μ^n` in `U_q`.
Catalogue: rt-def-l-center-quantum-group-root-unity. -/
theorem K_nsmul (μ : ι → ℤ) (n : ℕ) : (K (n • μ) : DrinfeldJimbo ℚ A P C) = K μ ^ n := by
  induction n with
  | zero => rw [zero_smul, pow_zero, K_zero_eq_one]
  | succ n ih => rw [succ_nsmul, pow_succ, ← ih, K_mul_K]

/-- `ZMod 9` is not a domain: `3 * 3 = 0`. -/
theorem not_isDomain_zmod_nine (h : IsDomain (ZMod 9)) : False := by
  have h33 : (3 : ZMod 9) * 3 = 0 := by decide
  rcases mul_eq_zero.mp h33 with h3 | h3 <;> exact absurd h3 (by decide)

/-- `ZMod 11` is a domain (checked by cases). -/
theorem isDomain_zmod_eleven : IsDomain (ZMod 11) := by
  have : NoZeroDivisors (ZMod 11) := ⟨fun {a b} h => by revert a b h; decide⟩
  have : Fact (1 < 11) := ⟨by norm_num⟩
  exact NoZeroDivisors.to_isDomain _

/-- `ZMod 7` is a domain (checked by cases). -/
theorem isDomain_zmod_seven : IsDomain (ZMod 7) := by
  have : NoZeroDivisors (ZMod 7) := ⟨fun {a b} h => by revert a b h; decide⟩
  have : Fact (1 < 7) := ⟨by norm_num⟩
  exact NoZeroDivisors.to_isDomain _

end RootOfUnitySanity
