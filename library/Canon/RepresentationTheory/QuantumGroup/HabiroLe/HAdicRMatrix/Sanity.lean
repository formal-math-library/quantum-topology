import Canon.RepresentationTheory.QuantumGroup.HabiroLe.HAdicRMatrix
import Canon.RepresentationTheory.QuantumGroup.HabiroLe.HAdicAlgebra.Sanity

noncomputable section

open PowerSeries TensorProduct
open RingQuot (mkAlgHom)
open QuantumGroup.HAdicAlgebraSanity

namespace QuantumGroup.HAdicRMatrixSanity

local notation "𝔥" => Ideal.span {(X : ℂ⟦X⟧)}

theorem mem_pow_smul_top_iff (n : ℕ) (x : ℂ⟦X⟧) :
    x ∈ (𝔥 ^ n • ⊤ : Submodule ℂ⟦X⟧ ℂ⟦X⟧) ↔ ∀ k < n, coeff k x = 0 := by
  rw [Ideal.smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow, Ideal.mem_span_singleton,
    X_pow_dvd_iff]

theorem mkQ_eq_iff (n : ℕ) (x y : ℂ⟦X⟧) :
    (𝔥 ^ n • ⊤ : Submodule ℂ⟦X⟧ ℂ⟦X⟧).mkQ x = (𝔥 ^ n • ⊤ : Submodule ℂ⟦X⟧ ℂ⟦X⟧).mkQ y ↔
      ∀ k < n, coeff k x = coeff k y := by
  rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq, mem_pow_smul_top_iff]
  simp only [map_sub, sub_eq_zero]

theorem balancedFactorial_one_eq {R : Type*} [CommRing R] (v : Rˣ) : balancedFactorial v 1 = 1 := by
  simp [balancedFactorial, balancedInt]

theorem balancedFactorial_two_eq {R : Type*} [CommRing R] (v : Rˣ) :
    balancedFactorial v 2 = (v : R) + ((v⁻¹ : Rˣ) : R) := by
  simp [balancedFactorial, balancedInt, Finset.prod_range_succ, Finset.sum_range_succ]

theorem two_ne_zero_Q (n : ℕ) : (2 : Q n) ≠ 0 := by
  intro h
  have h2 : algebraMap ℂ (Q n) 2 = algebraMap ℂ (Q n) 0 := by rw [map_ofNat, map_zero, h]
  exact two_ne_zero ((algebraMap ℂ (Q n)).injective h2)

/-- `K_i = e^{h d_i H_i}` is a unit of `U_h(g)`: at each level it is `1 + h z`, and the inverses
of the levels are compatible. -/
theorem isUnit_K {I : Type} (A : Matrix I I ℤ) (d : I → ℕ) (i : I) : IsUnit (Uh.K A d i) := by
  have hc : ∀ n, Uh.Level.map A d n ((Uh.K A d i).1 (n + 1)) = (Uh.K A d i).1 n :=
    (Uh.K A d i).2
  have hn : ∀ n, IsUnit ((Uh.K A d i).1 n) := by
    intro n
    cases n with
    | zero =>
      have h01 : (0 : Uh.Level A d 0) = 1 := by
        have := algebraMap_X_pow_eq_zero A d (n := 0) (m := 0) le_rfl
        rw [pow_zero, map_one] at this
        exact this.symm
      have : Subsingleton (Uh.Level A d 0) := subsingleton_of_zero_eq_one h01
      exact isUnit_of_subsingleton _
    | succ n =>
      have hK : (Uh.K A d i).1 (n + 1) = 1 + (X : ℂ⟦X⟧) • ∑ m ∈ Finset.range n,
          (C (((m + 1).factorial : ℂ)⁻¹) * X ^ m) • hdH A d i (n + 1) ^ (m + 1) := by
        show ∑ m ∈ Finset.range (n + 1),
          (C ((m.factorial : ℂ)⁻¹) * X ^ m) • hdH A d i (n + 1) ^ m = _
        rw [Finset.sum_range_succ', Finset.smul_sum]
        refine (add_comm _ _).trans ?_
        congr 1
        · simp
        · refine Finset.sum_congr rfl fun m _ => ?_
          rw [smul_smul]
          congr 1
          ring
      rw [hK]
      let _ : Ring (Uh.Level A d (n + 1)) := Algebra.semiringToRing ℂ⟦X⟧
      refine IsNilpotent.isUnit_one_add ⟨n + 1, ?_⟩
      rw [smul_pow, smul_X_pow_level_eq_zero A d le_rfl]
  let v : ∀ n, Uh.Level A d n := fun n => (((hn n).unit⁻¹ : (Uh.Level A d n)ˣ) : Uh.Level A d n)
  have hv : v ∈ Uh A d := by
    show ∀ n, Uh.Level.map A d n (v (n + 1)) = v n
    intro n
    symm
    apply Units.inv_eq_of_mul_eq_one_left
    rw [IsUnit.unit_spec, ← hc n, ← map_mul, (hn (n + 1)).val_inv_mul, map_one]
  refine ⟨⟨Uh.K A d i, ⟨v, hv⟩, ?_, ?_⟩, rfl⟩
  · apply Subtype.ext
    funext n
    exact (hn n).mul_val_inv
  · apply Subtype.ext
    funext n
    exact (hn n).val_inv_mul

/-- `h` in `ℂ[[h]]/h²`. -/
def xh : Q 1 := algebraMap ℂ⟦X⟧ (Q 1) X

theorem xh_sq : xh ^ 2 = 0 := by
  rw [xh, ← map_pow, Ideal.Quotient.algebraMap_eq]
  exact Ideal.Quotient.mk_singleton_self _

theorem rho_K : sl2UhRep 1 (Uh.K sl2 dOne ()) = 1 + (X : ℂ⟦X⟧) • hMat 1 := by
  have h : sl2UhRep 1 (Uh.K sl2 dOne ()) = sl2Rep 1 (∑ m ∈ Finset.range 2,
      (C ((m.factorial : ℂ)⁻¹) * X ^ m) • ((dOne () : ℂ⟦X⟧) •
        mkAlgHom ℂ⟦X⟧ (Uh.Rel sl2 dOne (1 + 1)) (FreeAlgebra.ι ℂ⟦X⟧ (Uh.Gen.H ()))) ^ m) := rfl
  rw [h, map_sum]
  simp only [map_smul, map_pow, sl2Rep_gen, Finset.sum_range_succ, Finset.sum_range_zero]
  simp [dOne, sl2Gen]

theorem rho_K_zero_zero : sl2UhRep 1 (Uh.K sl2 dOne ()) 0 0 = 1 + xh := by
  rw [rho_K]
  simp [hMat, xh]
  exact (Algebra.algebraMap_eq_smul_one (A := Q 1) X).symm

theorem rho_K_one_zero : sl2UhRep 1 (Uh.K sl2 dOne ()) 1 0 = 0 := by
  rw [rho_K]
  simp [hMat]

theorem rho_inverse_K_zero_zero :
    sl2UhRep 1 (Ring.inverse (Uh.K sl2 dOne ())) 0 0 = 1 - xh := by
  have h1 := congrFun (congrFun (congrArg (sl2UhRep 1)
    (Ring.inverse_mul_cancel _ (isUnit_K sl2 dOne ()))) 0) 0
  rw [map_mul, map_one, Matrix.mul_apply, Fin.sum_univ_two, rho_K_zero_zero, rho_K_one_zero,
    mul_zero, add_zero, Matrix.one_apply_eq] at h1
  linear_combination (1 - xh) * h1 + sl2UhRep 1 (Ring.inverse (Uh.K sl2 dOne ())) 0 0 * xh_sq

/-- The matrix-entry functional `x ⊗ y ↦ ρ(x)_{ab} ρ(y)_{ce}` on `U_h(sl₂)^{⊗2}`. -/
def entryPair (a b c e : Fin 2) : Uh sl2 dOne ⊗[ℂ⟦X⟧] Uh sl2 dOne →ₗ[ℂ⟦X⟧] Q 1 :=
  TensorProduct.lift ((LinearMap.mul ℂ⟦X⟧ (Q 1)).compl₁₂
    (Matrix.entryLinearMap ℂ⟦X⟧ (Q 1) a b ∘ₗ (sl2UhRep 1).toLinearMap)
    (Matrix.entryLinearMap ℂ⟦X⟧ (Q 1) c e ∘ₗ (sl2UhRep 1).toLinearMap))

theorem entryPair_tmul (a b c e : Fin 2) (x y : Uh sl2 dOne) :
    entryPair a b c e (x ⊗ₜ y) = sl2UhRep 1 x a b * sl2UhRep 1 y c e := by
  simp [entryPair]

/-- The Cartan matrix of `B₂` (`a_12 = -2`, `a_21 = -1`). -/
def cartanB2 : Matrix (Fin 2) (Fin 2) ℤ := !![2, -2; -1, 2]

/-- The symmetriser `d = (1, 2)` of `B₂`. -/
def dB2 : Fin 2 → ℕ := ![1, 2]

/-- The Cartan matrix of `sl₃`. -/
def cartanA2 : Matrix (Fin 2) (Fin 2) ℤ := !![2, -1; -1, 2]

/-- The symmetriser `d = 1` of `sl₃`. -/
def dA2 : Fin 2 → ℕ := fun _ => 1

/-- `∑ hᵐ = 1 + h + h² + ⋯` h-adically. -/
theorem isHAdicSum_geometric :
    IsHAdicSum (mk fun m => (X : ℂ⟦X⟧) ^ m) (AdicCompletion.of 𝔥 ℂ⟦X⟧ (mk fun _ => 1)) := by
  intro n
  refine ⟨n, fun M hM => ?_⟩
  rw [AdicCompletion.eval_of, mkQ_eq_iff]
  intro k hk
  simp only [coeff_mk, map_sum, coeff_X_pow]
  rw [Finset.sum_ite_eq, if_pos (Finset.mem_range.2 (by omega))]

/-- A series with the single term `1` in degree `1` sums to `1` (its terms need not lie in `hᵐ`). -/
theorem isHAdicSum_monomial_one :
    IsHAdicSum (monomial 1 (1 : ℂ⟦X⟧)) (AdicCompletion.of 𝔥 ℂ⟦X⟧ 1) := by
  intro n
  refine ⟨2, fun M hM => ?_⟩
  rw [AdicCompletion.eval_of]
  congr 1
  simp only [coeff_monomial]
  rw [Finset.sum_ite_eq', if_pos (Finset.mem_range.2 (by omega))]

/-- Non-instance: `1 + 1 + 1 + ⋯` has no h-adic sum. -/
theorem not_isHAdicSum_one (y : AdicCompletion 𝔥 ℂ⟦X⟧) :
    ¬ IsHAdicSum (mk fun _ => (1 : ℂ⟦X⟧)) y := by
  intro h
  obtain ⟨N, hN⟩ := h 1
  have h2 := (hN N le_rfl).symm.trans (hN (N + 1) (Nat.le_succ N))
  rw [mkQ_eq_iff] at h2
  have h3 := h2 0 Nat.one_pos
  simp only [Finset.sum_range_succ, coeff_mk, map_add] at h3
  simp at h3

section HAdicSum

variable {V : Type*} [Ring V] [Algebra ℂ⟦X⟧ V] {f g : PowerSeries V} {y z : AdicCompletion 𝔥 V}

/-- A series has at most one h-adic sum. -/
theorem isHAdicSum_unique (hy : IsHAdicSum f y) (hz : IsHAdicSum f z) : y = z := by
  refine AdicCompletion.ext fun {n} => ?_
  obtain ⟨N, hN⟩ := hy n
  obtain ⟨N', hN'⟩ := hz n
  exact (hN (max N N') (le_max_left _ _)).trans (hN' (max N N') (le_max_right _ _)).symm

/-- Sums add: `∑ (fₘ + gₘ) = ∑ fₘ + ∑ gₘ`. -/
theorem isHAdicSum_add (hy : IsHAdicSum f y) (hz : IsHAdicSum g z) :
    IsHAdicSum (f + g) (y + z) := by
  intro n
  obtain ⟨N, hN⟩ := hy n
  obtain ⟨N', hN'⟩ := hz n
  refine ⟨max N N', fun M hM => ?_⟩
  rw [map_add, hN M (le_trans (le_max_left _ _) hM), hN' M (le_trans (le_max_right _ _) hM),
    ← map_add, ← Finset.sum_add_distrib]
  simp only [map_add]

/-- Sums commute with scalars: `∑ r fₘ = r ∑ fₘ`. -/
theorem isHAdicSum_smul (r : ℂ⟦X⟧) (hy : IsHAdicSum f y) :
    IsHAdicSum (mk fun m => r • coeff m f) (r • y) := by
  intro n
  obtain ⟨N, hN⟩ := hy n
  refine ⟨N, fun M hM => ?_⟩
  rw [map_smul, hN M hM, ← map_smul, Finset.smul_sum]
  simp only [coeff_mk]

/-- A finite series sums to its ordinary sum. -/
theorem isHAdicSum_of_finite (N : ℕ) (h : ∀ m, N ≤ m → coeff m f = 0) :
    IsHAdicSum f (AdicCompletion.of 𝔥 V (∑ m ∈ Finset.range N, coeff m f)) := by
  intro n
  refine ⟨N, fun M hM => ?_⟩
  rw [AdicCompletion.eval_of]
  congr 1
  exact Finset.sum_subset (Finset.range_mono hM) fun m _ hm => h m (by simpa using hm)

/-- A series with `fₘ ∈ hᵐ V` converges. -/
theorem exists_isHAdicSum (h : ∀ m, coeff m f ∈ (𝔥 ^ m • ⊤ : Submodule ℂ⟦X⟧ V)) :
    ∃ y : AdicCompletion 𝔥 V, IsHAdicSum f y := by
  have hmk : ∀ n M, n ≤ M → (𝔥 ^ n • ⊤ : Submodule ℂ⟦X⟧ V).mkQ (∑ m ∈ Finset.range M, coeff m f) =
      (𝔥 ^ n • ⊤ : Submodule ℂ⟦X⟧ V).mkQ (∑ m ∈ Finset.range n, coeff m f) := by
    intro n M hM
    rw [← Finset.sum_range_add_sum_Ico _ hM, map_add, add_eq_left, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero]
    exact Submodule.sum_mem _ fun m hm =>
      Submodule.smul_mono_left (Ideal.pow_le_pow_right (Finset.mem_Ico.1 hm).1) (h m)
  refine ⟨⟨fun n => (𝔥 ^ n • ⊤ : Submodule ℂ⟦X⟧ V).mkQ (∑ m ∈ Finset.range n, coeff m f),
    fun {m n} hmn => ?_⟩, fun n => ⟨n, fun M hM => (hmk n M hM).symm⟩⟩
  simp only [AdicCompletion.transitionMap, Submodule.mkQ_apply]
  exact hmk m n hmn

end HAdicSum

/-- `x^{(0)} = 1`. -/
theorem qDividedPower_zero {V : Type*} [Ring V] [Algebra ℂ⟦X⟧ V] (c : ℕ) (x : V) :
    qDividedPower c x 0 = 1 := by
  simp [qDividedPower, balancedFactorial]

/-- `x^{(1)} = x`. -/
theorem qDividedPower_one {V : Type*} [Ring V] [Algebra ℂ⟦X⟧ V] (c : ℕ) (x : V) :
    qDividedPower c x 1 = x := by
  rw [qDividedPower, balancedFactorial_one_eq, inv_one, one_smul, pow_one]

/-- `x^{(2)} = x² / (q_c + q_c⁻¹)`, the balanced `[2]_{q_c}! = q_c + q_c⁻¹`. -/
theorem qDividedPower_two {V : Type*} [Ring V] [Algebra ℂ⟦X⟧ V] (c : ℕ) (x : V) :
    qDividedPower c x 2 = ((qPow c : ℂ⟦X⟧) + ((qPow c)⁻¹ : ℂ⟦X⟧ˣ))⁻¹ • x ^ 2 := by
  rw [qDividedPower, balancedFactorial_two_eq]

/-- `⟨v₊ ⊗ v₊, Δ(E) (v₊ ⊗ v₋)⟩ = 1 - h`: the second summand is `K⁻¹ ⊗ E`. -/
theorem comulGen_E_entry : entryPair 0 0 0 1 (Uh.comulGen sl2 dOne (.E ())) = 1 - xh := by
  rw [Uh.comulGen, map_add, entryPair_tmul, entryPair_tmul, rho_inverse_K_zero_zero, map_one,
    sl2UhRep_E]
  simp [eMat]

/-- `⟨v₋ ⊗ v₊, Δ(F) (v₊ ⊗ v₊)⟩ = 1 + h`: the first summand is `F ⊗ K`. -/
theorem comulGen_F_entry : entryPair 1 0 0 0 (Uh.comulGen sl2 dOne (.F ())) = 1 + xh := by
  rw [Uh.comulGen, map_add, entryPair_tmul, entryPair_tmul, rho_K_zero_zero, map_one, sl2UhRep_F]
  simp [fMat]

/-- Degenerate case: with no simple roots there are no laws. -/
theorem isLyubashenkoHopf_of_isEmpty (A : Matrix Empty Empty ℤ) (d : Empty → ℕ)
    (𝓗 : TopologicalHopfAlgebra ℂ (Uh A d)) : Uh.IsLyubashenkoHopf A d 𝓗 :=
  fun i => i.elim

/-- The law on `E_i` reads `Δ E_i = E_i ⊗ 1 + K_i⁻¹ ⊗ E_i`, not its opposite. -/
theorem IsLyubashenkoHopf.comul_E {I : Type} {A : Matrix I I ℤ} {d : I → ℕ}
    {𝓗 : TopologicalHopfAlgebra ℂ (Uh A d)} (h : Uh.IsLyubashenkoHopf A d 𝓗) (i : I) :
    𝓗.comul (Uh.E A d i) = AdicCompletion.of 𝔥 _
      (Uh.E A d i ⊗ₜ 1 + Ring.inverse (Uh.K A d i) ⊗ₜ Uh.E A d i) :=
  (h i).2.1

/-- Non-instance: on `sl₂` the law excludes the primitive coproduct `Δ E = E ⊗ 1 + 1 ⊗ E`. At level
`2`, `⟨v₊ ⊗ v₊, Δ(E) (v₊ ⊗ v₋)⟩` is `1 - h` under the law and `1` for the primitive one. -/
theorem IsLyubashenkoHopf.comul_E_ne_primitive (𝓗 : TopologicalHopfAlgebra ℂ (Uh sl2 dOne))
    (h : Uh.IsLyubashenkoHopf sl2 dOne 𝓗) :
    𝓗.comul (Uh.E sl2 dOne ()) ≠
      AdicCompletion.of 𝔥 _ (Uh.E sl2 dOne () ⊗ₜ 1 + 1 ⊗ₜ Uh.E sl2 dOne ()) := by
  intro heq
  rw [(h ()).2.1] at heq
  have h2 := congrArg (AdicCompletion.eval 𝔥 _ 2) heq
  rw [AdicCompletion.eval_of, AdicCompletion.eval_of, Submodule.mkQ_apply, Submodule.mkQ_apply,
    Submodule.Quotient.eq] at h2
  have hker : (𝔥 ^ 2 • ⊤ : Submodule ℂ⟦X⟧ (Uh sl2 dOne ⊗[ℂ⟦X⟧] Uh sl2 dOne)) ≤
      LinearMap.ker (entryPair 0 0 0 1) := by
    rw [Submodule.smul_le]
    intro r hr y _
    rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hr
    obtain ⟨s, rfl⟩ := hr
    rw [LinearMap.mem_ker, map_smul, mul_smul]
    obtain ⟨z, hz⟩ := Ideal.Quotient.mk_surjective (s • (entryPair 0 0 0 1) y)
    rw [← hz, ← Ideal.Quotient.mk_eq_mk, ← Submodule.Quotient.mk_smul, smul_eq_mul,
      Ideal.Quotient.mk_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)
  have hprim : entryPair 0 0 0 1 (Uh.E sl2 dOne () ⊗ₜ 1 + 1 ⊗ₜ Uh.E sl2 dOne ()) = 1 := by
    rw [map_add, entryPair_tmul, entryPair_tmul, map_one, sl2UhRep_E]
    simp [eMat]
  have h3 := hker h2
  rw [LinearMap.mem_ker, map_sub, comulGen_E_entry, hprim, sub_sub_cancel_left,
    neg_eq_zero] at h3
  exact algebraMap_X_pow_ne_zero (n := 1) (m := 1) le_rfl (by rw [pow_one]; exact h3)

/-- On `sl₂`, `κ = 1/2` (the printed coefficient `(d a)⁻¹/2` is `1/4`). -/
theorem cartanCoefficient_sl2 : Uh.cartanCoefficient sl2 dOne () () = 1 / 2 := by
  have hinv : (sl2.map (Int.cast : ℤ → ℂ))⁻¹ = Matrix.of fun _ _ => (1 / 2 : ℂ) := by
    apply Matrix.inv_eq_left_inv
    ext a b
    simp [Matrix.mul_apply, sl2]
  rw [Uh.cartanCoefficient, hinv]
  simp [Matrix.mul_apply, dOne]

/-- On `B₂`, `κ = !![1, 1; 1, 2]` (symmetric). -/
theorem cartanCoefficient_B2 : Uh.cartanCoefficient cartanB2 dB2 = !![1, 1; 1, 2] := by
  have hinv : (cartanB2.map (Int.cast : ℤ → ℂ))⁻¹ = !![1, 1; 1 / 2, 1] := by
    apply Matrix.inv_eq_left_inv
    ext a b
    fin_cases a <;> fin_cases b <;> simp [Matrix.mul_apply, Fin.sum_univ_two, cartanB2] <;> norm_num
  rw [Uh.cartanCoefficient, hinv]
  ext a b
  fin_cases a <;> fin_cases b <;> simp [Matrix.mul_apply, Fin.sum_univ_two, dB2]

/-- Agreement with `Matrix.diagonal`: on `B₂`, `κ A = diag(d)` (Proposition 4.1.2). -/
theorem cartanCoefficient_mul_B2 :
    Uh.cartanCoefficient cartanB2 dB2 * cartanB2.map (Int.cast : ℤ → ℂ) =
      Matrix.diagonal fun i => (dB2 i : ℂ) := by
  rw [cartanCoefficient_B2]
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, cartanB2, dB2, Matrix.diagonal] <;> norm_num

/-- On `sl₂` the degree-`1` term of `R̊` is `(h/2) H ⊗ H`. -/
theorem coeff_one_cartanSeries_sl2 :
    coeff 1 (Uh.cartanSeries sl2 dOne) =
      (C ((2 : ℂ)⁻¹) * X) • (Uh.H sl2 dOne () ⊗ₜ Uh.H sl2 dOne ()) := by
  rw [Uh.cartanSeries, coeff_mk, Fintype.sum_unique, Fintype.sum_unique, cartanCoefficient_sl2,
    pow_one, pow_one, smul_smul]
  congr 1
  simp only [Nat.factorial_one, Nat.cast_one, inv_one, map_one, one_mul, one_div]
  ring

/-- On `sl₂` the degree-`2` term of `R̊` is `(h²/8) (H ⊗ H)²` (`1/2!` times `(1/2)²`). -/
theorem coeff_two_cartanSeries_sl2 :
    coeff 2 (Uh.cartanSeries sl2 dOne) =
      (C ((8 : ℂ)⁻¹) * X ^ 2) • (Uh.H sl2 dOne () ⊗ₜ Uh.H sl2 dOne ()) ^ 2 := by
  rw [Uh.cartanSeries, coeff_mk, Fintype.sum_unique, Fintype.sum_unique, cartanCoefficient_sl2,
    smul_pow, smul_smul]
  congr 1
  rw [← map_pow, mul_right_comm, ← map_mul]
  congr 2
  simp [Nat.factorial]
  norm_num

/-- `qDividedPower` on `ℂ[[h]]` at `x = 1`: `1^{(2)} = 1/(q + q⁻¹)`; the unbalanced factorial
`(2)_q! = 1 + q` gives `1/(1 + q)`. -/
theorem qDividedPower_one_two :
    qDividedPower 1 (1 : ℂ⟦X⟧) 2 = ((qPow 1 : ℂ⟦X⟧) + (((qPow 1)⁻¹ : ℂ⟦X⟧ˣ) : ℂ⟦X⟧))⁻¹ := by
  rw [qDividedPower_two, one_pow, smul_eq_mul, mul_one]

/-- `(K_i ⊗ 1) Δ(E_i) = K_i E_i ⊗ 1 + 1 ⊗ E_i`: the second leg of `Δ E_i` is `K_i⁻¹`, not `K_i`
(which gives `K_i² ⊗ E_i`) or `1`. -/
theorem K_tmul_one_mul_comulGen_E {I : Type} (A : Matrix I I ℤ) (d : I → ℕ) (i : I) :
    (Uh.K A d i ⊗ₜ[ℂ⟦X⟧] (1 : Uh A d)) * Uh.comulGen A d (.E i) =
      (Uh.K A d i * Uh.E A d i) ⊗ₜ 1 + 1 ⊗ₜ Uh.E A d i := by
  rw [Uh.comulGen, mul_add, Algebra.TensorProduct.tmul_mul_tmul,
    Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul,
    Ring.mul_inverse_cancel _ (isUnit_K A d i)]

/-- `cartanCoefficient_sl2` with `sl₂` written out: `κ = 1/2`. -/
theorem cartanCoefficient_two :
    Uh.cartanCoefficient (Matrix.of fun _ _ => (2 : ℤ) : Matrix Unit Unit ℤ) (fun _ => 1) () () =
      1 / 2 :=
  cartanCoefficient_sl2

/-- `coeff_two_cartanSeries_sl2` with `sl₂` written out: the degree-`2` term is
`(h²/8) (H ⊗ H)²`. -/
theorem coeff_two_cartanSeries_two :
    coeff 2 (Uh.cartanSeries (Matrix.of fun _ _ => (2 : ℤ) : Matrix Unit Unit ℤ) fun _ => 1) =
      (C ((8 : ℂ)⁻¹) * X ^ 2) •
        (Uh.H (Matrix.of fun _ _ => (2 : ℤ) : Matrix Unit Unit ℤ) (fun _ => 1) () ⊗ₜ
          Uh.H (Matrix.of fun _ _ => (2 : ℤ) : Matrix Unit Unit ℤ) (fun _ => 1) ()) ^ 2 :=
  coeff_two_cartanSeries_sl2

theorem sinhQuotient_zero : sinhQuotient 0 = C (Polynomial.X : Polynomial ℂ) := by
  have h1 : (mk fun m => if Even m then ((0 : ℕ) : ℂ) ^ m / ((m + 1).factorial : ℂ) else 0 :
      ℂ⟦X⟧) = 1 := by
    ext m; rcases m with _ | m <;> simp [coeff_one]
  rw [sinhQuotient, h1, inv_one, map_one, mul_one]
  ext m : 1; rcases m with _ | m <;> simp [coeff_C]

theorem sum_sinhQuotient_zero {S : Type*} [Ring S] [Algebra ℂ⟦X⟧ S] [Algebra ℂ S] (n : ℕ)
    (y : S) : ∑ m ∈ Finset.range (n + 1),
      (X ^ m : ℂ⟦X⟧) • Polynomial.aeval y (coeff m (sinhQuotient 0)) = y := by
  rw [sinhQuotient_zero, Finset.sum_range_succ']
  simp [coeff_C]

theorem balancedBinomial_zero_zero (v : ℂ⟦X⟧ˣ) : balancedBinomial v 0 0 = 1 := by
  rw [balancedBinomial]
  simp
  rfl

/-- `A = !![2, 1; 0, 2]`: `a_12 = 1`, so the Serre relation gives `E_2 = 0`. -/
abbrev cartanUp : Matrix (Fin 2) (Fin 2) ℤ := !![2, 1; 0, 2]

/-- The symmetriser `d = 0` (`q_i = 1`, `K_i = 1`). -/
abbrev dZero : Fin 2 → ℕ := fun _ => 0

theorem subsingleton_level_zero : Subsingleton (Uh.Level cartanUp dZero 0) := by
  have h0 := RingQuot.mkAlgHom_rel ℂ⟦X⟧ (Uh.Rel.hPow (A := cartanUp) (d := dZero) (n := 0))
  rw [pow_zero, one_smul, map_one, map_zero] at h0
  exact subsingleton_of_zero_eq_one h0.symm

theorem levelUp_E_one (n : ℕ) :
    mkAlgHom ℂ⟦X⟧ (Uh.Rel cartanUp dZero n) (FreeAlgebra.ι ℂ⟦X⟧ (Uh.Gen.E 1)) = 0 := by
  have := RingQuot.mkAlgHom_rel ℂ⟦X⟧ (Uh.Rel.serre_E (A := cartanUp) (d := dZero) (n := n) 0 1
    (by decide))
  simpa [serreSum, balancedBinomial_zero_zero] using this

theorem levelUp_F_one (n : ℕ) :
    mkAlgHom ℂ⟦X⟧ (Uh.Rel cartanUp dZero n) (FreeAlgebra.ι ℂ⟦X⟧ (Uh.Gen.F 1)) = 0 := by
  have := RingQuot.mkAlgHom_rel ℂ⟦X⟧ (Uh.Rel.serre_F (A := cartanUp) (d := dZero) (n := n) 0 1
    (by decide))
  simpa [serreSum, balancedBinomial_zero_zero] using this

theorem levelUp_H_one (n : ℕ) :
    mkAlgHom ℂ⟦X⟧ (Uh.Rel cartanUp dZero n) (FreeAlgebra.ι ℂ⟦X⟧ (Uh.Gen.H 1)) = 0 := by
  rcases n with _ | n
  · exact subsingleton_level_zero.elim _ _
  have := RingQuot.mkAlgHom_rel ℂ⟦X⟧ (Uh.Rel.E_F (A := cartanUp) (d := dZero) (n := n + 1) 1)
  rw [sum_sinhQuotient_zero, map_sub, map_mul, map_mul, levelUp_E_one, levelUp_F_one] at this
  simpa using this.symm

/-- The generator images of the involution `H_1 ↦ -H_1`, `E_1 ↦ -F_1`, `F_1 ↦ -E_1` fixing the
second node. -/
def genInvUp : Uh.Gen (Fin 2) → FreeAlgebra ℂ⟦X⟧ (Uh.Gen (Fin 2))
  | .H i => if i = 0 then (-1 : ℂ⟦X⟧) • FreeAlgebra.ι ℂ⟦X⟧ (.H 0)
      else FreeAlgebra.ι ℂ⟦X⟧ (.H i)
  | .E i => if i = 0 then (-1 : ℂ⟦X⟧) • FreeAlgebra.ι ℂ⟦X⟧ (.F 0)
      else FreeAlgebra.ι ℂ⟦X⟧ (.E i)
  | .F i => if i = 0 then (-1 : ℂ⟦X⟧) • FreeAlgebra.ι ℂ⟦X⟧ (.E 0)
      else FreeAlgebra.ι ℂ⟦X⟧ (.F i)

theorem levelInvUp_rel_EF (n : ℕ) (i : Fin 2) :
    (mkAlgHom ℂ⟦X⟧ (Uh.Rel cartanUp dZero n)).comp (FreeAlgebra.lift ℂ⟦X⟧ genInvUp)
        (FreeAlgebra.ι ℂ⟦X⟧ (Uh.Gen.E i) * FreeAlgebra.ι ℂ⟦X⟧ (Uh.Gen.F i) -
          FreeAlgebra.ι ℂ⟦X⟧ (Uh.Gen.F i) * FreeAlgebra.ι ℂ⟦X⟧ (Uh.Gen.E i)) =
      (mkAlgHom ℂ⟦X⟧ (Uh.Rel cartanUp dZero n)).comp (FreeAlgebra.lift ℂ⟦X⟧ genInvUp)
        (∑ m ∈ Finset.range n, (X ^ m : ℂ⟦X⟧) •
          Polynomial.aeval (FreeAlgebra.ι ℂ⟦X⟧ (Uh.Gen.H i))
            (coeff m (sinhQuotient (dZero i)))) := by
  rcases n with _ | n
  · exact subsingleton_level_zero.elim _ _
  have := RingQuot.mkAlgHom_rel ℂ⟦X⟧
    (Uh.Rel.E_F (A := cartanUp) (d := dZero) (n := n + 1) 0)
  simp only [sum_sinhQuotient_zero] at this ⊢
  fin_cases i <;> simp [AlgHom.comp_apply, map_sub, map_mul, map_smul, FreeAlgebra.lift_ι_apply,
    genInvUp, smul_mul_assoc, mul_smul_comm, smul_smul, levelUp_H_one,
    levelUp_E_one, levelUp_F_one]
  rw [← this, ← map_mul, ← map_mul, ← map_sub, ← map_smul]
  congr 1
  exact (neg_sub _ _).symm.trans (neg_one_smul ℂ⟦X⟧ _).symm

theorem levelInvUp_rel (n : ℕ) ⦃x y : FreeAlgebra ℂ⟦X⟧ (Uh.Gen (Fin 2))⦄
    (h : Uh.Rel cartanUp dZero n x y) :
    (mkAlgHom ℂ⟦X⟧ (Uh.Rel cartanUp dZero n)).comp (FreeAlgebra.lift ℂ⟦X⟧ genInvUp) x =
      (mkAlgHom ℂ⟦X⟧ (Uh.Rel cartanUp dZero n)).comp (FreeAlgebra.lift ℂ⟦X⟧ genInvUp) y := by
  have hE1 := levelUp_E_one n
  have hF1 := levelUp_F_one n
  have hH1 := levelUp_H_one n
  cases h with
  | hPow =>
    rw [AlgHom.comp_apply, AlgHom.comp_apply, map_smul, map_one, map_smul, map_one, map_zero,
      map_zero, ← map_one (mkAlgHom ℂ⟦X⟧ (Uh.Rel cartanUp dZero n)), ← map_smul]
    exact (RingQuot.mkAlgHom_rel ℂ⟦X⟧
      (Uh.Rel.hPow (A := cartanUp) (d := dZero) (n := n))).trans (map_zero _)
  | H_H i j => fin_cases i <;> fin_cases j <;> simp [genInvUp, hH1]
  | H_E i j =>
    fin_cases i <;> fin_cases j <;>
      simp [AlgHom.comp_apply, map_sub, map_mul, map_smul, FreeAlgebra.lift_ι_apply,
        genInvUp, smul_mul_assoc, mul_smul_comm, smul_smul, hH1, hE1]
    have := RingQuot.mkAlgHom_rel ℂ⟦X⟧ (Uh.Rel.H_F (A := cartanUp) (d := dZero) (n := n) 0 0)
    simp at this
    rw [this]
  | H_F i j =>
    fin_cases i <;> fin_cases j <;>
      simp [AlgHom.comp_apply, map_sub, map_mul, map_smul, FreeAlgebra.lift_ι_apply,
        genInvUp, smul_mul_assoc, mul_smul_comm, smul_smul, hH1, hF1]
    have := RingQuot.mkAlgHom_rel ℂ⟦X⟧ (Uh.Rel.H_E (A := cartanUp) (d := dZero) (n := n) 0 0)
    simp at this
    rw [this]
  | E_F i => exact levelInvUp_rel_EF n i
  | E_F_ne i j h =>
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl h | simp [genInvUp, hE1, hF1]
  | serre_E i j h =>
    fin_cases i <;> fin_cases j <;>
      first | exact absurd rfl h | simp [genInvUp, serreSum, Finset.sum_range_succ, hE1]
  | serre_F i j h =>
    fin_cases i <;> fin_cases j <;>
      first | exact absurd rfl h | simp [genInvUp, serreSum, Finset.sum_range_succ, hF1]

/-- The involution at level `n`. -/
def levelInvUp (n : ℕ) : Uh.Level cartanUp dZero n →ₐ[ℂ⟦X⟧] Uh.Level cartanUp dZero n :=
  RingQuot.liftAlgHom ℂ⟦X⟧
    ⟨(mkAlgHom ℂ⟦X⟧ _).comp (FreeAlgebra.lift ℂ⟦X⟧ genInvUp), levelInvUp_rel n⟩

theorem levelInvUp_mk (n : ℕ) (g : Uh.Gen (Fin 2)) :
    levelInvUp n (mkAlgHom ℂ⟦X⟧ _ (FreeAlgebra.ι ℂ⟦X⟧ g)) =
      mkAlgHom ℂ⟦X⟧ _ (genInvUp g) := by
  simp [levelInvUp, RingQuot.liftAlgHom_mkAlgHom_apply]

theorem levelInvUp_invol (n : ℕ) : (levelInvUp n).comp (levelInvUp n) = AlgHom.id _ _ := by
  apply RingQuot.ringQuot_ext'
  apply FreeAlgebra.hom_ext
  funext g
  cases g with
  | H i => fin_cases i <;> simp [levelInvUp_mk, genInvUp, smul_smul]
  | E i => fin_cases i <;> simp [levelInvUp_mk, genInvUp, smul_smul]
  | F i => fin_cases i <;> simp [levelInvUp_mk, genInvUp, smul_smul]

theorem levelInvUp_map (n : ℕ) :
    (Uh.Level.map cartanUp dZero n).comp (levelInvUp (n + 1)) =
      (levelInvUp n).comp (Uh.Level.map cartanUp dZero n) := by
  apply RingQuot.ringQuot_ext'
  apply FreeAlgebra.hom_ext
  funext g
  cases g with
  | H i =>
    fin_cases i <;>
      simp [levelInvUp_mk, genInvUp, Uh.Level.map, RingQuot.liftAlgHom_mkAlgHom_apply]
  | E i =>
    fin_cases i <;>
      simp [levelInvUp_mk, genInvUp, Uh.Level.map, RingQuot.liftAlgHom_mkAlgHom_apply]
  | F i =>
    fin_cases i <;>
      simp [levelInvUp_mk, genInvUp, Uh.Level.map, RingQuot.liftAlgHom_mkAlgHom_apply]

/-- The involution on `U_h`, level by level. -/
def invUp : Uh cartanUp dZero →ₐ[ℂ⟦X⟧] Uh cartanUp dZero :=
  AlgHom.codRestrict ((AlgHom.pi fun n =>
    (levelInvUp n).comp (Pi.evalAlgHom ℂ⟦X⟧ (fun k => Uh.Level cartanUp dZero k) n)).comp
      (Uh cartanUp dZero).val) _ fun x n => by
    have h := congrArg (fun f => f (x.1 (n + 1))) (levelInvUp_map n)
    simp only [AlgHom.comp_apply] at h
    show Uh.Level.map cartanUp dZero n (levelInvUp (n + 1) (x.1 (n + 1))) =
      levelInvUp n (x.1 n)
    rw [h, x.2 n]

theorem invUp_invol : invUp.comp invUp = AlgHom.id _ _ :=
  AlgHom.ext fun x => Subtype.ext <| funext fun n =>
    congrArg (fun f => f (x.1 n)) (levelInvUp_invol n)

/-- The involution as an automorphism. -/
def autUp : Uh cartanUp dZero ≃ₐ[ℂ⟦X⟧] Uh cartanUp dZero :=
  AlgEquiv.ofAlgHom invUp invUp invUp_invol invUp_invol

theorem uhUp_one_eq_zero :
    Uh.H cartanUp dZero 1 = 0 ∧ Uh.E cartanUp dZero 1 = 0 ∧ Uh.F cartanUp dZero 1 = 0 :=
  ⟨Subtype.ext (funext levelUp_H_one), Subtype.ext (funext levelUp_E_one),
    Subtype.ext (funext levelUp_F_one)⟩

theorem uhUp_K_zero : Uh.K cartanUp dZero 0 = 1 := by
  apply Subtype.ext
  funext n
  rcases n with _ | n
  · exact subsingleton_level_zero.elim _ _
  show ∑ m ∈ Finset.range (n + 1), (C ((m.factorial : ℂ)⁻¹) * X ^ m) • _ = 1
  rw [Finset.sum_range_succ']
  simp

theorem autUp_gen :
    autUp (Uh.H cartanUp dZero 0) = (-1 : ℂ⟦X⟧) • Uh.H cartanUp dZero 0 ∧
      autUp (Uh.E cartanUp dZero 0) = (-1 : ℂ⟦X⟧) • Uh.F cartanUp dZero 0 ∧
      autUp (Uh.F cartanUp dZero 0) = (-1 : ℂ⟦X⟧) • Uh.E cartanUp dZero 0 := by
  refine ⟨Subtype.ext (funext fun n => ?_), Subtype.ext (funext fun n => ?_),
    Subtype.ext (funext fun n => ?_)⟩ <;>
  · show levelInvUp n (mkAlgHom ℂ⟦X⟧ _ (FreeAlgebra.ι ℂ⟦X⟧ _)) =
      (-1 : ℂ⟦X⟧) • mkAlgHom ℂ⟦X⟧ _ _
    simp [levelInvUp_mk, genInvUp]

/-- `[H_i, E_j] = a_ij E_j` in `U_h(g)`, read level by level off the defining relation. -/
theorem H_mul_sub_E_mul {I : Type} (A : Matrix I I ℤ) (d : I → ℕ) (i j : I) :
    Uh.H A d i * Uh.E A d j - Uh.E A d j * Uh.H A d i = (A i j : ℂ⟦X⟧) • Uh.E A d j := by
  rw [sub_eq_iff_eq_add]
  apply Subtype.ext
  funext n
  have h := RingQuot.mkAlgHom_rel ℂ⟦X⟧ (Uh.Rel.H_E (A := A) (d := d) (n := n) i j)
  rw [map_sub, map_mul, map_mul, map_smul] at h
  show mkAlgHom ℂ⟦X⟧ _ (FreeAlgebra.ι ℂ⟦X⟧ (Uh.Gen.H i)) *
      mkAlgHom ℂ⟦X⟧ _ (FreeAlgebra.ι ℂ⟦X⟧ (Uh.Gen.E j)) =
    (A i j : ℂ⟦X⟧) • mkAlgHom ℂ⟦X⟧ _ (FreeAlgebra.ι ℂ⟦X⟧ (Uh.Gen.E j)) +
      mkAlgHom ℂ⟦X⟧ _ (FreeAlgebra.ι ℂ⟦X⟧ (Uh.Gen.E j)) *
        mkAlgHom ℂ⟦X⟧ _ (FreeAlgebra.ι ℂ⟦X⟧ (Uh.Gen.H i))
  rw [← h, sub_add_cancel]

/-- `[c H_i, E_j] = c a_ij E_j` in `U_h(g)` for a scalar `c`. -/
theorem smul_H_mul_sub_E_mul {I : Type} (A : Matrix I I ℤ) (d : I → ℕ) (c : ℂ⟦X⟧) (i j : I) :
    (c • Uh.H A d i) * Uh.E A d j - Uh.E A d j * (c • Uh.H A d i) =
      (c * (A i j : ℂ⟦X⟧)) • Uh.E A d j := by
  rw [sub_eq_iff_eq_add]
  apply Subtype.ext
  funext n
  have h := RingQuot.mkAlgHom_rel ℂ⟦X⟧ (Uh.Rel.H_E (A := A) (d := d) (n := n) i j)
  rw [map_sub, map_mul, map_mul, map_smul] at h
  show (c • mkAlgHom ℂ⟦X⟧ _ (FreeAlgebra.ι ℂ⟦X⟧ (Uh.Gen.H i))) *
      mkAlgHom ℂ⟦X⟧ _ (FreeAlgebra.ι ℂ⟦X⟧ (Uh.Gen.E j)) =
    (c * (A i j : ℂ⟦X⟧)) • mkAlgHom ℂ⟦X⟧ _ (FreeAlgebra.ι ℂ⟦X⟧ (Uh.Gen.E j)) +
      mkAlgHom ℂ⟦X⟧ _ (FreeAlgebra.ι ℂ⟦X⟧ (Uh.Gen.E j)) *
        (c • mkAlgHom ℂ⟦X⟧ _ (FreeAlgebra.ι ℂ⟦X⟧ (Uh.Gen.H i)))
  rw [smul_mul_assoc, mul_smul_comm, mul_smul, ← h, ← smul_add, sub_add_cancel]

/-- A sign on both legs cancels in `x^{(m)} ⊗ y^{(m)}`: `(-x)^{(m)} ⊗ (-y)^{(m)}` is
`x^{(m)} ⊗ y^{(m)}`. -/
theorem qDividedPower_neg_tmul_neg {I : Type} (A : Matrix I I ℤ) (d : I → ℕ) (c m : ℕ)
    (x y : Uh A d) :
    qDividedPower c (-x) m ⊗ₜ[ℂ⟦X⟧] qDividedPower c (-y) m =
      qDividedPower c x m ⊗ₜ qDividedPower c y m := by
  rcases Nat.even_or_odd m with hm | hm
  · simp only [qDividedPower, hm.neg_pow]
  · simp only [qDividedPower, hm.neg_pow, smul_neg, TensorProduct.neg_tmul, TensorProduct.tmul_neg,
      neg_neg]

/-- `κ A = diag(d)` for every invertible `A` and every `d`: the coefficient solves the equation of
the law `R̊ (1 ⊗ E_i) R̊⁻¹ = K_i ⊗ E_i` (read by `[Ω, 1 ⊗ E_k]`; `E_k ⊗ 1` reads `Aᵀ κ`). -/
theorem cartanCoefficient_mul {I : Type} (A : Matrix I I ℤ) (d : I → ℕ) [Fintype I]
    [DecidableEq I] (hA : IsUnit (A.map (Int.cast : ℤ → ℂ)).det) :
    Uh.cartanCoefficient A d * A.map (Int.cast : ℤ → ℂ) = Matrix.diagonal fun i => (d i : ℂ) := by
  rw [Uh.cartanCoefficient, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hA, Matrix.mul_one]

/-- `Aᵀ κ = diag(d)` when `d` symmetrises `A` (`d_i a_ij = d_j a_ji`); this is the form the
commutator `[∑ κ_ij H_i ⊗ H_j, E_k ⊗ 1]` reads. -/
theorem transpose_mul_cartanCoefficient {I : Type} (A : Matrix I I ℤ) (d : I → ℕ) [Fintype I]
    [DecidableEq I] (hA : IsUnit (A.map (Int.cast : ℤ → ℂ)).det)
    (hd : ∀ i j, (d i : ℤ) * A i j = d j * A j i) :
    (A.map (Int.cast : ℤ → ℂ)).transpose * Uh.cartanCoefficient A d =
      Matrix.diagonal fun i => (d i : ℂ) := by
  have hDA : (A.map (Int.cast : ℤ → ℂ)).transpose * Matrix.diagonal (fun i => (d i : ℂ)) =
      Matrix.diagonal (fun i => (d i : ℂ)) * A.map (Int.cast : ℤ → ℂ) := by
    ext k j
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.transpose_apply, Matrix.map_apply,
      Matrix.map_apply]
    have h := congrArg (Int.cast : ℤ → ℂ) (hd j k)
    push_cast at h
    linear_combination h
  rw [Uh.cartanCoefficient, ← Matrix.mul_assoc, hDA, Matrix.mul_assoc,
    Matrix.mul_nonsing_inv _ hA, Matrix.mul_one]

/-- `κ` is symmetric when `d` symmetrises `A`. -/
theorem cartanCoefficient_transpose {I : Type} (A : Matrix I I ℤ) (d : I → ℕ) [Fintype I]
    [DecidableEq I] (hA : IsUnit (A.map (Int.cast : ℤ → ℂ)).det)
    (hd : ∀ i j, (d i : ℤ) * A i j = d j * A j i) :
    (Uh.cartanCoefficient A d).transpose = Uh.cartanCoefficient A d := by
  have hT := transpose_mul_cartanCoefficient A d hA hd
  have hAt : IsUnit (A.map (Int.cast : ℤ → ℂ)).transpose.det := by rwa [Matrix.det_transpose]
  calc (Uh.cartanCoefficient A d).transpose =
        ((A.map (Int.cast : ℤ → ℂ)).transpose)⁻¹ * Matrix.diagonal fun i => (d i : ℂ) := by
        rw [Uh.cartanCoefficient, Matrix.transpose_mul, Matrix.diagonal_transpose,
          Matrix.transpose_nonsing_inv]
    _ = ((A.map (Int.cast : ℤ → ℂ)).transpose)⁻¹ *
        ((A.map (Int.cast : ℤ → ℂ)).transpose * Uh.cartanCoefficient A d) := by rw [hT]
    _ = Uh.cartanCoefficient A d := by
        rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hAt, Matrix.one_mul]

/-- On `B₂` with `d = (1, 1)` (not a symmetriser) `κ = A⁻¹ = !![1, 1; 1/2, 1]` is not
symmetric. -/
theorem cartanCoefficient_B2_dOne :
    Uh.cartanCoefficient cartanB2 (fun _ => 1) = !![1, 1; 1 / 2, 1] := by
  have hinv : (cartanB2.map (Int.cast : ℤ → ℂ))⁻¹ = !![1, 1; 1 / 2, 1] := by
    apply Matrix.inv_eq_left_inv
    ext a b
    fin_cases a <;> fin_cases b <;> simp [Matrix.mul_apply, Fin.sum_univ_two, cartanB2] <;> norm_num
  rw [Uh.cartanCoefficient, hinv]
  ext a b
  fin_cases a <;> fin_cases b <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- On `B₂` with `d = (1, 1)`, `Aᵀ κ = !![3/2, 1; -1, 0]` is not diagonal: the symmetriser
hypothesis of `transpose_mul_cartanCoefficient` cannot be dropped. -/
theorem transpose_mul_cartanCoefficient_B2_dOne :
    (cartanB2.map (Int.cast : ℤ → ℂ)).transpose *
        Uh.cartanCoefficient cartanB2 (fun _ => 1) =
      !![3 / 2, 1; -1, 0] := by
  rw [cartanCoefficient_B2_dOne]
  ext a b
  fin_cases a <;> fin_cases b <;> simp [Matrix.mul_apply, Fin.sum_univ_two, cartanB2] <;> norm_num

/-- The degree-`1` term of `R̊` is `h Ω`, `Ω = ∑ κ_ij H_i ⊗ H_j`. -/
theorem coeff_one_cartanSeries {I : Type} (A : Matrix I I ℤ) (d : I → ℕ) [Fintype I]
    [DecidableEq I] :
    coeff 1 (Uh.cartanSeries A d) = (X : ℂ⟦X⟧) •
      ∑ i, ∑ j, C (Uh.cartanCoefficient A d i j) • (Uh.H A d i ⊗ₜ[ℂ⟦X⟧] Uh.H A d j) := by
  rw [Uh.cartanSeries, coeff_mk, pow_one]
  simp only [Nat.factorial_one, Nat.cast_one, inv_one, map_one, one_mul, pow_one]

/-- Proposition 4.1.2 at order `h`: `[Ω, E_k ⊗ 1] = E_k ⊗ d_k H_k` for `Ω = ∑ κ_ij H_i ⊗ H_j`,
the degree-`1` part of `R̊ (E_k ⊗ 1) R̊⁻¹ = E_k ⊗ K_k` (`K_k = e^{h d_k H_k}`). -/
theorem cartan_commutator_E {I : Type} (A : Matrix I I ℤ) (d : I → ℕ) [Fintype I]
    [DecidableEq I] (hA : IsUnit (A.map (Int.cast : ℤ → ℂ)).det)
    (hd : ∀ i j, (d i : ℤ) * A i j = d j * A j i) (k : I) :
    (∑ i, ∑ j, C (Uh.cartanCoefficient A d i j) • (Uh.H A d i ⊗ₜ[ℂ⟦X⟧] Uh.H A d j)) *
        (Uh.E A d k ⊗ₜ 1) -
      (Uh.E A d k ⊗ₜ 1) *
        (∑ i, ∑ j, C (Uh.cartanCoefficient A d i j) • (Uh.H A d i ⊗ₜ[ℂ⟦X⟧] Uh.H A d j)) =
      Uh.E A d k ⊗ₜ ((d k : ℂ⟦X⟧) • Uh.H A d k) := by
  have hT := transpose_mul_cartanCoefficient A d hA hd
  have hcoef : ∀ j, ∑ i, C (Uh.cartanCoefficient A d i j) * (A i k : ℂ⟦X⟧) =
      if k = j then (d k : ℂ⟦X⟧) else 0 := by
    intro j
    have h := congrFun (congrFun hT k) j
    rw [Matrix.mul_apply, Matrix.diagonal_apply] at h
    simp only [Matrix.transpose_apply, Matrix.map_apply] at h
    calc ∑ i, C (Uh.cartanCoefficient A d i j) * (A i k : ℂ⟦X⟧) =
          C (∑ i, (A i k : ℂ) * Uh.cartanCoefficient A d i j) := by
          rw [map_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [map_mul, map_intCast, mul_comm]
      _ = _ := by
          rw [h]
          split_ifs <;> simp
  have step : ∀ i j,
      C (Uh.cartanCoefficient A d i j) • (Uh.H A d i ⊗ₜ[ℂ⟦X⟧] Uh.H A d j) * (Uh.E A d k ⊗ₜ 1) -
        (Uh.E A d k ⊗ₜ 1) * (C (Uh.cartanCoefficient A d i j) • (Uh.H A d i ⊗ₜ[ℂ⟦X⟧] Uh.H A d j)) =
      Uh.E A d k ⊗ₜ ((C (Uh.cartanCoefficient A d i j) * (A i k : ℂ⟦X⟧)) • Uh.H A d j) := by
    intro i j
    generalize C (Uh.cartanCoefficient A d i j) = c
    rw [TensorProduct.smul_tmul', Algebra.TensorProduct.tmul_mul_tmul,
      Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul, ← TensorProduct.sub_tmul,
      smul_H_mul_sub_E_mul, TensorProduct.smul_tmul]
  calc _ = ∑ i, ∑ j,
        (C (Uh.cartanCoefficient A d i j) • (Uh.H A d i ⊗ₜ[ℂ⟦X⟧] Uh.H A d j) * (Uh.E A d k ⊗ₜ 1) -
          (Uh.E A d k ⊗ₜ 1) *
            (C (Uh.cartanCoefficient A d i j) • (Uh.H A d i ⊗ₜ[ℂ⟦X⟧] Uh.H A d j))) := by
        simp only [Finset.sum_mul, Finset.mul_sum, Finset.sum_sub_distrib]
    _ = ∑ i, ∑ j,
        Uh.E A d k ⊗ₜ ((C (Uh.cartanCoefficient A d i j) * (A i k : ℂ⟦X⟧)) • Uh.H A d j) :=
        Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => step i j
    _ = Uh.E A d k ⊗ₜ[ℂ⟦X⟧]
        ∑ j, (∑ i, C (Uh.cartanCoefficient A d i j) * (A i k : ℂ⟦X⟧)) • Uh.H A d j := by
        rw [Finset.sum_comm]
        simp only [Finset.sum_smul, TensorProduct.tmul_sum]
    _ = _ := by
        simp only [hcoef, ite_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, if_true]

end QuantumGroup.HAdicRMatrixSanity
