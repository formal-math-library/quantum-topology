import Canon.RingTheory.Coalgebra.DividedPower
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Order.Filter.Cofinite
import Mathlib.RingTheory.DividedPowers.RatAlgebra

open Polynomial TensorProduct

namespace DividedPowerSanity

/-- In a `ℚ`-algebra, any divided power structure on an ideal containing `x` with `x² = 0`
has `γₙ(x) = xⁿ/n! = 0` for `n ≥ 2`. -/
theorem dpow_eq_zero_of_sq_eq_zero {A : Type*} [CommRing A] [Algebra ℚ A] {I : Ideal A}
    (hI : DividedPowers I) {x : A} (hx : x ∈ I) (hx2 : x ^ 2 = 0) {n : ℕ} (hn : 2 ≤ n) :
    hI.dpow n x = 0 := by
  rw [DividedPowers.RatAlgebra.dpow_eq_inv_fact_smul _ hI hx, pow_eq_zero_of_le hn hx2, smul_zero]

open scoped Classical in
/-- `Γ_ℚ(ℚ) → ℚ[X]`, `m^(n) ↦ (mX)ⁿ/n!`, from the divided powers of `ℚ[X]`. -/
noncomputable def toPoly : DividedPowerAlgebra ℚ ℚ →ₐ[ℚ] ℚ[X] :=
  DividedPowerAlgebra.lift (DividedPowers.RatAlgebra.dividedPowers (⊤ : Ideal ℚ[X]))
    (LinearMap.toSpanSingleton ℚ ℚ[X] X) (fun _ => Submodule.mem_top)

/-- `toPoly (m^(n)) = (n!)⁻¹ (mX)ⁿ`. -/
theorem toPoly_dp (n : ℕ) (m : ℚ) :
    toPoly (DividedPowerAlgebra.dp ℚ n m) = ((n.factorial : ℚ)⁻¹) • (m • X) ^ n := by
  rw [toPoly, DividedPowerAlgebra.lift_apply_dp,
    DividedPowers.RatAlgebra.dpow_eq_inv_fact_smul _ _ Submodule.mem_top, Ring.inverse_eq_inv',
    LinearMap.toSpanSingleton_apply]

/-- `Γ_ℚ[α] ≅ ℚ[α]` as `ℚ`-algebras (`α_n = αⁿ/n!`). -/
theorem gamma_rat_equiv_polynomial : Nonempty (DividedPowerAlgebra ℚ ℚ ≃ₐ[ℚ] ℚ[X]) := by
  refine ⟨AlgEquiv.ofAlgHom toPoly (aeval (DividedPowerAlgebra.dp ℚ 1 (1 : ℚ))) ?_ ?_⟩
  · apply Polynomial.algHom_ext
    simp only [AlgHom.coe_comp, Function.comp_apply, aeval_X, toPoly_dp, Nat.factorial_one,
      Nat.cast_one, inv_one, one_smul, pow_one, AlgHom.coe_id, id_eq]
  · apply DividedPowerAlgebra.algHom_ext
    intro n m
    have hf : ((n.factorial : ℚ)) ≠ 0 := Nat.cast_ne_zero.2 n.factorial_ne_zero
    have hdp : DividedPowerAlgebra.dp ℚ n m = m ^ n • DividedPowerAlgebra.dp ℚ n (1 : ℚ) := by
      rw [← DividedPowerAlgebra.dp_smul, smul_eq_mul, mul_one]
    rw [AlgHom.comp_apply, toPoly_dp, map_smul, map_pow, map_smul, aeval_X, smul_pow,
      ← DividedPowerAlgebra.natFactorial_mul_dp_eq, ← nsmul_eq_mul,
      ← Nat.cast_smul_eq_nsmul ℚ, smul_comm (m ^ n), smul_smul, inv_mul_cancel₀ hf, one_smul,
      AlgHom.id_apply, hdp]

/-- The divided power `m^(n)` has weight `n`. -/
theorem dp_mem_grade {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M] (n : ℕ)
    (m : M) : DividedPowerAlgebra.dp R n m ∈ DividedPowerAlgebra.grade R M n :=
  Submodule.subset_span ⟨{(n, m)}, by simp only [Multiset.map_singleton, Multiset.sum_singleton],
    by simp only [Multiset.map_singleton, Multiset.prod_singleton]⟩

/-- Weights add: `Γ_k · Γ_l ⊆ Γ_{k+l}`. -/
theorem grade_mul_le {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M] (k l : ℕ) :
    DividedPowerAlgebra.grade R M k * DividedPowerAlgebra.grade R M l ≤
      DividedPowerAlgebra.grade R M (k + l) := by
  unfold DividedPowerAlgebra.grade
  rw [Submodule.span_mul_span]
  apply Submodule.span_mono
  rintro _ ⟨_, ⟨s, hs, rfl⟩, _, ⟨t, ht, rfl⟩, rfl⟩
  exact ⟨s + t, by simp only [Multiset.map_add, Multiset.sum_add, hs, ht],
    by simp only [Multiset.map_add, Multiset.prod_add]⟩

/-- Non-instance: `α = 1^(1)` in `Γ_ℚ(ℚ)` does not have weight `0` (the weight-`0` part is
`ℚ·1`). -/
theorem dp_one_not_mem_grade_zero :
    DividedPowerAlgebra.dp ℚ 1 (1 : ℚ) ∉ DividedPowerAlgebra.grade ℚ ℚ 0 := by
  intro h
  have h0 : DividedPowerAlgebra.grade ℚ ℚ 0 ≤ Submodule.span ℚ {1} := by
    apply Submodule.span_le.2
    rintro _ ⟨s, hs, rfl⟩
    have hz : ∀ p ∈ s, p.1 = 0 := fun p hp =>
      Multiset.sum_eq_zero_iff.1 hs p.1 (Multiset.mem_map_of_mem _ hp)
    rw [Multiset.prod_eq_one]
    · exact Submodule.subset_span rfl
    · intro x hx
      obtain ⟨p, hp, rfl⟩ := Multiset.mem_map.1 hx
      rw [hz p hp]
      exact DividedPowerAlgebra.dp_zero
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 (h0 h)
  have hX := congrArg toPoly hc
  rw [map_smul, map_one, toPoly_dp, Polynomial.smul_eq_C_mul, mul_one] at hX
  simp only [Nat.factorial_one, Nat.cast_one, inv_one, one_smul, pow_one] at hX
  exact Polynomial.X_ne_C c hX.symm

/-- `toPoly` sends a product of weight `k` to a multiple of `Xᵏ`. -/
theorem toPoly_prod (s : Multiset (ℕ × ℚ)) :
    ∃ c : ℚ, toPoly (s.map fun p => DividedPowerAlgebra.dp ℚ p.1 p.2).prod =
      C c * X ^ (s.map Prod.fst).sum := by
  induction s using Multiset.induction_on with
  | empty => exact ⟨1, by simp only [Multiset.map_zero, Multiset.prod_zero, map_one,
      Multiset.sum_zero, pow_zero, mul_one]⟩
  | cons p s ih =>
    obtain ⟨c, hc⟩ := ih
    refine ⟨(p.1.factorial : ℚ)⁻¹ * p.2 ^ p.1 * c, ?_⟩
    simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.sum_cons, map_mul, hc,
      toPoly_dp, Polynomial.smul_eq_C_mul, mul_pow, pow_add, C_pow]
    ring

/-- Non-instance: `1 = 1^(0)` in `Γ_ℚ(ℚ)` does not have weight `1`. Weights are summed, not
counted: `1` is a product of one factor, but of weight `0`. -/
theorem one_not_mem_grade_one :
    (1 : DividedPowerAlgebra ℚ ℚ) ∉ DividedPowerAlgebra.grade ℚ ℚ 1 := by
  intro h
  let L : DividedPowerAlgebra ℚ ℚ →ₗ[ℚ] ℚ := ((aeval (0 : ℚ)).comp toPoly).toLinearMap
  have hle : DividedPowerAlgebra.grade ℚ ℚ 1 ≤ LinearMap.ker L := by
    unfold DividedPowerAlgebra.grade
    rw [Submodule.span_le]
    rintro _ ⟨s, hs, rfl⟩
    obtain ⟨c, hc⟩ := toPoly_prod s
    rw [SetLike.mem_coe, LinearMap.mem_ker, AlgHom.toLinearMap_apply, AlgHom.comp_apply, hc, hs,
      pow_one, map_mul, aeval_X, mul_zero]
  have h0 := hle h
  rw [LinearMap.mem_ker, AlgHom.toLinearMap_apply, map_one] at h0
  exact one_ne_zero h0

section Shuffle

variable {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]

/-- Concatenation of pure tensors, `(⊗ a) ⊗ (⊗ b) ↦ ⊗ (a ++ b)`. -/
theorem mulEquiv_tprod {n m : ℕ} (a : Fin n → M) (b : Fin m → M) :
    TensorPower.mulEquiv (PiTensorProduct.tprod R a ⊗ₜ[R] PiTensorProduct.tprod R b) =
      PiTensorProduct.tprod R (Fin.append a b) :=
  (TensorPower.gMul_def _ _).symm.trans (TensorPower.tprod_mul_tprod R a b)

/-- Bidegree `(1, 1)`: `x·y = x ⊗ y + y ⊗ x`, both shuffles of one letter past one letter. -/
theorem shuffleMul_one_one (x y : M) :
    TensorPower.shuffleMul R M 1 1 (PiTensorProduct.tprod R ![x]) (PiTensorProduct.tprod R ![y]) =
      PiTensorProduct.tprod R ![x, y] + PiTensorProduct.tprod R ![y, x] := by
  have hS : TensorPower.shuffles 1 1 = {1, Equiv.swap 0 1} := by decide
  have e1 : (fun i => Fin.append ![x] ![y] ((1 : Equiv.Perm (Fin (1 + 1))).symm i)) = ![x, y] := by
    funext i; fin_cases i <;> rfl
  have e2 : (fun i => Fin.append ![x] ![y] ((Equiv.swap (0 : Fin (1 + 1)) 1).symm i)) =
      ![y, x] := by
    funext i; fin_cases i <;> rfl
  rw [TensorPower.shuffleMul, LinearMap.compr₂_apply, TensorProduct.mk_apply, hS,
    Finset.sum_pair (by decide), LinearMap.add_apply]
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, mulEquiv_tprod,
    PiTensorProduct.reindex_tprod]
  rw [e1, e2]

/-- Bidegree `(0, 2)`: the empty tensor is a unit, `1·(x ⊗ y) = x ⊗ y` (a single shuffle). -/
theorem shuffleMul_zero_two (x y : M) :
    TensorPower.shuffleMul R M 0 2 (PiTensorProduct.tprod R ![]) (PiTensorProduct.tprod R ![x, y]) =
      PiTensorProduct.tprod R ![x, y] := by
  have hS : TensorPower.shuffles 0 2 = {1} := by decide
  have e1 : (fun i => Fin.append (![] : Fin 0 → M) ![x, y]
      ((1 : Equiv.Perm (Fin (0 + 2))).symm i)) = ![x, y] := by
    funext i; fin_cases i <;> rfl
  rw [TensorPower.shuffleMul, LinearMap.compr₂_apply, TensorProduct.mk_apply, hS,
    Finset.sum_singleton, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.coe_coe,
    mulEquiv_tprod, PiTensorProduct.reindex_tprod, e1]

/-- Bidegree `(1, 2)`: `x·(y ⊗ z) = x ⊗ y ⊗ z + y ⊗ x ⊗ z + y ⊗ z ⊗ x`; the letters `y, z` keep
their order (shuffles, not unshuffles: `z ⊗ x ⊗ y` does not occur). -/
theorem shuffleMul_one_two (x y z : M) :
    TensorPower.shuffleMul R M 1 2 (PiTensorProduct.tprod R ![x])
        (PiTensorProduct.tprod R ![y, z]) =
      PiTensorProduct.tprod R ![x, y, z] + (PiTensorProduct.tprod R ![y, x, z] +
        PiTensorProduct.tprod R ![y, z, x]) := by
  have hS : TensorPower.shuffles 1 2 = {1, Equiv.swap 0 1, (finRotate 3).symm} := by decide
  have e1 : (fun i => Fin.append ![x] ![y, z] ((1 : Equiv.Perm (Fin (1 + 2))).symm i)) =
      ![x, y, z] := by
    funext i; fin_cases i <;> rfl
  have e2 : (fun i => Fin.append ![x] ![y, z] ((Equiv.swap (0 : Fin (1 + 2)) 1).symm i)) =
      ![y, x, z] := by
    funext i; fin_cases i <;> rfl
  have e3 : (fun i => Fin.append ![x] ![y, z] ((finRotate 3).symm.symm i)) = ![y, z, x] := by
    funext i; fin_cases i <;> rfl
  rw [TensorPower.shuffleMul, LinearMap.compr₂_apply, TensorProduct.mk_apply, hS,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
    LinearMap.add_apply, LinearMap.add_apply]
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, mulEquiv_tprod,
    PiTensorProduct.reindex_tprod]
  rw [e1, e2, e3]

end Shuffle

/-- Degenerate case: for the coalgebra `C = R`, `R^∨ ≅ R` (a functional is determined by its
value at `1`) and the coradical topology is discrete. -/
theorem coradicalTopology_self_discrete (R : Type*) [CommSemiring R] :
    @DiscreteTopology _ (Coalgebra.coradicalTopology R R) := by
  refine @DiscreteTopology.mk _ (Coalgebra.coradicalTopology R R)
    (eq_bot_of_singletons_open fun φ => ?_)
  have hs : ({φ} : Set (WithConv (R →ₗ[R] R))) =
      (fun ψ : WithConv (R →ₗ[R] R) => fun x : R => ψ.ofConv x) ⁻¹'
        ((fun p : R → R => p 1) ⁻¹' {φ.ofConv 1}) := by
    ext ψ
    simp only [Set.mem_singleton_iff, Set.mem_preimage]
    exact ⟨fun h => h ▸ rfl, fun h => WithConv.ofConv_injective (LinearMap.ext_ring h)⟩
  rw [hs]
  exact isOpen_induced (t := @Pi.topologicalSpace R (fun _ => R) fun _ => ⊥)
    (continuous_def.1 (continuous_apply (A := fun _ : R => R) (T := fun _ => ⊥) (1 : R)) _
      (@isOpen_discrete R ⊥ (discreteTopology_bot R) _))

/-- Non-instance: on the dual of `R^{(ℕ)} = ℕ →₀ R` (the underlying module of the coalgebra
`R[ℕ]`), `R ≠ 0`, the coradical topology is not discrete: the coordinate functionals `eₖ`
converge to `0` without being eventually `0`. -/
theorem coradicalTopology_finsupp_not_discrete (R : Type*) [CommSemiring R] [Nontrivial R] :
    ¬ @DiscreteTopology _ (Coalgebra.coradicalTopology R (ℕ →₀ R)) := by
  intro h
  let φ : ℕ → WithConv ((ℕ →₀ R) →ₗ[R] R) := fun k => WithConv.toConv (Finsupp.lapply k)
  have hT : @Filter.Tendsto _ _ φ Filter.atTop
      (@nhds _ (Coalgebra.coradicalTopology R (ℕ →₀ R)) 0) := by
    rw [Coalgebra.coradicalTopology,
      nhds_induced (T := @Pi.topologicalSpace (ℕ →₀ R) (fun _ => R) fun _ => ⊥),
      Filter.tendsto_comap_iff, tendsto_pi_nhds (T := fun _ => ⊥)]
    intro x
    rw [@nhds_discrete R ⊥ (discreteTopology_bot R), Filter.tendsto_pure,
      ← Nat.cofinite_eq_atTop]
    refine x.support.eventually_cofinite_notMem.mono fun k hk => ?_
    simpa only [Function.comp_apply, Finsupp.lapply_apply, WithConv.ofConv_zero,
      LinearMap.zero_apply, φ] using Finsupp.notMem_support_iff.1 hk
  rw [@nhds_discrete _ (Coalgebra.coradicalTopology R (ℕ →₀ R)) h, Filter.tendsto_pure] at hT
  obtain ⟨k, hk⟩ := hT.exists
  have h1 := congrArg (fun ψ : WithConv ((ℕ →₀ R) →ₗ[R] R) => ψ.ofConv (Finsupp.single k 1)) hk
  simp only [Finsupp.lapply_apply, Finsupp.single_eq_same, WithConv.ofConv_zero,
    LinearMap.zero_apply, one_ne_zero, φ] at h1

end DividedPowerSanity
