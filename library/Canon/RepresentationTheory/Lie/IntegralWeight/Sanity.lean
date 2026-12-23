import Canon.RepresentationTheory.Lie.IntegralWeight
import Canon.RepresentationTheory.HarishChandraBimodule.Basic
import Mathlib.Algebra.Polynomial.Div
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

noncomputable section

open RootPairing Polynomial

namespace IntegralWeightSanity

/-- Multiplication `ℂ × ℂ → ℂ` is a perfect pairing. -/
instance mulIsPerfPair : (LinearMap.mul ℂ ℂ).IsPerfPair where
  bijective_left := ⟨fun a b h => by
      simpa only [LinearMap.mul_apply_apply, mul_one] using LinearMap.congr_fun h 1,
    fun f => ⟨f 1, LinearMap.ext_ring (by simp only [LinearMap.mul_apply_apply, mul_one])⟩⟩
  bijective_right := ⟨fun a b h => by
      simpa only [LinearMap.flip_mul, LinearMap.mul_apply_apply, mul_one] using
        LinearMap.congr_fun h 1,
    fun f => ⟨f 1, LinearMap.ext_ring
      (by simp only [LinearMap.flip_mul, LinearMap.mul_apply_apply, mul_one])⟩⟩

/-- The roots `α_u = 2u` of `rankOne`. -/
def rankOneRoot : ℤˣ ↪ ℂ := ⟨fun u => 2 * ((u : ℤ) : ℂ), fun u v h => by
  rcases Int.units_eq_one_or u with rfl | rfl <;> rcases Int.units_eq_one_or v with rfl | rfl <;>
    first | rfl | norm_num at h⟩

/-- The coroots `α̌_u = u` of `rankOne`. -/
def rankOneCoroot : ℤˣ ↪ ℂ := ⟨fun u => ((u : ℤ) : ℂ), fun u v h => by
  rcases Int.units_eq_one_or u with rfl | rfl <;> rcases Int.units_eq_one_or v with rfl | rfl <;>
    first | rfl | norm_num at h⟩

/-- `α_u = 2u`. -/
@[simp] theorem rankOneRoot_apply (u : ℤˣ) : rankOneRoot u = 2 * ((u : ℤ) : ℂ) := rfl
/-- `α̌_u = u`. -/
@[simp] theorem rankOneCoroot_apply (u : ℤˣ) : rankOneCoroot u = ((u : ℤ) : ℂ) := rfl

/-- The rank-one pairing of type `A₁` over `ℂ`: `α_u = 2u`, `α̌_u = u`, `α̌(λ) = λ u`. -/
def rankOne : RootPairing ℤˣ ℂ ℂ ℂ where
  toLinearMap := LinearMap.mul ℂ ℂ
  root := rankOneRoot
  coroot := rankOneCoroot
  root_coroot_two u := by
    rcases Int.units_eq_one_or u with rfl | rfl <;> norm_num
  reflectionPerm _ := Equiv.neg ℤˣ
  reflectionPerm_root u v := by
    rcases Int.units_eq_one_or u with rfl | rfl <;> rcases Int.units_eq_one_or v with rfl | rfl <;>
      norm_num
  reflectionPerm_coroot u v := by
    rcases Int.units_eq_one_or u with rfl | rfl <;> rcases Int.units_eq_one_or v with rfl | rfl <;>
      norm_num

/-- `α_u = 2u`. -/
@[simp] theorem rankOne_root (u : ℤˣ) : rankOne.root u = 2 * ((u : ℤ) : ℂ) := rfl
/-- `α̌_u = u`. -/
@[simp] theorem rankOne_coroot (u : ℤˣ) : rankOne.coroot u = ((u : ℤ) : ℂ) := rfl
/-- The pairing is multiplication. -/
@[simp] theorem rankOne_pairing (x y : ℂ) : rankOne.toLinearMap x y = x * y := rfl

/-- The base `{α_1}` of `rankOne`. -/
def rankOneBase : rankOne.Base where
  support := {1}
  linearIndepOn_root := by
    rw [Finset.coe_singleton, linearIndepOn_singleton_iff]
    norm_num
  linearIndepOn_coroot := by
    rw [Finset.coe_singleton, linearIndepOn_singleton_iff]
    norm_num
  root_mem_or_neg_mem i := by
    rcases Int.units_eq_one_or i with rfl | rfl
    · exact Or.inl (AddSubmonoid.subset_closure ⟨1, Finset.mem_singleton_self 1, rfl⟩)
    · have h : -rankOne.root (-1) = rankOne.root 1 := by norm_num
      exact Or.inr (by
        rw [h]; exact AddSubmonoid.subset_closure ⟨1, Finset.mem_singleton_self 1, rfl⟩)
  coroot_mem_or_neg_mem i := by
    rcases Int.units_eq_one_or i with rfl | rfl
    · exact Or.inl (AddSubmonoid.subset_closure ⟨1, Finset.mem_singleton_self 1, rfl⟩)
    · have h : -rankOne.coroot (-1) = rankOne.coroot 1 := by norm_num
      exact Or.inr (by
        rw [h]; exact AddSubmonoid.subset_closure ⟨1, Finset.mem_singleton_self 1, rfl⟩)

/-- The simple roots of `rankOneBase`: `Π = {α_1}`. -/
theorem rankOneBase_support : rankOneBase.support = {1} := rfl

/-- `1 ≠ -1` in `ℤˣ`. -/
theorem one_ne_neg_one_units : (1 : ℤˣ) ≠ -1 := fun h => by
  have := congrArg (fun u : ℤˣ => (u : ℤ)) h
  norm_num at this

/-- The positive root of `rankOneBase` is `α_1`. -/
theorem rankOneBase_isPos_iff (u : ℤˣ) : rankOneBase.IsPos u ↔ u = 1 := by
  have h1 : rankOneBase.IsPos 1 :=
    Base.isPos_of_mem_support (by simp only [rankOneBase_support, Finset.mem_singleton])
  rcases Int.units_eq_one_or u with rfl | rfl
  · simpa only [iff_true] using h1
  · exact ⟨fun hn => ((Base.IsPos.neg_iff_not rankOneBase 1).mp hn h1).elim,
      fun h => (one_ne_neg_one_units h.symm).elim⟩

section General

variable {ι R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N]
  [Module R N] (P : RootPairing ι R M N)

/-- Every automorphism of a root pairing maps the root lattice `Q(Σ) = P.rootSpan ℤ` into itself. -/
theorem smul_mem_rootSpan_int (g : P.Aut) {x : M} (hx : x ∈ P.rootSpan ℤ) :
    g • x ∈ P.rootSpan ℤ := by
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨i, rfl⟩ := hy
    rw [← Equiv.root_indexEquiv_eq_smul]
    exact Submodule.subset_span (Set.mem_range_self _)
  | zero => rw [smul_zero]; exact zero_mem _
  | add y z _ _ hy hz => rw [smul_add]; exact add_mem hy hz
  | smul n y _ hy => rw [smul_comm]; exact Submodule.smul_mem _ n hy

/-- Degenerate case: every root is integral for `λ = 0`, `Σ_0 = Σ`.
Catalogue: rt-def-integral-root-system. -/
theorem integralRoots_zero : P.integralRoots 0 = Set.univ :=
  Set.eq_univ_of_forall fun i =>
    ⟨0, by simp only [map_zero, LinearMap.zero_apply, Int.cast_zero]⟩

/-- `α ∈ Σ_{-α}`, as `α̌(-α) = -2 ∈ ℤ` (a negative integer: integrality, not dominance).
Catalogue: rt-def-integral-root-system. -/
theorem mem_integralRoots_neg_root (i : ι) : i ∈ P.integralRoots (-P.root i) :=
  ⟨-2, by rw [map_neg, LinearMap.neg_apply, P.root_coroot_two]; simp⟩

/-- Agreement: `α ∈ Σ_λ` iff `λ ∈ P(Σ_{α})`, the weights integral on the single coroot `α̌`.
Catalogue: rt-def-integral-root-system. -/
theorem mem_integralRoots_iff (l : M) (i : ι) :
    i ∈ P.integralRoots l ↔ l ∈ P.integralWeights {i} :=
  ⟨fun ⟨n, hn⟩ j hj => by rw [Set.mem_singleton_iff] at hj; subst hj; exact ⟨n, hn⟩,
    fun h => h i rfl⟩

/-- Degenerate case: `W_0 = W`.
Catalogue: rt-def-integral-weyl-group. -/
theorem integralWeylGroup_zero : P.integralWeylGroup 0 = ⊤ :=
  eq_top_iff.2 fun w _ => by
    show (w : P.Aut) • (0 : M) - 0 ∈ P.rootSpan ℤ
    rw [smul_zero, sub_zero]
    exact zero_mem _

/-- `W_λ = W` for `λ` in the root lattice `Q(Σ)` (not only for `W`-fixed `λ`).
Catalogue: rt-def-integral-weyl-group. -/
theorem integralWeylGroup_eq_top_of_mem {l : M} (hl : l ∈ P.rootSpan ℤ) :
    P.integralWeylGroup l = ⊤ :=
  eq_top_iff.2 fun w _ => by
    show (w : P.Aut) • l - l ∈ P.rootSpan ℤ
    exact sub_mem (smul_mem_rootSpan_int P _ hl) hl

end General

/-- Non-instance: for `λ = 1/2` in `A₁`, no root is integral (`α̌_u(1/2) = ±1/2`): `Σ_{1/2} = ∅`.
Catalogue: rt-def-integral-root-system. -/
theorem integralRoots_rankOne_half : rankOne.integralRoots (2⁻¹ : ℂ) = ∅ := by
  refine Set.eq_empty_of_forall_notMem fun u ⟨n, hn⟩ => ?_
  rw [rankOne_pairing, rankOne_coroot] at hn
  rcases Int.units_eq_one_or u with rfl | rfl
  · have h2 : ((2 * n : ℤ) : ℂ) = ((1 : ℤ) : ℂ) := by push_cast; rw [← hn]; norm_num
    have : 2 * n = 1 := Int.cast_injective h2
    omega
  · have h2 : ((2 * n : ℤ) : ℂ) = ((-1 : ℤ) : ℂ) := by push_cast; rw [← hn]; norm_num
    have : 2 * n = -1 := Int.cast_injective h2
    omega

/-- Non-instance: for `λ = 1/2` in `A₁`, `s_α λ − λ = -1 ∉ Q(Σ) = 2ℤ`, so `s_α ∉ W_{1/2}`
(`-1` lies in the `ℂ`-span of the roots: the lattice is over `ℤ`).
Catalogue: rt-def-integral-weyl-group. -/
theorem reflection_notMem_integralWeylGroup_rankOne_half :
    weylGroup.ofIdx rankOne 1 ∉ rankOne.integralWeylGroup (2⁻¹ : ℂ) := by
  intro h
  have h' : (Equiv.reflection rankOne 1) • (2⁻¹ : ℂ) - 2⁻¹ ∈ rankOne.rootSpan ℤ := h
  have e : (Equiv.reflection rankOne 1) • (2⁻¹ : ℂ) - 2⁻¹ = -1 := by
    rw [Equiv.reflection_smul, reflection_apply]
    simp only [coroot', LinearMap.flip_apply, rankOne_pairing, rankOne_coroot, rankOne_root,
      Units.val_one, Int.cast_one, smul_eq_mul]
    norm_num
  rw [e] at h'
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).1 h'
  rw [UnitsInt.univ, Finset.sum_pair one_ne_neg_one_units] at hc
  simp only [rankOne_root, zsmul_eq_mul, Units.val_one, Units.val_neg, Int.cast_one,
    Int.cast_neg] at hc
  have h2 : ((2 * (c 1 - c (-1)) : ℤ) : ℂ) = ((-1 : ℤ) : ℂ) := by
    push_cast; linear_combination hc
  have : 2 * (c 1 - c (-1)) = -1 := Int.cast_injective h2
  omega

/-- Example: in `A₁` with `α = 2`, the weight `ρ` of the rank-one base is `1`.
Catalogue: rt-not-identification-d-d-x-ch-1-s-parametrization. -/
theorem rho_rankOne : rankOneBase.rho = 1 := by
  simp only [Base.rho, Base.weylVector]
  rw [Finset.sum_filter, UnitsInt.univ, Finset.sum_pair one_ne_neg_one_units,
    if_pos ((rankOneBase_isPos_iff 1).2 rfl),
    if_neg fun h => one_ne_neg_one_units ((rankOneBase_isPos_iff _).1 h).symm]
  norm_num

/-- `D_{-ρ} = D_{X,0} = D_X`: the parameter of `λ = -ρ` is `0`.
Catalogue: rt-not-identification-d-d-x-ch-1-s-parametrization. -/
theorem tdoParameter_neg_rho {ι K M N : Type*} [Field K] [CharZero K] [AddCommGroup M] [Module K M]
    [AddCommGroup N] [Module K N] [Fintype ι] {Q : RootPairing ι K M N} (b : Q.Base) :
    b.tdoParameter (-b.rho) = 0 :=
  neg_add_cancel _

/-- In `A₁`, `D_0 = D_{X,ρ} = D_{X,1}`.
Catalogue: rt-not-identification-d-d-x-ch-1-s-parametrization. -/
theorem tdoParameter_rankOne_zero : rankOneBase.tdoParameter 0 = 1 := by
  rw [Base.tdoParameter, rho_rankOne, zero_add]

/-- `-ρ` is strongly antidominant in `A₁` (`α̌(-ρ) = -1`).
Catalogue: rt-def-strongly-antidominant-weight. -/
theorem isStronglyAntidominant_neg_rho_rankOne :
    rankOneBase.IsStronglyAntidominant (-rankOneBase.rho) := by
  intro u hu
  rw [(rankOneBase_isPos_iff u).1 hu, rho_rankOne, rankOne_pairing, rankOne_coroot]
  norm_num

/-- Boundary case: `0` is strongly antidominant (the inequality is not strict).
Catalogue: rt-def-strongly-antidominant-weight. -/
theorem isStronglyAntidominant_zero {ι M N : Type*} [AddCommGroup M] [Module ℂ M] [AddCommGroup N]
    [Module ℂ N] {Q : RootPairing ι ℂ M N} (b : Q.Base) : b.IsStronglyAntidominant 0 :=
  fun i _ => by simp only [map_zero, LinearMap.zero_apply, Complex.zero_re, le_refl]

/-- Non-instance: a positive root `α` is not strongly antidominant (`α̌(α) = 2`).
Catalogue: rt-def-strongly-antidominant-weight. -/
theorem not_isStronglyAntidominant_root {ι M N : Type*} [AddCommGroup M] [Module ℂ M]
    [AddCommGroup N] [Module ℂ N] {Q : RootPairing ι ℂ M N} (b : Q.Base) {i : ι}
    (hi : b.IsPos i) : ¬ b.IsStronglyAntidominant (Q.root i) := by
  intro h
  have := h i hi
  rw [Q.root_coroot_two] at this
  norm_num at this

/-- Reflexivity: `λ ≼ λ`.
Catalogue: rt-def-partial-order-4-h. -/
theorem reWeightLE_refl {ι M N : Type*} [AddCommGroup M] [Module ℂ M] [AddCommGroup N]
    [Module ℂ N] {Q : RootPairing ι ℂ M N} (b : Q.Base) (l : M) : b.ReWeightLE l l :=
  ⟨0, fun _ => by simp only [Pi.zero_apply, Complex.zero_re, le_refl],
    by simp only [sub_self, Pi.zero_apply, zero_smul, Finset.sum_const_zero]⟩

/-- In `A₁`: `0 ≼ α` but not `α ≼ 0` (the order increases along the simple roots).
Catalogue: rt-def-partial-order-4-h. -/
theorem reWeightLE_rankOne_root :
    rankOneBase.ReWeightLE 0 2 ∧ ¬ rankOneBase.ReWeightLE 2 0 := by
  refine ⟨⟨fun _ => 1, fun _ => by simp only [Complex.one_re, zero_le_one], ?_⟩, ?_⟩
  · rw [rankOneBase_support, Finset.sum_singleton, rankOne_root]
    norm_num
  · rintro ⟨c, hc, h⟩
    rw [rankOneBase_support, Finset.sum_singleton, rankOne_root, smul_eq_mul] at h
    simp only [Units.val_one, Int.cast_one, mul_one] at h
    have h1 : c 1 = -1 := by linear_combination (-1 / 2 : ℂ) * h
    have h2 := hc 1
    rw [h1] at h2
    norm_num at h2

/-- Not antisymmetric: in `A₁`, `0 ≼ iα` and `iα ≼ 0` (coefficients `±i` have real part `0`), so
`≼` is only a preorder on `h*`; a definition with real or integral coefficients fails this.
Catalogue: rt-def-partial-order-4-h. -/
theorem reWeightLE_rankOne_I :
    rankOneBase.ReWeightLE 0 (2 * Complex.I) ∧ rankOneBase.ReWeightLE (2 * Complex.I) 0 := by
  refine ⟨⟨fun _ => Complex.I, fun _ => by simp only [Complex.I_re, le_refl], ?_⟩,
    ⟨fun _ => -Complex.I,
      fun _ => by simp only [Complex.neg_re, Complex.I_re, neg_zero, le_refl], ?_⟩⟩
  · rw [rankOneBase_support, Finset.sum_singleton, rankOne_root, smul_eq_mul]
    simp only [Units.val_one, Int.cast_one]
    ring
  · rw [rankOneBase_support, Finset.sum_singleton, rankOne_root, smul_eq_mul]
    simp only [Units.val_one, Int.cast_one]
    ring

/-- Evaluation at `a`, a character of the centre `ℚ[X]` of `ℚ[X]`. -/
def evalChar (a : ℚ) : Subalgebra.center ℚ ℚ[X] →ₐ[ℚ] ℚ :=
  (Polynomial.aeval a).comp (Subalgebra.center ℚ ℚ[X]).val

/-- `evalChar a z = z(a)`. -/
theorem evalChar_apply (a : ℚ) (z : Subalgebra.center ℚ ℚ[X]) :
    evalChar a z = (z : ℚ[X]).eval a := by
  rfl

/-- `X` as an element of the centre of `ℚ[X]`. -/
def centerX : Subalgebra.center ℚ ℚ[X] := ⟨X, Subalgebra.mem_center_iff.2 fun b => mul_comm b X⟩

/-- `centerX` is `X`. -/
theorem coe_centerX : (centerX : ℚ[X]) = X := rfl

/-- In `ℚ[X] ⧸ I`, `x • 1 = x`. -/
theorem quot_smul_one (I : Ideal ℚ[X]) (x : ℚ[X]) :
    x • Ideal.Quotient.mk I 1 = Ideal.Quotient.mk I x :=
  (Submodule.Quotient.mk_smul I x 1).symm.trans (by rw [smul_eq_mul, mul_one]; rfl)

/-- An eigenvector of the centre for `χ` lies in `V[χ]` (exponent `k = 1`).
Catalogue: rt-def-v-generalized-eigensheaf-u-module-v. -/
theorem mem_genCentralEigenspace_of_eigen {K A V : Type*} [CommRing K] [Ring A] [Algebra K A]
    [AddCommGroup V] [Module A V] (χ : Subalgebra.center K A →ₐ[K] K) {v : V}
    (hv : ∀ z : Subalgebra.center K A, (z : A) • v = algebraMap K A (χ z) • v) :
    v ∈ Module.genCentralEigenspace χ := by
  intro z
  exact ⟨1, by rw [pow_one, sub_smul, hv z, sub_self]⟩

/-- Generalized, not only proper, eigenvectors: in `ℚ[X]/(X²)` with `χ = (p ↦ p(0))`, `1 ∈ V[χ]`
(`(z − z(0))² ∈ (X²)`) although `X · 1 ≠ χ(X) · 1 = 0`.
Catalogue: rt-def-v-generalized-eigensheaf-u-module-v. -/
theorem one_mem_genCentralEigenspace_jordan :
    Ideal.Quotient.mk (Ideal.span {(X : ℚ[X]) ^ 2}) 1 ∈ Module.genCentralEigenspace (evalChar 0) ∧
    ¬ ∀ z : Subalgebra.center ℚ ℚ[X], (z : ℚ[X]) • Ideal.Quotient.mk (Ideal.span {(X : ℚ[X]) ^ 2}) 1
      = algebraMap ℚ ℚ[X] (evalChar 0 z) • Ideal.Quotient.mk (Ideal.span {(X : ℚ[X]) ^ 2}) 1 := by
  constructor
  · intro z
    refine ⟨2, ?_⟩
    rw [quot_smul_one, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton, evalChar_apply,
      ← Polynomial.coeff_zero_eq_eval_zero, Polynomial.algebraMap_eq]
    exact pow_dvd_pow_of_dvd Polynomial.X_dvd_sub_C 2
  · intro h
    have h' := h centerX
    rw [quot_smul_one, quot_smul_one, evalChar_apply, coe_centerX, Polynomial.eval_X, map_zero,
      Ideal.Quotient.eq, sub_zero, Ideal.mem_span_singleton, Polynomial.X_pow_dvd_iff] at h'
    have := h' 1 (by norm_num)
    simp only [coeff_X_one, one_ne_zero] at this

/-- Non-instance: in `ℚ[X]/(X)` (where `X` acts by `0`), `1 ∉ V[χ]` for `χ = (p ↦ p(1))`:
`(X − 1)^k` acts by `(-1)^k ≠ 0`.
Catalogue: rt-def-v-generalized-eigensheaf-u-module-v. -/
theorem one_notMem_genCentralEigenspace_evalChar_one :
    Ideal.Quotient.mk (Ideal.span {(X : ℚ[X])}) 1 ∉ Module.genCentralEigenspace (evalChar 1) := by
  intro h
  obtain ⟨k, hk⟩ := h centerX
  rw [quot_smul_one, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton, Polynomial.X_dvd_iff,
    Polynomial.coeff_zero_eq_eval_zero, evalChar_apply, coe_centerX, Polynomial.eval_X,
    Polynomial.algebraMap_eq, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X,
    Polynomial.eval_C] at hk
  exact pow_ne_zero k (by norm_num : (0 : ℚ) - 1 ≠ 0) hk

/-- Agreement with `UniversalEnvelopingAlgebra.genCentralCharSpace` (rt-con-stabilizer-w-functor,
`⨅ z, Module.End.maxGenEigenspace (z • ·) (χ z)`): for `A = U(𝔤)`, `V[χ]` restricted to `K` is
Canon's generalized central character summand `Γ_χ(V)`.
Catalogue: rt-def-v-generalized-eigensheaf-u-module-v. -/
theorem genCentralEigenspace_restrictScalars_eq_genCentralCharSpace {K L V : Type*} [Field K]
    [LieRing L] [LieAlgebra K L] [AddCommGroup V] [Module K V]
    [Module (UniversalEnvelopingAlgebra K L) V]
    [IsScalarTower K (UniversalEnvelopingAlgebra K L) V]
    (χ : Subalgebra.center K (UniversalEnvelopingAlgebra K L) →ₐ[K] K) :
    (Module.genCentralEigenspace (V := V) χ).restrictScalars K =
      UniversalEnvelopingAlgebra.genCentralCharSpace K L χ V := by
  ext v
  have key (z : Subalgebra.center K (UniversalEnvelopingAlgebra K L)) (k : ℕ) :
      ((DistribSMul.toLinearMap K V (z : UniversalEnvelopingAlgebra K L) - χ z • 1) ^ k) v =
        ((z : UniversalEnvelopingAlgebra K L) - algebraMap K _ (χ z)) ^ k • v := by
    have h : DistribSMul.toLinearMap K V (z : UniversalEnvelopingAlgebra K L) - χ z • 1 =
        Algebra.lsmul K K V ((z : UniversalEnvelopingAlgebra K L) - algebraMap K _ (χ z)) := by
      rw [map_sub, AlgHom.commutes, Algebra.algebraMap_eq_smul_one]; rfl
    rw [h, ← map_pow, Algebra.lsmul_apply]
  simp only [Submodule.restrictScalars_mem, UniversalEnvelopingAlgebra.genCentralCharSpace,
    Submodule.mem_iInf, Module.End.mem_maxGenEigenspace, key]
  rfl

/-- `α ∈ Σ_{-α}` (`α̌(-α) = -2`, a negative integer), for pairings in `Type`.
Catalogue: rt-def-integral-root-system. -/
theorem mem_integralRoots_neg_root_of_type {ι R M N : Type} [CommRing R] [AddCommGroup M]
    [Module R M] [AddCommGroup N] [Module R N] (P : RootPairing ι R M N) (i : ι) :
    i ∈ P.integralRoots (-P.root i) :=
  mem_integralRoots_neg_root P i

/-- `W_α = W` for a root `α` (`α ∈ Q(Σ)`), although `s_α α = -α ≠ α`: not the stabilizer.
Catalogue: rt-def-integral-weyl-group. -/
theorem integralWeylGroup_root_eq_top {ι R M N : Type} [CommRing R] [AddCommGroup M]
    [Module R M] [AddCommGroup N] [Module R N] (P : RootPairing ι R M N) (i : ι) :
    P.integralWeylGroup (P.root i) = ⊤ :=
  integralWeylGroup_eq_top_of_mem P (Submodule.subset_span (Set.mem_range_self i))

/-- A positive root is not strongly antidominant, for pairings in `Type`.
Catalogue: rt-def-strongly-antidominant-weight. -/
theorem not_isStronglyAntidominant_root_of_type {ι M N : Type} [AddCommGroup M] [Module ℂ M]
    [AddCommGroup N] [Module ℂ N] {Q : RootPairing ι ℂ M N} (b : Q.Base) {i : ι}
    (hi : b.IsPos i) : ¬ b.IsStronglyAntidominant (Q.root i) :=
  not_isStronglyAntidominant_root b hi

/-- `0` is strongly antidominant (the inequality is not strict), for pairings in `Type`.
Catalogue: rt-def-strongly-antidominant-weight. -/
theorem isStronglyAntidominant_zero_of_type {ι M N : Type} [AddCommGroup M] [Module ℂ M]
    [AddCommGroup N] [Module ℂ N] {Q : RootPairing ι ℂ M N} (b : Q.Base) :
    b.IsStronglyAntidominant 0 :=
  isStronglyAntidominant_zero b

/-- `iα ≼ 0` for a simple root `α` (coefficient `-i`, real part `0`): complex coefficients.
Catalogue: rt-def-partial-order-4-h. -/
theorem reWeightLE_I_smul_root_zero {ι M N : Type} [AddCommGroup M] [Module ℂ M]
    [AddCommGroup N] [Module ℂ N] {Q : RootPairing ι ℂ M N} (b : Q.Base) {i : ι}
    (hi : i ∈ b.support) : b.ReWeightLE (Complex.I • Q.root i) 0 := by
  classical
  refine ⟨fun j => if j = i then -Complex.I else 0, fun j => ?_, ?_⟩
  · dsimp only
    split_ifs <;> simp only [Complex.neg_re, Complex.I_re, neg_zero, Complex.zero_re, le_refl]
  · simp only [ite_smul, zero_smul, Finset.sum_ite_eq', hi, if_true, zero_sub, neg_smul]

/-- `0 ≼ α` for a simple root `α` (the order increases along `Π`).
Catalogue: rt-def-partial-order-4-h. -/
theorem reWeightLE_zero_root {ι M N : Type} [AddCommGroup M] [Module ℂ M]
    [AddCommGroup N] [Module ℂ N] {Q : RootPairing ι ℂ M N} (b : Q.Base) {i : ι}
    (hi : i ∈ b.support) : b.ReWeightLE 0 (Q.root i) := by
  classical
  refine ⟨fun j => if j = i then 1 else 0, fun j => ?_, ?_⟩
  · dsimp only; split_ifs <;> simp only [Complex.one_re, zero_le_one, Complex.zero_re, le_refl]
  · simp only [ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', hi, if_true, sub_zero]

open scoped Classical in
/-- `2ρ` is the sum of the positive roots (not of all roots, not `ρ` itself).
Catalogue: rt-not-identification-d-d-x-ch-1-s-parametrization. -/
theorem two_smul_rho {ι K M N : Type} [Field K] [CharZero K] [AddCommGroup M] [Module K M]
    [AddCommGroup N] [Module K N] [Fintype ι] {Q : RootPairing ι K M N} (b : Q.Base) :
    (2 : K) • b.rho = ∑ i ∈ Finset.univ.filter b.IsPos, Q.root i := by
  simp only [Base.rho, Base.weylVector]
  rw [smul_smul, mul_invOf_self, one_smul]

/-- `D_{-ρ} = D_{X,0}`: the parameter of `-ρ` is `0`, for pairings in `Type`.
Catalogue: rt-not-identification-d-d-x-ch-1-s-parametrization. -/
theorem tdoParameter_neg_rho_of_type {ι K M N : Type} [Field K] [CharZero K] [AddCommGroup M]
    [Module K M] [AddCommGroup N] [Module K N] [Fintype ι] {Q : RootPairing ι K M N}
    (b : Q.Base) : b.tdoParameter (-b.rho) = 0 :=
  tdoParameter_neg_rho b

/-- For `A = K = V = ℚ` and `χ` the identity, `1 ∈ V[χ]` (`(z − z) · 1 = 0`).
Catalogue: rt-def-v-generalized-eigensheaf-u-module-v. -/
theorem one_mem_genCentralEigenspace_rat :
    (1 : ℚ) ∈ Module.genCentralEigenspace (V := ℚ)
      ((AlgHom.id ℚ ℚ).comp (Subalgebra.center ℚ ℚ).val) :=
  mem_genCentralEigenspace_of_eigen _ fun _ => rfl

/-- The Jordan block: in `ℚ[X]/(X²)`, `1 ∈ V[χ]` for `χ = (p ↦ p(0))` (`X · 1 ≠ 0`).
Catalogue: rt-def-v-generalized-eigensheaf-u-module-v. -/
theorem mk_one_mem_genCentralEigenspace_jordan :
    Ideal.Quotient.mk (Ideal.span {(Polynomial.X : Polynomial ℚ) ^ 2}) 1 ∈
      Module.genCentralEigenspace
        ((Polynomial.aeval (0 : ℚ)).comp (Subalgebra.center ℚ (Polynomial ℚ)).val) :=
  one_mem_genCentralEigenspace_jordan.1

end IntegralWeightSanity

