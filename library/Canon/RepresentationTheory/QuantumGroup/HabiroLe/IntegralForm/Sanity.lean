import Canon.RepresentationTheory.QuantumGroup.HabiroLe.IntegralForm
import Mathlib.Data.ZMod.Basic
import Canon.RepresentationTheory.Categorification.TwoKacMoody.QuantumGroup
import Mathlib.Algebra.DualNumber

noncomputable section

open TensorProduct QuantumGroup QuantumGroup.DrinfeldJimbo
open scoped Matrix

namespace IntegralFormSanity

local notation "𝒜" => LaurentPolynomial ℤ
local notation "Ã" => CyclotomicSqrtExtension

/-- The specialisation `v ↦ 1` of `ℤ[v^{±1}]`. -/
def evalOne : 𝒜 →+* ℤ := LaurentPolynomial.eval₂ (RingHom.id ℤ) 1

/-- The specialisation `v ↦ -1` of `ℤ[v^{±1}]`. -/
def evalNegOne : 𝒜 →+* ℤ := LaurentPolynomial.eval₂ (RingHom.id ℤ) (-1)

/-- The specialisation `v ↦ 1` of `ℤ[v^{±1}]` into `ℤ/2`. -/
def evalTwoBase : 𝒜 →+* ZMod 2 := LaurentPolynomial.eval₂ (Int.castRingHom (ZMod 2)) 1

/-- The ring map `Ã → ℤ/2`, `v ↦ 1`, `t_n ↦ φ_n(1) mod 2`. -/
def evalTwo : Ã →+* ZMod 2 :=
  Ideal.Quotient.lift _ (MvPolynomial.eval₂Hom evalTwoBase
    fun n => evalTwoBase (LaurentPolynomial.qCyclotomic n)) fun x hx => by
    have key : ∀ y : ZMod 2, y ^ 2 - y = 0 := by decide
    have hle : Ideal.span (Set.range CyclotomicSqrtExtension.rel) ≤
        RingHom.ker (MvPolynomial.eval₂Hom evalTwoBase
        fun n => evalTwoBase (LaurentPolynomial.qCyclotomic n)) := by
      refine Ideal.span_le.mpr ?_
      rintro _ ⟨n, rfl⟩
      simp [RingHom.mem_ker, CyclotomicSqrtExtension.rel, key]
    exact hle hx

/-- `φ_1(q) = q - 1 = v² - 1`. Catches `φ_n` evaluated at `v` instead of `q = v²`.
Catalogue: qt-def-extension-ring-of-a-by-cyclotomic-square-roots. -/
theorem qCyclotomic_one : LaurentPolynomial.qCyclotomic 1 = LaurentPolynomial.T 2 - 1 := by
  simp [LaurentPolynomial.qCyclotomic, Polynomial.cyclotomic_one]

/-- In `Ã`, `(√φ_1(q))² = v² - 1`. Catches a relation `t_n = φ_n(q)` without the
square, an index shift `t_n ↦ t_{n+1}` and `φ_n(v)` for `φ_n(q)`.
Catalogue: qt-def-extension-ring-of-a-by-cyclotomic-square-roots. -/
theorem sqrtCyclotomic_one_sq : CyclotomicSqrtExtension.sqrtCyclotomic 1 ^ 2 =
    algebraMap 𝒜 Ã (LaurentPolynomial.T 2 - 1) := by
  rw [← qCyclotomic_one]
  change Ideal.Quotient.mk _ (MvPolynomial.X 1) ^ 2 = Ideal.Quotient.mk _ (MvPolynomial.C _)
  rw [← map_pow, Ideal.Quotient.eq]
  exact Ideal.subset_span ⟨1, rfl⟩

theorem evalTwo_sqrtCyclotomic_one : evalTwo (CyclotomicSqrtExtension.sqrtCyclotomic 1) = 0 := by
  simp [evalTwo, CyclotomicSqrtExtension.sqrtCyclotomic, qCyclotomic_one, evalTwoBase]

/-- `√φ_1(q)` is not a unit of `Ã` (it maps to `0` under `Ã → ℤ/2`, `v ↦ 1`).
Catches a zero ring `Ã` (relations that make `1 = 0`) and a unit adjoined in place of a root.
Catalogue: qt-def-extension-ring-of-a-by-cyclotomic-square-roots. -/
theorem sqrtCyclotomic_one_not_isUnit :
    ¬ IsUnit (CyclotomicSqrtExtension.sqrtCyclotomic 1) := fun h => by
  simpa [evalTwo_sqrtCyclotomic_one] using h.map evalTwo

/-- The based free module `ℤ[v^{±1}]` with its one-element basis. -/
abbrev lineBasis : Module.Basis Unit 𝒜 𝒜 := Module.Basis.singleton Unit 𝒜

/-- With all dilatation factors `1` (empty multisets), `V(a) = V`. Catches a wrong
empty-product value or a span that is not of the rescaled basis.
Catalogue: qt-def-dilatation-of-a-based-free-module. -/
theorem dilatation_zero {I V : Type*} [AddCommGroup V] [Module 𝒜 V] (e : Module.Basis I 𝒜 V) :
    e.dilatation 0 = ⊤ := by
  simp only [Module.Basis.dilatation, Pi.zero_apply, Multiset.map_zero, Multiset.prod_zero,
    one_smul]
  exact e.span_eq

theorem mem_dilatation_line {x : 𝒜} (h : x ∈ lineBasis.dilatation fun _ => {1}) :
    ∃ c : 𝒜, c * (LaurentPolynomial.T 2 - 1) = x := by
  rw [Module.Basis.dilatation, Set.range_unique, Submodule.mem_span_singleton] at h
  simpa [qCyclotomic_one] using h

/-- `1 ∉ V(φ_1)` for `V = ℤ[v^{±1}]`. Catches a dropped dilatation factor.
Catalogue: qt-def-dilatation-of-a-based-free-module. -/
theorem one_not_mem_dilatation : (1 : 𝒜) ∉ lineBasis.dilatation fun _ => {1} := fun h => by
  obtain ⟨c, hc⟩ := mem_dilatation_line h
  simpa [evalOne, LaurentPolynomial.eval₂_T] using congrArg evalOne hc

/-- `v - 1 ∉ V(φ_1)`. Catches the factor `φ_1(v) = v - 1` in place of
`φ_1(q) = v² - 1` and a dropped factor.
Catalogue: qt-def-dilatation-of-a-based-free-module. -/
theorem T_sub_one_not_mem_dilatation :
    (LaurentPolynomial.T 1 - 1 : 𝒜) ∉ lineBasis.dilatation fun _ => {1} := fun h => by
  obtain ⟨c, hc⟩ := mem_dilatation_line h
  have := congrArg evalNegOne hc
  simp [evalNegOne, LaurentPolynomial.eval₂_T] at this

/-- `√φ_1(q) (1 ⊗ e) ∈ V(√φ_1)`. Catches `V(√a)` spanned by the `a(i) e(i)`
instead of the `√a(i) e(i)`.
Catalogue: qt-def-dilatation-of-a-based-free-module. -/
theorem sqrt_smul_mem_sqrtDilatation :
    CyclotomicSqrtExtension.sqrtCyclotomic 1 • ((1 : Ã) ⊗ₜ[𝒜] (1 : 𝒜)) ∈
      lineBasis.sqrtDilatation fun _ => {1} :=
  Submodule.subset_span ⟨(), by simp⟩

/-- `1 ⊗ e ∉ V(√φ_1)`: the generators carry the non-unit `√φ_1(q)`.
Catches a dropped square-root factor in `V(√a)`.
Catalogue: qt-def-dilatation-of-a-based-free-module. -/
theorem one_tmul_not_mem_sqrtDilatation :
    (1 : Ã) ⊗ₜ[𝒜] (1 : 𝒜) ∉ lineBasis.sqrtDilatation fun _ => {1} := fun h => by
  simp only [Module.Basis.sqrtDilatation, Set.range_unique, Submodule.mem_span_singleton] at h
  obtain ⟨c, hc⟩ := h
  have := congrArg (TensorProduct.AlgebraTensorModule.rid 𝒜 Ã Ã) hc
  simp only [map_smul, TensorProduct.AlgebraTensorModule.rid_tmul, one_smul,
    Multiset.map_singleton, Multiset.prod_singleton, lineBasis, Module.Basis.singleton_apply,
    smul_eq_mul, mul_one] at this
  simpa [evalTwo_sqrtCyclotomic_one] using congrArg evalTwo this

/-- The dilatation triple of `ℤ[v^{±1}]` with the factor `φ_1(q)`. -/
def lineTriple : DilatationTriple Unit 𝒜 := ⟨lineBasis, fun _ => {1}⟩

/-- The triple's last term is the dilatation by its own factors:
`e ∉ V(a)`. Catches a last term that ignores the factors or drops them.
Catalogue: qt-def-dilatation-triple-algebraic-a-module-version. -/
theorem basis_not_mem_lineTriple_dilatation : lineTriple.basis () ∉ lineTriple.dilatation := by
  show lineBasis () ∉ lineBasis.dilatation fun _ => {1}
  rw [Module.Basis.singleton_apply]
  exact one_not_mem_dilatation

/-- The triple's middle term is `V(√a)`: `1 ⊗ e ∉ V(√a)` but
`√a (1 ⊗ e) ∈ V(√a)`. Catches a middle term ignoring the factors or using `a` for `√a`.
Catalogue: qt-def-dilatation-triple-algebraic-a-module-version. -/
theorem lineTriple_sqrtDilatation :
    (1 : Ã) ⊗ₜ[𝒜] lineTriple.basis () ∉ lineTriple.sqrtDilatation ∧
      CyclotomicSqrtExtension.sqrtCyclotomic 1 • ((1 : Ã) ⊗ₜ[𝒜] lineTriple.basis ()) ∈
        lineTriple.sqrtDilatation := by
  simpa [lineTriple] using ⟨one_tmul_not_mem_sqrtDilatation, sqrt_smul_mem_sqrtDilatation⟩

section Parity

variable {k : Type*} [Field k] {ι : Type*}

/-- The sign `(-1)^{μ_{i₀}} ∈ k(v)`, a character of `ℤ^ι` with values `±1`. -/
def parity (i₀ : ι) (μ : ι → ℤ) : RatFunc k := ((μ i₀).negOnePow : ℤ)

theorem parity_add (i₀ : ι) (μ ν : ι → ℤ) :
    (parity i₀ (μ + ν) : RatFunc k) = parity i₀ μ * parity i₀ ν := by
  simp [parity, Int.negOnePow_add]

theorem parity_neg (i₀ : ι) (μ : ι → ℤ) : (parity i₀ (-μ) : RatFunc k) = parity i₀ μ := by
  simp [parity, Int.negOnePow_neg]

theorem parity_mul_self (i₀ : ι) (μ : ι → ℤ) :
    (parity i₀ μ : RatFunc k) * parity i₀ μ = 1 := by
  rw [parity, ← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one]

theorem parity_two_nsmul (i₀ : ι) (μ : ι → ℤ) : (parity i₀ (2 • μ) : RatFunc k) = 1 := by
  simp [parity, Int.negOnePow_two_mul]

variable {A : Matrix ι ι ℤ}

/-- Rescaling the generators `X_l ↦ c_l X_l` rescales the Serre element by `c_i^n c_j`. -/
theorem serre_smul {B : Type*} [Ring B] [Algebra (RatFunc k) B] (X : ι → B)
    (c : ι → RatFunc k) (i j : ι) :
    serre k A (fun l => c l • X l) i j =
      (c i ^ (1 - 2 * A i j / A i i).toNat * c j) • serre k A X i j := by
  simp only [serre, Finset.smul_sum, smul_smul]
  refine Finset.sum_congr rfl fun r hr => ?_
  have hr : r ≤ (1 - 2 * A i j / A i i).toNat := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
  rw [smul_pow, smul_pow, smul_mul_smul_comm, smul_mul_smul_comm, smul_smul]
  congr 1
  rw [mul_right_comm (c i ^ _), pow_sub_mul_pow _ hr]
  ring

end Parity

variable {k : Type*} [Field k] {ι : Type*} [Fintype ι] [DecidableEq ι] {A P C : Matrix ι ι ℤ}

theorem K_mul_K (μ ν : ι → ℤ) : (K μ : DrinfeldJimbo k A P C) * K ν = K (μ + ν) :=
  (map_mul (RingQuot.mkAlgHom (RatFunc k) (DrinfeldJimbo.Rel k A P C)) _ _).symm.trans
    (RingQuot.mkAlgHom_rel _ (DrinfeldJimbo.Rel.K_add μ ν))

variable (k A P C) in
/-- The counit `ε : U_q → k(v)`, `E_i, F_i ↦ 0`, `K_μ ↦ 1`. -/
def counit : DrinfeldJimbo k A P C →ₐ[RatFunc k] RatFunc k :=
  RingQuot.liftAlgHom (RatFunc k) ⟨FreeAlgebra.lift (RatFunc k) fun
    | .E _ => 0 | .F _ => 0 | .K _ => 1, by
    rintro _ _ ⟨⟩ <;> simp [serre]; split_ifs <;> simp⟩

@[simp] theorem counit_E (i : ι) : counit k A P C (E i) = 0 := by
  simp [counit, RingQuot.liftAlgHom_mkAlgHom_apply]

@[simp] theorem counit_F (i : ι) : counit k A P C (F i) = 0 := by
  simp [counit, RingQuot.liftAlgHom_mkAlgHom_apply]

@[simp] theorem counit_K (μ : ι → ℤ) : counit k A P C (K μ) = 1 := by
  simp [counit, RingQuot.liftAlgHom_mkAlgHom_apply]

/-- The relation `K_0 = 1` of `U_q` (used, with the other relations below, by `signMap`). -/
theorem K_zero_eq : (K 0 : DrinfeldJimbo k A P C) = 1 :=
  (RingQuot.mkAlgHom_rel _ DrinfeldJimbo.Rel.K_zero).trans (map_one _)

theorem K_mul_E (μ : ι → ℤ) (i : ι) : (K μ : DrinfeldJimbo k A P C) * E i =
    ((ratParam k ^ (μ ᵥ* P) i : (RatFunc k)ˣ) : RatFunc k) • (E i * K μ) := by
  simpa using RingQuot.mkAlgHom_rel (RatFunc k)
    (DrinfeldJimbo.Rel.K_E (k := k) (A := A) (C := C) μ i)

theorem K_mul_F (μ : ι → ℤ) (i : ι) : (K μ : DrinfeldJimbo k A P C) * F i =
    ((ratParam k ^ (-(μ ᵥ* P) i) : (RatFunc k)ˣ) : RatFunc k) • (F i * K μ) := by
  simpa using RingQuot.mkAlgHom_rel (RatFunc k)
    (DrinfeldJimbo.Rel.K_F (k := k) (A := A) (C := C) μ i)

theorem E_mul_F_sub (i j : ι) : (E i * F j - F j * E i : DrinfeldJimbo k A P C) =
    if i = j then (((ratParam k ^ (A i i / 2) : (RatFunc k)ˣ) : RatFunc k) -
      ((ratParam k ^ (-(A i i / 2)) : (RatFunc k)ˣ) : RatFunc k))⁻¹ • (K (C i) - K (-C i))
    else 0 := by
  have := RingQuot.mkAlgHom_rel (RatFunc k)
    (DrinfeldJimbo.Rel.E_F (k := k) (A := A) (P := P) (C := C) i j)
  split_ifs at this ⊢ <;> simpa using this

theorem E_mul_smul_F_sub (c : RatFunc k) (i j : ι) :
    (E i * (c • F j) - (c • F j) * E i : DrinfeldJimbo k A P C) =
      c • (E i * F j - F j * E i) := by
  rw [mul_smul_comm, smul_mul_assoc, smul_sub]

omit [Fintype ι] [DecidableEq ι] in
theorem map_serre {B B' : Type*} [Ring B] [Algebra (RatFunc k) B] [Ring B']
    [Algebra (RatFunc k) B'] (f : B →ₐ[RatFunc k] B') (X : ι → B) (i j : ι) :
    f (serre k A X i j) = serre k A (fun l => f (X l)) i j := by
  simp [serre, map_sum, map_smul, map_mul, map_pow]

theorem serre_E_eq (i j : ι) (h : i ≠ j) :
    serre k A (fun l => (E l : DrinfeldJimbo k A P C)) i j = 0 := by
  have := RingQuot.mkAlgHom_rel (RatFunc k)
    (DrinfeldJimbo.Rel.serre_E (k := k) (A := A) (P := P) (C := C) i j h)
  rwa [map_serre, map_zero] at this

theorem serre_F_eq (i j : ι) (h : i ≠ j) :
    serre k A (fun l => (F l : DrinfeldJimbo k A P C)) i j = 0 := by
  have := RingQuot.mkAlgHom_rel (RatFunc k)
    (DrinfeldJimbo.Rel.serre_F (k := k) (A := A) (P := P) (C := C) i j h)
  rwa [map_serre, map_zero] at this

variable (k A P C) in
/-- The `Y/2Y` sign automorphism `E_j ↦ E_j`, `F_j ↦ χ(α_j) F_j`, `K_μ ↦ χ(μ) K_μ`,
`χ(μ) = (-1)^{μ_{i₀}}` (as an algebra endomorphism). -/
def signMap (i₀ : ι) : DrinfeldJimbo k A P C →ₐ[RatFunc k] DrinfeldJimbo k A P C :=
  RingQuot.liftAlgHom (RatFunc k) ⟨FreeAlgebra.lift (RatFunc k) fun
    | .E j => E j | .F j => (parity i₀ (C j) : RatFunc k) • F j
    | .K μ => (parity i₀ μ : RatFunc k) • K μ, by
    rintro _ _ (_ | ⟨μ, ν⟩ | ⟨μ, i⟩ | ⟨μ, i⟩ | ⟨i, j⟩ | ⟨i, j, h⟩ | ⟨i, j, h⟩)
    · simp [parity, K_zero_eq]
    · simp only [map_mul, FreeAlgebra.lift_ι_apply]
      rw [smul_mul_smul_comm, K_mul_K, parity_add]
    · simp only [map_mul, map_smul, FreeAlgebra.lift_ι_apply]
      rw [smul_mul_assoc, K_mul_E, mul_smul_comm, smul_comm]
    · simp only [map_mul, map_smul, FreeAlgebra.lift_ι_apply]
      rw [smul_mul_smul_comm, smul_mul_smul_comm, K_mul_F, smul_smul, smul_smul]
      congr 1
      ring
    · simp only [map_mul, map_sub, FreeAlgebra.lift_ι_apply]
      rw [E_mul_smul_F_sub, E_mul_F_sub]
      split_ifs with hij
      · subst hij
        simp only [map_smul, map_sub, FreeAlgebra.lift_ι_apply, parity_neg]
        rw [smul_comm, smul_sub, smul_sub]
      · simp
    · simp only [map_serre, map_zero, FreeAlgebra.lift_ι_apply]
      exact serre_E_eq i j h
    · simp only [map_serre, map_zero, FreeAlgebra.lift_ι_apply]
      rw [serre_smul, serre_F_eq i j h, smul_zero]⟩

@[simp] theorem signMap_E (i₀ i : ι) : signMap k A P C i₀ (E i) = E i := by
  simp [signMap, RingQuot.liftAlgHom_mkAlgHom_apply]

@[simp] theorem signMap_F (i₀ i : ι) :
    signMap k A P C i₀ (F i) = (parity i₀ (C i) : RatFunc k) • F i := by
  simp [signMap, RingQuot.liftAlgHom_mkAlgHom_apply]

@[simp] theorem signMap_K (i₀ : ι) (μ : ι → ℤ) :
    signMap k A P C i₀ (K μ) = (parity i₀ μ : RatFunc k) • K μ := by
  simp [signMap, RingQuot.liftAlgHom_mkAlgHom_apply]

/-- The cyclotomic indices of `(q; q)_n` up to sign, `⋃_{k=1}^{n} divisors k`
(`q^k - 1 = ∏_{d ∣ k} φ_d(q)`; the divisors are positive, so `Nat.toPNat'` is the identity). -/
def qPochhammerIndices (n : ℕ) : Multiset ℕ+ :=
  (Finset.range n).val.bind fun k => ((k + 1).divisors.val.map Nat.toPNat')

theorem qPochhammerIndices_zero : qPochhammerIndices 0 = 0 := by
  simp [qPochhammerIndices]

theorem qPochhammerIndices_one : qPochhammerIndices 1 = {1} := by
  simp only [qPochhammerIndices, Finset.range_one, Finset.singleton_val, Multiset.singleton_bind,
    zero_add, Nat.divisors_one, Multiset.map_singleton]
  rfl

/-- `∏_{d ∣ k+1} φ_d(q) = q^{k+1} - 1` in `ℤ[v^{±1}]` (`q = v² = T 2`). -/
theorem prod_qCyclotomic_divisors (k : ℕ) :
    (((k + 1).divisors.val.map Nat.toPNat').map LaurentPolynomial.qCyclotomic).prod =
      LaurentPolynomial.T (((k + 1 : ℕ) : ℤ) * 2) - 1 := by
  have h := congrArg (Polynomial.aeval (LaurentPolynomial.T 2 : 𝒜))
    (Polynomial.prod_cyclotomic_eq_X_pow_sub_one (Nat.succ_pos k) ℤ)
  rw [map_prod, map_sub, map_pow, Polynomial.aeval_X, map_one, LaurentPolynomial.T_pow,
    Finset.prod_eq_multiset_prod] at h
  rw [Multiset.map_map]
  refine Eq.trans ?_ h
  refine congrArg Multiset.prod (Multiset.map_congr rfl fun d hd => ?_)
  show LaurentPolynomial.qCyclotomic (Nat.toPNat' d) = _
  rw [LaurentPolynomial.qCyclotomic,
    PNat.toPNat'_coe (Nat.pos_of_mem_divisors (Finset.mem_def.mpr hd))]

/-- The dilatation factor `a(n) = ∏_{k=1}^{n} (q^k - 1)`, i.e. `(q; q)_n` up to the sign `(-1)^n`
(Habiro–Lê (112)). Catches a wrong index multiset. -/
theorem prod_qPochhammerIndices (n : ℕ) :
    ((qPochhammerIndices n).map LaurentPolynomial.qCyclotomic).prod =
      ∏ k ∈ Finset.range n, (LaurentPolynomial.T (((k + 1 : ℕ) : ℤ) * 2) - 1 : 𝒜) := by
  rw [qPochhammerIndices, Multiset.map_bind, Multiset.prod_bind, Finset.prod_eq_multiset_prod]
  exact congrArg Multiset.prod (Multiset.map_congr rfl fun k _ => prod_qCyclotomic_divisors k)

/-- The dilatation triple `(V, V(√a), V(a))` of Habiro–Lê §5.12 in rank one: the based free
`ℤ[v^{±1}]`-module `V = ⊕_{n ∈ ℕ} 𝒜 e(n)` (the preferred basis `F^{(n)} K_n` of `U_ℤ^{ev,-}(sl₂)`,
Proposition 5.6) with the factors `a(n) = (q; q)_n` up to sign, so that `V(a)` is the span of the
`(q; q)_n e(n)` (the model of `V_ℤ^{ev,-}`) and `V(√a)` that of the `√(q; q)_n e(n)` (`X_ℤ^{ev,-}`).
A genuine model: infinite rank, no degenerate parameter. -/
def qPochhammerTriple : DilatationTriple ℕ (ℕ →₀ 𝒜) :=
  ⟨Finsupp.basisSingleOne, qPochhammerIndices⟩

theorem qPochhammerTriple_factors : qPochhammerTriple.factors = qPochhammerIndices := rfl

theorem qPochhammerTriple_basis (i : ℕ) :
    qPochhammerTriple.basis i = Finsupp.single i (1 : 𝒜) :=
  congrFun Finsupp.coe_basisSingleOne i

/-- `a(0) = 1`, so `e(0) ∈ V(a)` (the unit `1 = F^{(0)} K_0` lies in `V_ℤ^{ev,-}`). -/
theorem basis_zero_mem_qPochhammerTriple_dilatation :
    qPochhammerTriple.basis 0 ∈ qPochhammerTriple.dilatation :=
  Submodule.subset_span ⟨0, by
    simp only [qPochhammerTriple_factors, qPochhammerIndices_zero, Multiset.map_zero,
      Multiset.prod_zero, one_smul]⟩

/-- The coordinate `e(1)^*` maps `V(a)` into `(q - 1) ℤ[v^{±1}]`, since `a(1) = φ_1(q)`. -/
theorem map_lapply_one_qPochhammerTriple_dilatation_le :
    qPochhammerTriple.dilatation.map (Finsupp.lapply 1 : (ℕ →₀ 𝒜) →ₗ[𝒜] 𝒜) ≤
      Submodule.span 𝒜 {LaurentPolynomial.T 2 - 1} := by
  simp only [DilatationTriple.dilatation, Module.Basis.dilatation]
  rw [Submodule.map_span, Submodule.span_le, Set.image_subset_iff, Set.range_subset_iff]
  intro i
  rw [Set.mem_preimage, SetLike.mem_coe, map_smul, Finsupp.lapply_apply, qPochhammerTriple_factors,
    qPochhammerTriple_basis, Finsupp.single_apply]
  by_cases hi : i = 1
  · subst hi
    rw [if_pos rfl, qPochhammerIndices_one, Multiset.map_singleton, Multiset.prod_singleton,
      qCyclotomic_one, smul_eq_mul, mul_one]
    exact Submodule.mem_span_singleton_self _
  · rw [if_neg hi, smul_zero]
    exact Submodule.zero_mem _

/-- `e(1) ∉ V(a)`: the factor `a(1) = φ_1(q) = q - 1` is not a unit (`F K_1 ∉ V_ℤ^{ev,-}`, only
`(1 - q) F K_1` is). Catches a last term that ignores or drops the factors. -/
theorem basis_one_not_mem_qPochhammerTriple_dilatation :
    qPochhammerTriple.basis 1 ∉ qPochhammerTriple.dilatation := fun h => by
  have h1 := map_lapply_one_qPochhammerTriple_dilatation_le (Submodule.mem_map_of_mem h)
  rw [Finsupp.lapply_apply, qPochhammerTriple_basis, Finsupp.single_eq_same,
    Submodule.mem_span_singleton] at h1
  obtain ⟨c, hc⟩ := h1
  rw [smul_eq_mul] at hc
  simpa [evalOne, LaurentPolynomial.eval₂_T] using congrArg evalOne hc

/-- `√a(1) (1 ⊗ e(1)) = t_1 (1 ⊗ e(1)) ∈ V(√a)`: the middle term is spanned by the `√a(n) e(n)`
(M5, M7). -/
theorem sqrt_smul_basis_one_mem_qPochhammerTriple_sqrtDilatation :
    CyclotomicSqrtExtension.sqrtCyclotomic 1 • ((1 : Ã) ⊗ₜ[𝒜] qPochhammerTriple.basis 1) ∈
      qPochhammerTriple.sqrtDilatation :=
  Submodule.subset_span ⟨1, by
    simp only [qPochhammerTriple_factors, qPochhammerIndices_one, Multiset.map_singleton,
      Multiset.prod_singleton]⟩

end IntegralFormSanity

namespace IntegralFormSanity

local notation "𝒜" => LaurentPolynomial ℤ

/-- The generator `a e = φ_1(q) e = v² - 1` of the last term `V(a)` of the dilatation triple of
`ℤ[v^{±1}]` with factor `φ_1(q)`: the triple's `V(a)` is dilated by `φ_n(q)` for the triple's own
cyclotomic indices `n`. Catches a last term with shifted indices `φ_{n+1}(q)` (there
`V(a) = (v² + 1)`, and `v² - 1 ∉ (v² + 1)` since `v ↦ 2 ∈ ℤ/5` kills `v² + 1` but not `v² - 1`).
Catalogue: qt-def-dilatation-triple-algebraic-a-module-version. -/
theorem T_two_sub_one_mem_dilatation_singleton :
    (LaurentPolynomial.T 2 - 1 : LaurentPolynomial ℤ) ∈
      DilatationTriple.dilatation
        (DilatationTriple.mk (Module.Basis.singleton Unit (LaurentPolynomial ℤ)) fun _ => {1}) := by
  rw [DilatationTriple.dilatation, Module.Basis.dilatation]
  exact Submodule.subset_span ⟨(), by simp [qCyclotomic_one]⟩

/-- Agreement of `Module.Basis` with the source's based free `ℤ[v^{±1}]`-module: a family
`e(i)` (`i ∈ I`) in `V` is the preferred basis of a based free module structure on `V` exactly
when it is linearly independent and spans `V` (so `V` is free, `Module.Free.of_basis`).
Catalogue: qt-def-based-free-module. -/
theorem basis_agreement {I V : Type*} [AddCommGroup V] [Module 𝒜 V] (e : I → V) :
    (∃ b : Module.Basis I 𝒜 V, ⇑b = e) ↔
      LinearIndependent 𝒜 e ∧ Submodule.span 𝒜 (Set.range e) = ⊤ := by
  constructor
  · rintro ⟨b, rfl⟩
    exact ⟨b.linearIndependent, b.span_eq⟩
  · rintro ⟨hli, hsp⟩
    exact ⟨Module.Basis.mk hli hsp.ge, Module.Basis.coe_mk hli hsp.ge⟩

/-- Agreement of `QuantumGroup.DrinfeldJimbo.lusztigIntegralForm` with the source's `U_ℤ`
(Habiro–Lê §5.2) when the weight lattice is the root lattice (`C = 1`, `K_{α_i} = K_{e_i}`):
it is the subring of `U_q` generated by `v^{±1}` (so a `ℤ[v^{±1}]`-subalgebra), the divided
powers `E_i^{(n)}`, `F_i^{(n)}` (`n ∈ ℕ`, `v_i = v^{a_ii/2}`) and `K_{α_i}^{±1}` only; the other
`K_μ` it is generated by are products of these.
Catalogue: qt-def-lusztig-integral-form. -/
theorem lusztigIntegralForm_one_agreement (k : Type*) [Field k] {ι : Type*} [Fintype ι]
    [DecidableEq ι] (A P : Matrix ι ι ℤ) :
    DrinfeldJimbo.lusztigIntegralForm k A P 1 =
      Subring.closure ({algebraMap (RatFunc k) (DrinfeldJimbo k A P 1) RatFunc.X,
          algebraMap (RatFunc k) (DrinfeldJimbo k A P 1) RatFunc.X⁻¹} ∪
        Set.range (fun p : ι × ℕ => balancedDividedPower (ratParam k) (A p.1 p.1 / 2)
          (E p.1 : DrinfeldJimbo k A P 1) p.2) ∪
        Set.range (fun p : ι × ℕ => balancedDividedPower (ratParam k) (A p.1 p.1 / 2)
          (F p.1 : DrinfeldJimbo k A P 1) p.2) ∪
        Set.range (fun i => (K (Pi.single i 1) : DrinfeldJimbo k A P 1)) ∪
        Set.range fun i => (K (-Pi.single i 1) : DrinfeldJimbo k A P 1)) := by
  have hK : ∀ S : Subring (DrinfeldJimbo k A P 1),
      (∀ i, (K (Pi.single i 1) : DrinfeldJimbo k A P 1) ∈ S) →
      (∀ i, (K (-Pi.single i 1) : DrinfeldJimbo k A P 1) ∈ S) → ∀ μ, K μ ∈ S := by
    intro S h1 h2 μ
    have hs : ∀ (i : ι) (n : ℤ), (K (Pi.single i n) : DrinfeldJimbo k A P 1) ∈ S := by
      intro i n
      induction n using Int.induction_on with
      | zero => rw [Pi.single_zero, K_zero_eq]; exact one_mem S
      | succ n ih => rw [Pi.single_add, ← K_mul_K]; exact mul_mem ih (h1 i)
      | pred n ih =>
        rw [sub_eq_add_neg, Pi.single_add, ← K_mul_K]
        exact mul_mem ih (by rw [Pi.single_neg]; exact h2 i)
    have hsum : ∀ s : Finset ι,
        (K (∑ i ∈ s, Pi.single i (μ i)) : DrinfeldJimbo k A P 1) ∈ S := by
      intro s
      induction s using Finset.induction_on with
      | empty => rw [Finset.sum_empty, K_zero_eq]; exact one_mem S
      | @insert a s ha ih => rw [Finset.sum_insert ha, ← K_mul_K]; exact mul_mem (hs a (μ a)) ih
    simpa only [Finset.univ_sum_single] using hsum Finset.univ
  refine le_antisymm (Subring.closure_le.mpr ?_) (Subring.closure_le.mpr ?_)
  · rintro _ ((h | ⟨μ, rfl⟩) | ⟨⟨b, i, n⟩, rfl⟩)
    · exact Subring.subset_closure (Or.inl (Or.inl (Or.inl (Or.inl h))))
    · exact hK _ (fun i => Subring.subset_closure (Or.inl (Or.inr ⟨i, rfl⟩)))
        (fun i => Subring.subset_closure (Or.inr ⟨i, rfl⟩)) μ
    · cases b
      · exact Subring.subset_closure (Or.inl (Or.inl (Or.inr ⟨(i, n), by simp⟩)))
      · exact Subring.subset_closure (Or.inl (Or.inl (Or.inl (Or.inr ⟨(i, n), by simp⟩))))
  · rintro _ ((((h | ⟨⟨i, n⟩, rfl⟩) | ⟨⟨i, n⟩, rfl⟩) | ⟨i, rfl⟩) | ⟨i, rfl⟩)
    · exact Subring.subset_closure (Or.inl (Or.inl h))
    · exact Subring.subset_closure (Or.inr ⟨(true, i, n), by simp⟩)
    · exact Subring.subset_closure (Or.inr ⟨(false, i, n), by simp⟩)
    · exact Subring.subset_closure (Or.inl (Or.inr ⟨_, rfl⟩))
    · exact Subring.subset_closure (Or.inl (Or.inr ⟨_, rfl⟩))

end IntegralFormSanity

namespace IntegralFormSanity

local notation "𝒜" => LaurentPolynomial ℤ
local notation "Ã" => CyclotomicSqrtExtension

/-- `φ_n(q) ≠ 0` in `ℤ[v^{±1}]`: `φ_n(v²)` is the image of `φ_n(X²) ≠ 0` under the injective
`ℤ[X] → ℤ[v^{±1}]`.
Catalogue: qt-def-extension-ring-of-a-by-cyclotomic-square-roots. -/
theorem qCyclotomic_ne_zero (n : ℕ+) : LaurentPolynomial.qCyclotomic n ≠ 0 := by
  have key : ∀ m : ℕ, 0 < m → ∀ p : Polynomial ℤ, p ≠ 0 →
      Polynomial.aeval (LaurentPolynomial.T (m : ℤ) : 𝒜) p ≠ 0 := by
    intro m hm p hp
    rw [← Polynomial.toLaurent_X_pow, ← Polynomial.coe_toLaurentAlg,
      Polynomial.aeval_algHom_apply, ← Polynomial.expand_aeval, Polynomial.aeval_X_left_apply,
      Polynomial.coe_toLaurentAlg]
    exact (map_ne_zero_iff _ Polynomial.toLaurent_injective).mpr
      ((Polynomial.expand_ne_zero hm).mpr hp)
  exact key _ (by decide) _ (Polynomial.cyclotomic_ne_zero _ ℤ)

/-- The `i`-th vector of the preferred base of `V(a)` is `a(i) e(i)`, `a(i) = ∏_{n ∈ a i} φ_n(q)`.
Catalogue: qt-def-dilatation-of-a-based-free-module. -/
theorem dilatationBasis_apply {I V : Type*} [AddCommGroup V] [Module 𝒜 V]
    (e : Module.Basis I 𝒜 V) (a : I → Multiset ℕ+) (i : I) :
    (e.dilatationBasis a i : V) = ((a i).map LaurentPolynomial.qCyclotomic).prod • e i := by
  unfold Module.Basis.dilatationBasis
  exact congrArg Subtype.val (Module.Basis.span_apply _ i)

/-- The family `a(i) e(i)` is linearly independent over `ℤ[v^{±1}]`; with `V(a)` its span by
definition, it is a base of `V(a)`.
Catalogue: qt-def-dilatation-of-a-based-free-module. -/
theorem dilatation_linearIndependent {I V : Type*} [AddCommGroup V] [Module 𝒜 V]
    (e : Module.Basis I 𝒜 V) (a : I → Multiset ℕ+) :
    LinearIndependent 𝒜 fun i => ((a i).map LaurentPolynomial.qCyclotomic).prod • e i := by
  have h := (e.dilatationBasis a).linearIndependent.map' (e.dilatation a).subtype
    (Submodule.ker_subtype _)
  have heq : ⇑(e.dilatation a).subtype ∘ ⇑(e.dilatationBasis a) =
      fun i => ((a i).map LaurentPolynomial.qCyclotomic).prod • e i :=
    funext fun i => dilatationBasis_apply e a i
  rw [heq] at h
  exact h

/-- Agreement with Mathlib's `Module.Basis.span`: the preferred base of `V(a)` is the base that
Mathlib gives the span of the linearly independent family `a(i) e(i)`.
Catalogue: qt-def-dilatation-of-a-based-free-module. -/
theorem dilatationBasis_agreement {I V : Type*} [AddCommGroup V] [Module 𝒜 V]
    (e : Module.Basis I 𝒜 V) (a : I → Multiset ℕ+) (i : I) :
    (e.dilatationBasis a i : V) = (Module.Basis.span (dilatation_linearIndependent e a) i : V) := by
  rw [dilatationBasis_apply, Module.Basis.span_apply]

/-- At the edge `a(i) = 1` (the empty multiset), the preferred base of `V(a) = V` is `e` itself.
Catalogue: qt-def-dilatation-of-a-based-free-module. -/
theorem dilatationBasis_zero {I V : Type*} [AddCommGroup V] [Module 𝒜 V]
    (e : Module.Basis I 𝒜 V) (i : I) : (e.dilatationBasis 0 i : V) = e i := by
  rw [dilatationBasis_apply, Pi.zero_apply, Multiset.map_zero, Multiset.prod_zero, one_smul]

/-- On `ℤ[v^{±1}]` with its one-element basis and the factor `φ_1(q)`, the base vector of `V(a)`
is `v² - 1` itself, with the sign of the cyclotomic product (not `1 - v² = (1 - q)`).
Catalogue: qt-def-dilatation-of-a-based-free-module. -/
theorem dilatationBasis_singleton :
    ((Module.Basis.singleton Unit (LaurentPolynomial ℤ)).dilatationBasis (fun _ => {1}) () :
      LaurentPolynomial ℤ) = LaurentPolynomial.T 2 - 1 := by
  have h : ((Module.Basis.singleton Unit (LaurentPolynomial ℤ)).dilatationBasis (fun _ => {1}) () :
      LaurentPolynomial ℤ) = (({1} : Multiset ℕ+).map LaurentPolynomial.qCyclotomic).prod •
        Module.Basis.singleton Unit (LaurentPolynomial ℤ) () := by
    unfold Module.Basis.dilatationBasis
    exact congrArg Subtype.val (Module.Basis.span_apply _ ())
  rw [h, Module.Basis.singleton_apply, smul_eq_mul, mul_one, Multiset.map_singleton,
    Multiset.prod_singleton, qCyclotomic_one]

/-- The triple's last term carries the base of the dilatation by its own factors: on the triple
of `ℤ[v^{±1}]` with factor `φ_1(q)` the base vector is `v² - 1` (not `1 - v²`).
Catalogue: qt-def-dilatation-triple-algebraic-a-module-version. -/
theorem dilatationBasis_lineTriple :
    ((DilatationTriple.mk (Module.Basis.singleton Unit (LaurentPolynomial ℤ))
        fun _ => {1}).dilatationBasis () : LaurentPolynomial ℤ) = LaurentPolynomial.T 2 - 1 := by
  show ((Module.Basis.singleton Unit (LaurentPolynomial ℤ)).dilatationBasis (fun _ => {1}) () :
    LaurentPolynomial ℤ) = _
  exact dilatationBasis_singleton

/-- On the rank-one model `qPochhammerTriple`, `a(1) = φ_1(q) = q - 1` and the base vector at `1`
is `(q - 1) e(1)` (the source's `(q; q)_1 = 1 - q` up to the sign `-1`).
Catalogue: qt-def-dilatation-triple-algebraic-a-module-version. -/
theorem dilatationBasis_qPochhammerTriple_one :
    (qPochhammerTriple.dilatationBasis 1 : ℕ →₀ LaurentPolynomial ℤ) =
      Finsupp.single 1 (LaurentPolynomial.T 2 - 1) := by
  show (qPochhammerTriple.basis.dilatationBasis qPochhammerTriple.factors 1 :
    ℕ →₀ LaurentPolynomial ℤ) = _
  rw [dilatationBasis_apply, qPochhammerTriple_factors, qPochhammerIndices_one,
    Multiset.map_singleton, Multiset.prod_singleton, qCyclotomic_one, qPochhammerTriple_basis,
    Finsupp.smul_single, smul_eq_mul, mul_one]

/-- `Ã ⊗ V(a) ⊂ V(√a)`: the `Ã`-span of the `1 ⊗ x`, `x ∈ V(a)`, lies in `V(√a)`, since
`a(i) = (√a(i))²` in `Ã`. (`V(√a) ⊂ Ã ⊗ V` holds by construction.)
Catalogue: qt-def-dilatation-of-a-based-free-module. -/
theorem span_tmul_dilatation_le_sqrtDilatation {I V : Type*} [AddCommGroup V] [Module 𝒜 V]
    (e : Module.Basis I 𝒜 V) (a : I → Multiset ℕ+) :
    Submodule.span Ã ((fun x : V => (1 : Ã) ⊗ₜ[𝒜] x) '' (e.dilatation a)) ≤
      e.sqrtDilatation a := by
  have hsq : ∀ n, algebraMap 𝒜 Ã (LaurentPolynomial.qCyclotomic n) =
      CyclotomicSqrtExtension.sqrtCyclotomic n ^ 2 := fun n => by
    refine (Ideal.Quotient.eq.mpr ?_).symm
    exact Ideal.subset_span ⟨n, rfl⟩
  have hle : (e.dilatation a).map (TensorProduct.mk 𝒜 Ã V 1) ≤
      (e.sqrtDilatation a).restrictScalars 𝒜 := by
    rw [Module.Basis.dilatation, Submodule.map_span, Submodule.span_le]
    rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    have h1 : (1 : Ã) ⊗ₜ[𝒜] (((a i).map LaurentPolynomial.qCyclotomic).prod • e i) =
        ((a i).map CyclotomicSqrtExtension.sqrtCyclotomic).prod •
          (((a i).map CyclotomicSqrtExtension.sqrtCyclotomic).prod • ((1 : Ã) ⊗ₜ[𝒜] e i)) := by
      rw [← TensorProduct.smul_tmul, TensorProduct.smul_tmul', TensorProduct.smul_tmul']
      congr 1
      refine Eq.trans (Algebra.algebraMap_eq_smul_one _).symm ?_
      rw [smul_eq_mul, smul_eq_mul, mul_one, map_multiset_prod, Multiset.map_map, ← pow_two,
        ← Multiset.prod_map_pow]
      exact congrArg Multiset.prod (Multiset.map_congr rfl fun n _ => hsq n)
    show (1 : Ã) ⊗ₜ[𝒜] _ ∈ e.sqrtDilatation a
    rw [h1]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  rw [Submodule.span_le]
  rintro _ ⟨x, hx, rfl⟩
  exact hle ⟨x, hx, rfl⟩

end IntegralFormSanity

end

namespace HabiroLeIntegralFormRows

/-- The specialisation `v ↦ 1` of `ℤ[v^{±1}]` into the dual numbers over `ℤ/2`. -/
noncomputable def dualBase : LaurentPolynomial ℤ →+* DualNumber (ZMod 2) :=
  (algebraMap (ZMod 2) (DualNumber (ZMod 2))).comp IntegralFormSanity.evalTwoBase

/-- In the dual numbers over `ℤ/2`, `a + ε` is a square root of `a` for `a ∈ ℤ/2`. -/
theorem sq_add_eps (y : ZMod 2) :
    (algebraMap (ZMod 2) (DualNumber (ZMod 2)) y + DualNumber.eps) ^ 2 -
      algebraMap (ZMod 2) (DualNumber (ZMod 2)) y = 0 := by
  fin_cases y <;> ext <;> simp [pow_two] <;> decide

/-- The ring map `Ã → (ℤ/2)[ε]`, `v ↦ 1`, `t_n ↦ φ_n(1) + ε`. -/
noncomputable def dualEval : CyclotomicSqrtExtension →+* DualNumber (ZMod 2) :=
  Ideal.Quotient.lift _ (MvPolynomial.eval₂Hom dualBase
    fun n => dualBase (LaurentPolynomial.qCyclotomic n) + DualNumber.eps) fun x hx => by
    have hle : Ideal.span (Set.range CyclotomicSqrtExtension.rel) ≤
        RingHom.ker (MvPolynomial.eval₂Hom dualBase
        fun n => dualBase (LaurentPolynomial.qCyclotomic n) + DualNumber.eps) := by
      refine Ideal.span_le.mpr ?_
      rintro _ ⟨n, rfl⟩
      simpa [RingHom.mem_ker, CyclotomicSqrtExtension.rel, dualBase] using sq_add_eps _
    exact hle hx

/-- `Ã → (ℤ/2)[ε]` sends `√φ_1(q)` to `ε`. -/
theorem dualEval_sqrtCyclotomic_one :
    dualEval (CyclotomicSqrtExtension.sqrtCyclotomic 1) = DualNumber.eps := by
  simp [dualEval, CyclotomicSqrtExtension.sqrtCyclotomic, dualBase,
    IntegralFormSanity.qCyclotomic_one, IntegralFormSanity.evalTwoBase]

/-- `Ã → (ℤ/2)[ε]` sends the image of `φ_1(q)` to `0`. -/
theorem dualEval_algebraMap_qCyclotomic_one :
    dualEval (algebraMap (LaurentPolynomial ℤ) CyclotomicSqrtExtension
      (LaurentPolynomial.qCyclotomic 1)) = 0 := by
  show dualEval (Ideal.Quotient.mk _ (MvPolynomial.C _)) = 0
  simp [dualEval, dualBase, IntegralFormSanity.qCyclotomic_one, IntegralFormSanity.evalTwoBase]

end HabiroLeIntegralFormRows

section Singleton

/-- On `ℤ[v^{±1}]` with its one-element basis `e` and the factor `φ_1(q)`, the vector
`√φ_1(q) (1 ⊗ e)` lies in `V(√a)` but not in the `Ã`-span of `φ_1(q) (1 ⊗ e)`.
The proof's witness is the ring map `Ã → (ℤ/2)[ε]`, `v ↦ 1`, `t_n ↦ φ_n(1) + ε`.
Catalogue: qt-def-dilatation-of-a-based-free-module. -/
theorem sqrt_smul_mem_sqrtDilatation_singleton_not_mem_factor_span :
    CyclotomicSqrtExtension.sqrtCyclotomic 1 •
        TensorProduct.tmul (LaurentPolynomial ℤ) (1 : CyclotomicSqrtExtension)
          (Module.Basis.singleton Unit (LaurentPolynomial ℤ) ()) ∈
      (Module.Basis.singleton Unit (LaurentPolynomial ℤ)).sqrtDilatation
        (fun _ => ({1} : Multiset ℕ+)) ∧
    CyclotomicSqrtExtension.sqrtCyclotomic 1 •
        TensorProduct.tmul (LaurentPolynomial ℤ) (1 : CyclotomicSqrtExtension)
          (Module.Basis.singleton Unit (LaurentPolynomial ℤ) ()) ∉
      Submodule.span CyclotomicSqrtExtension (Set.range fun _ : Unit =>
        algebraMap (LaurentPolynomial ℤ) CyclotomicSqrtExtension
            (({1} : Multiset ℕ+).map LaurentPolynomial.qCyclotomic).prod •
          TensorProduct.tmul (LaurentPolynomial ℤ) (1 : CyclotomicSqrtExtension)
            (Module.Basis.singleton Unit (LaurentPolynomial ℤ) ())) := by
  refine ⟨Submodule.subset_span ⟨(), by simp⟩, fun h => ?_⟩
  simp only [Set.range_unique, Submodule.mem_span_singleton] at h
  obtain ⟨c, hc⟩ := h
  have := congrArg (TensorProduct.AlgebraTensorModule.rid (LaurentPolynomial ℤ)
    CyclotomicSqrtExtension CyclotomicSqrtExtension) hc
  simp only [map_smul, TensorProduct.AlgebraTensorModule.rid_tmul, one_smul,
    Multiset.map_singleton, Multiset.prod_singleton, Module.Basis.singleton_apply,
    smul_eq_mul, mul_one] at this
  have h2 := congrArg HabiroLeIntegralFormRows.dualEval this
  rw [map_mul, HabiroLeIntegralFormRows.dualEval_algebraMap_qCyclotomic_one,
    HabiroLeIntegralFormRows.dualEval_sqrtCyclotomic_one, mul_zero] at h2
  have h3 := congrArg TrivSqZeroExt.snd h2
  simp at h3

/-- On `ℤ[v^{±1}]` with its one-element basis `e` and the factor `φ_1(q)`, `1 ⊗ e` does not lie
in the middle term `V(√a)` of the dilatation triple.
Catalogue: qt-def-dilatation-triple-algebraic-a-module-version. -/
theorem one_tmul_not_mem_sqrtDilatation_singleton_triple :
    TensorProduct.tmul (LaurentPolynomial ℤ) (1 : CyclotomicSqrtExtension)
        (Module.Basis.singleton Unit (LaurentPolynomial ℤ) ()) ∉
      (DilatationTriple.mk (Module.Basis.singleton Unit (LaurentPolynomial ℤ))
        fun _ => ({1} : Multiset ℕ+)).sqrtDilatation := by
  show _ ∉ IntegralFormSanity.lineBasis.sqrtDilatation fun _ => {1}
  rw [Module.Basis.singleton_apply]
  exact IntegralFormSanity.one_tmul_not_mem_sqrtDilatation

end Singleton

namespace HabiroLeIntegralFormRows

open TensorProduct

/-- The third cyclotomic polynomial at `q = v²`: `φ_3(X) = X² + X + 1`, so
`φ_3(q) = q² + q + 1 = v⁴ + v² + 1` in `ℤ[v^{±1}]`.
A junk value (`0`, `1`), the value at `v` in place of `q` (`v² + v + 1`) or a shifted index
(`φ_4(q) = v⁴ + 1`) all differ from it.
Catalogue: qt-def-extension-ring-of-a-by-cyclotomic-square-roots. -/
theorem qCyclotomic_three :
    LaurentPolynomial.qCyclotomic 3 =
      LaurentPolynomial.T 4 + LaurentPolynomial.T 2 + (1 : LaurentPolynomial ℤ) := by
  have h3 : ((3 : ℕ+) : ℕ) = 3 := rfl
  have hc : Polynomial.cyclotomic 3 ℤ = Polynomial.X ^ 2 + Polynomial.X + 1 := by
    have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    rw [Polynomial.cyclotomic_prime ℤ 3]
    simp [Finset.sum_range_succ]
    ring
  rw [LaurentPolynomial.qCyclotomic, h3, hc]
  simp [LaurentPolynomial.T_pow]

/-- The ideal of relations in `ℤ[v^{±1}][t_1, t_2, …]`: it contains `t_1² - (v² - 1)` (the relation
`t_1² = φ_1(q)`) but not `t_1 - (v² - 1)`. The second half is seen through the ring map to the dual
numbers over `ℤ/2` (`v ↦ 1`, `t_n ↦ φ_n(1) + ε`), which kills every relation but sends
`t_1 - (v² - 1)` to `ε ≠ 0`. The zero ideal fails the first half; the whole ring, or relations
`t_n = φ_n(q)` without the square, fail the second.
Catalogue: qt-def-extension-ring-of-a-by-cyclotomic-square-roots. -/
theorem sq_sub_mem_rel_sub_not_mem_rel :
    MvPolynomial.X 1 ^ 2 - MvPolynomial.C (LaurentPolynomial.T 2 - 1) ∈
        Ideal.span (Set.range CyclotomicSqrtExtension.rel) ∧
      MvPolynomial.X 1 - MvPolynomial.C (LaurentPolynomial.T 2 - 1) ∉
        Ideal.span (Set.range CyclotomicSqrtExtension.rel) := by
  refine ⟨?_, fun h => ?_⟩
  · rw [← IntegralFormSanity.qCyclotomic_one]
    exact Ideal.subset_span ⟨1, rfl⟩
  · have h1 : MvPolynomial.eval₂Hom HabiroLeIntegralFormRows.dualBase
        (fun n => HabiroLeIntegralFormRows.dualBase (LaurentPolynomial.qCyclotomic n) +
          DualNumber.eps) (MvPolynomial.X 1 - MvPolynomial.C (LaurentPolynomial.T 2 - 1)) = 0 :=
      congrArg HabiroLeIntegralFormRows.dualEval (Ideal.Quotient.eq_zero_iff_mem.mpr h)
    have h2 : HabiroLeIntegralFormRows.dualBase (LaurentPolynomial.T 2 - 1) = 0 := by
      simp [HabiroLeIntegralFormRows.dualBase, IntegralFormSanity.evalTwoBase]
    rw [map_sub, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_X, MvPolynomial.eval₂_C,
      IntegralFormSanity.qCyclotomic_one, h2, zero_add, sub_zero] at h1
    exact absurd (congrArg TrivSqZeroExt.snd h1) (by simp)

/-- Two points of the ring `Ã` told apart: the classes of `t_1` and `t_3` differ. The ring map
`Ã → ℤ/2` (`v ↦ 1`, `t_n ↦ φ_n(1)`) sends `t_1` to `φ_1(1) = 0` and `t_3` to `φ_3(1) = 3 = 1`.
A collapsed ring (relations that make `1 = 0`, a one-point carrier) would identify them.
Catalogue: qt-def-extension-ring-of-a-by-cyclotomic-square-roots. -/
theorem mk_X_one_ne_mk_X_three :
    (Ideal.Quotient.mk (Ideal.span (Set.range CyclotomicSqrtExtension.rel))
        (MvPolynomial.X 1) : CyclotomicSqrtExtension) ≠
      Ideal.Quotient.mk (Ideal.span (Set.range CyclotomicSqrtExtension.rel))
        (MvPolynomial.X 3) := fun h => by
  have h1 := congrArg IntegralFormSanity.evalTwo h
  simp [IntegralFormSanity.evalTwo, IntegralFormSanity.qCyclotomic_one, qCyclotomic_three,
    IntegralFormSanity.evalTwoBase] at h1
  exact absurd h1 (by decide)

/-- The adjoined root at `n = 3` squares to `φ_3(q) = v⁴ + v² + 1` (`φ_3(X) = X² + X + 1` at `X = v²`). The value `0` or `1`, an index shift (`t_4² = v⁴ + 1`) and
a root of `φ_3(v)` in place of `φ_3(q)` all fail it.
Catalogue: qt-def-extension-ring-of-a-by-cyclotomic-square-roots. -/
theorem sqrtCyclotomic_three_sq :
    CyclotomicSqrtExtension.sqrtCyclotomic 3 ^ 2 =
      algebraMap (LaurentPolynomial ℤ) CyclotomicSqrtExtension
        (LaurentPolynomial.T 4 + LaurentPolynomial.T 2 + 1) := by
  rw [← qCyclotomic_three]
  change Ideal.Quotient.mk _ (MvPolynomial.X 3) ^ 2 = Ideal.Quotient.mk _ (MvPolynomial.C _)
  rw [← map_pow, Ideal.Quotient.eq]
  exact Ideal.subset_span ⟨3, rfl⟩

/-- The dilatation of the rank-two free module `ℤ[v^{±1}]²` with its standard basis `e_0, e_1` and
factors `a(0) = 1`, `a(1) = φ_1(q) = v² - 1`: `V(a)` contains `e_0` and `(v² - 1) e_1` but not
`(v - 1) e_1` (the `e_1`-coordinate of `V(a)` lies in `(v² - 1)`, which `v ↦ -1` sends to `0`
while `v - 1 ↦ -2`). `⊥` fails the first part, `⊤`, a dropped factor or `φ_1(v)` for `φ_1(q)`
the last.
Catalogue: qt-def-dilatation-of-a-based-free-module. -/
theorem dilatation_finTwo_mem_not_mem :
    Finsupp.single 0 1 ∈ (Finsupp.basisSingleOne : Module.Basis (Fin 2) (LaurentPolynomial ℤ)
        (Fin 2 →₀ LaurentPolynomial ℤ)).dilatation (![0, {1}] : Fin 2 → Multiset ℕ+) ∧
      Finsupp.single 1 (LaurentPolynomial.T 2 - 1) ∈ (Finsupp.basisSingleOne :
        Module.Basis (Fin 2) (LaurentPolynomial ℤ) (Fin 2 →₀ LaurentPolynomial ℤ)).dilatation
          (![0, {1}] : Fin 2 → Multiset ℕ+) ∧
      Finsupp.single 1 (LaurentPolynomial.T 1 - 1) ∉ (Finsupp.basisSingleOne :
        Module.Basis (Fin 2) (LaurentPolynomial ℤ) (Fin 2 →₀ LaurentPolynomial ℤ)).dilatation
          (![0, {1}] : Fin 2 → Multiset ℕ+) := by
  refine ⟨Submodule.subset_span ⟨0, by simp⟩,
    Submodule.subset_span ⟨1, by simp [IntegralFormSanity.qCyclotomic_one]⟩, fun h => ?_⟩
  have hle : ((Finsupp.basisSingleOne : Module.Basis (Fin 2) (LaurentPolynomial ℤ)
      (Fin 2 →₀ LaurentPolynomial ℤ)).dilatation (![0, {1}] : Fin 2 → Multiset ℕ+)).map
        (Finsupp.lapply 1) ≤ Submodule.span (LaurentPolynomial ℤ) {LaurentPolynomial.T 2 - 1} := by
    rw [Module.Basis.dilatation, Submodule.map_span, Submodule.span_le, Set.image_subset_iff,
      Set.range_subset_iff]
    intro i
    fin_cases i
    · simp
    · simp [IntegralFormSanity.qCyclotomic_one, Submodule.mem_span_singleton_self]
  have h1 := hle (Submodule.mem_map_of_mem h)
  rw [Finsupp.lapply_apply, Finsupp.single_eq_same, Submodule.mem_span_singleton] at h1
  obtain ⟨c, hc⟩ := h1
  have := congrArg IntegralFormSanity.evalNegOne hc
  simp [IntegralFormSanity.evalNegOne, LaurentPolynomial.eval₂_T] at this

/-- The last term of the dilatation triple on `ℤ[v^{±1}]²` with its standard basis and factors
`a(0) = φ_2(q) = v² + 1`, `a(1) = 1`: it contains `(v² + 1) e_0` and `e_1` but not `e_0` (the
`e_0`-coordinate lies in `(v² + 1)`, and `v ↦ 1` would give `2 c = 1` in `ℤ`). A last term that
ignores or drops the factors fails the last part; shifted indices (`φ_3(q)` for `φ_2(q)`) the first.
Catalogue: qt-def-dilatation-triple-algebraic-a-module-version. -/
theorem triple_dilatation_finTwo_mem_not_mem :
    Finsupp.single 0 (LaurentPolynomial.T 2 + 1) ∈ (DilatationTriple.mk Finsupp.basisSingleOne
        (![{2}, 0] : Fin 2 → Multiset ℕ+) :
          DilatationTriple (Fin 2) (Fin 2 →₀ LaurentPolynomial ℤ)).dilatation ∧
      Finsupp.single 1 1 ∈ (DilatationTriple.mk Finsupp.basisSingleOne
        (![{2}, 0] : Fin 2 → Multiset ℕ+) :
          DilatationTriple (Fin 2) (Fin 2 →₀ LaurentPolynomial ℤ)).dilatation ∧
      Finsupp.single 0 1 ∉ (DilatationTriple.mk Finsupp.basisSingleOne
        (![{2}, 0] : Fin 2 → Multiset ℕ+) :
          DilatationTriple (Fin 2) (Fin 2 →₀ LaurentPolynomial ℤ)).dilatation := by
  have h2 : LaurentPolynomial.qCyclotomic 2 = LaurentPolynomial.T 2 + 1 := by
    simp [LaurentPolynomial.qCyclotomic, Polynomial.cyclotomic_two]
  simp only [DilatationTriple.dilatation]
  refine ⟨Submodule.subset_span ⟨0, by simp [h2]⟩, Submodule.subset_span ⟨1, by simp⟩,
    fun h => ?_⟩
  have hle : ((Finsupp.basisSingleOne : Module.Basis (Fin 2) (LaurentPolynomial ℤ)
      (Fin 2 →₀ LaurentPolynomial ℤ)).dilatation (![{2}, 0] : Fin 2 → Multiset ℕ+)).map
        (Finsupp.lapply 0) ≤ Submodule.span (LaurentPolynomial ℤ) {LaurentPolynomial.T 2 + 1} := by
    rw [Module.Basis.dilatation, Submodule.map_span, Submodule.span_le, Set.image_subset_iff,
      Set.range_subset_iff]
    intro i
    fin_cases i
    · simp [h2, Submodule.mem_span_singleton_self]
    · simp
  have h1 := hle (Submodule.mem_map_of_mem h)
  rw [Finsupp.lapply_apply, Finsupp.single_eq_same, Submodule.mem_span_singleton] at h1
  obtain ⟨c, hc⟩ := h1
  have := congrArg IntegralFormSanity.evalOne hc
  simp [IntegralFormSanity.evalOne, LaurentPolynomial.eval₂_T] at this
  omega

/-- `V(√a)` for `ℤ[v^{±1}]²` with its standard basis and factors `a(0) = 1`, `a(1) = φ_1(q)`:
it contains `1 ⊗ e_0` and `√φ_1(q) (1 ⊗ e_1)` but not `1 ⊗ e_1` (the `e_1`-coordinate of `V(√a)`
lies in the ideal `(t_1)` of `Ã`, and `Ã → ℤ/2` sends `t_1` to `0`). `⊥` fails the first parts;
`⊤`, a dropped root, or `a(i)` in place of `√a(i)` (then `t_1 (1 ⊗ e_1)` is not reached) fail.
Catalogue: qt-def-dilatation-of-a-based-free-module. -/
theorem sqrtDilatation_finTwo_mem_not_mem :
    (1 : CyclotomicSqrtExtension) ⊗ₜ[LaurentPolynomial ℤ] Finsupp.single (0 : Fin 2) 1 ∈
        (Finsupp.basisSingleOne : Module.Basis (Fin 2) (LaurentPolynomial ℤ)
          (Fin 2 →₀ LaurentPolynomial ℤ)).sqrtDilatation (![0, {1}] : Fin 2 → Multiset ℕ+) ∧
      CyclotomicSqrtExtension.sqrtCyclotomic 1 •
          ((1 : CyclotomicSqrtExtension) ⊗ₜ[LaurentPolynomial ℤ] Finsupp.single (1 : Fin 2) 1) ∈
        (Finsupp.basisSingleOne : Module.Basis (Fin 2) (LaurentPolynomial ℤ)
          (Fin 2 →₀ LaurentPolynomial ℤ)).sqrtDilatation (![0, {1}] : Fin 2 → Multiset ℕ+) ∧
      (1 : CyclotomicSqrtExtension) ⊗ₜ[LaurentPolynomial ℤ] Finsupp.single (1 : Fin 2) 1 ∉
        (Finsupp.basisSingleOne : Module.Basis (Fin 2) (LaurentPolynomial ℤ)
          (Fin 2 →₀ LaurentPolynomial ℤ)).sqrtDilatation (![0, {1}] : Fin 2 → Multiset ℕ+) := by
  refine ⟨Submodule.subset_span ⟨0, by simp⟩, Submodule.subset_span ⟨1, by simp⟩, fun h => ?_⟩
  have hle : ((Finsupp.basisSingleOne : Module.Basis (Fin 2) (LaurentPolynomial ℤ)
      (Fin 2 →₀ LaurentPolynomial ℤ)).sqrtDilatation (![0, {1}] : Fin 2 → Multiset ℕ+)).map
        ((AlgebraTensorModule.rid (LaurentPolynomial ℤ) CyclotomicSqrtExtension
          CyclotomicSqrtExtension).toLinearMap ∘ₗ
            LinearMap.baseChange CyclotomicSqrtExtension (Finsupp.lapply 1)) ≤
      Submodule.span CyclotomicSqrtExtension {CyclotomicSqrtExtension.sqrtCyclotomic 1} := by
    rw [Module.Basis.sqrtDilatation, Submodule.map_span, Submodule.span_le, Set.image_subset_iff,
      Set.range_subset_iff]
    intro i
    fin_cases i
    · simp
    · simp [Submodule.mem_span_singleton_self]
  have h1 := hle (Submodule.mem_map_of_mem h)
  simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.baseChange_tmul,
    Finsupp.lapply_apply, Finsupp.single_eq_same, LinearEquiv.coe_coe,
    AlgebraTensorModule.rid_tmul, one_smul, Submodule.mem_span_singleton] at h1
  obtain ⟨c, hc⟩ := h1
  have := congrArg IntegralFormSanity.evalTwo hc
  simp [IntegralFormSanity.evalTwo_sqrtCyclotomic_one] at this

/-- The middle term of the dilatation triple on `ℤ[v^{±1}]²` with its standard basis and factors
`a(0) = φ_1(q)`, `a(1) = 1`: it contains `√φ_1(q) (1 ⊗ e_0)` and `1 ⊗ e_1` but not `1 ⊗ e_0` (the
`e_0`-coordinate lies in `(t_1)`, sent to `0` by `Ã → ℤ/2`). A middle term that ignores the
factors fails the last part; one that uses `a(i)` for `√a(i)` fails the first.
Catalogue: qt-def-dilatation-triple-algebraic-a-module-version. -/
theorem triple_sqrtDilatation_finTwo_mem_not_mem :
    CyclotomicSqrtExtension.sqrtCyclotomic 1 •
          ((1 : CyclotomicSqrtExtension) ⊗ₜ[LaurentPolynomial ℤ] Finsupp.single (0 : Fin 2) 1) ∈
        (DilatationTriple.mk Finsupp.basisSingleOne (![{1}, 0] : Fin 2 → Multiset ℕ+) :
          DilatationTriple (Fin 2) (Fin 2 →₀ LaurentPolynomial ℤ)).sqrtDilatation ∧
      (1 : CyclotomicSqrtExtension) ⊗ₜ[LaurentPolynomial ℤ] Finsupp.single (1 : Fin 2) 1 ∈
        (DilatationTriple.mk Finsupp.basisSingleOne (![{1}, 0] : Fin 2 → Multiset ℕ+) :
          DilatationTriple (Fin 2) (Fin 2 →₀ LaurentPolynomial ℤ)).sqrtDilatation ∧
      (1 : CyclotomicSqrtExtension) ⊗ₜ[LaurentPolynomial ℤ] Finsupp.single (0 : Fin 2) 1 ∉
        (DilatationTriple.mk Finsupp.basisSingleOne (![{1}, 0] : Fin 2 → Multiset ℕ+) :
          DilatationTriple (Fin 2) (Fin 2 →₀ LaurentPolynomial ℤ)).sqrtDilatation := by
  simp only [DilatationTriple.sqrtDilatation]
  refine ⟨Submodule.subset_span ⟨0, by simp⟩, Submodule.subset_span ⟨1, by simp⟩, fun h => ?_⟩
  have hle : ((Finsupp.basisSingleOne : Module.Basis (Fin 2) (LaurentPolynomial ℤ)
      (Fin 2 →₀ LaurentPolynomial ℤ)).sqrtDilatation (![{1}, 0] : Fin 2 → Multiset ℕ+)).map
        ((AlgebraTensorModule.rid (LaurentPolynomial ℤ) CyclotomicSqrtExtension
          CyclotomicSqrtExtension).toLinearMap ∘ₗ
            LinearMap.baseChange CyclotomicSqrtExtension (Finsupp.lapply 0)) ≤
      Submodule.span CyclotomicSqrtExtension {CyclotomicSqrtExtension.sqrtCyclotomic 1} := by
    rw [Module.Basis.sqrtDilatation, Submodule.map_span, Submodule.span_le, Set.image_subset_iff,
      Set.range_subset_iff]
    intro i
    fin_cases i
    · simp [Submodule.mem_span_singleton_self]
    · simp
  have h1 := hle (Submodule.mem_map_of_mem h)
  simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.baseChange_tmul,
    Finsupp.lapply_apply, Finsupp.single_eq_same, LinearEquiv.coe_coe,
    AlgebraTensorModule.rid_tmul, one_smul, Submodule.mem_span_singleton] at h1
  obtain ⟨c, hc⟩ := h1
  have := congrArg IntegralFormSanity.evalTwo hc
  simp [IntegralFormSanity.evalTwo_sqrtCyclotomic_one] at this

end HabiroLeIntegralFormRows

