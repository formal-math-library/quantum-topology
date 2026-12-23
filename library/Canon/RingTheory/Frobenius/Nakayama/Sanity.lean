import Canon.RingTheory.Frobenius.Nakayama
import Mathlib.Algebra.MonoidAlgebra.Grading
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Matrix.Notation
import Canon.CategoryTheory.Monoidal.Frobenius
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Mathlib.Data.Matrix.Basis

open TensorProduct MulOpposite

namespace NakayamaSanity

/-- The ring of `2 × 2` rational matrices. -/
abbrev M2 : Type := Matrix (Fin 2) (Fin 2) ℚ

/-- The linear functional `M ↦ M₀₀` on `2 × 2` matrices. -/
def entry00 : Module.Dual ℚ M2 where
  toFun M := M 0 0
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The 3-cycle `0 ↦ 1 ↦ 2 ↦ 0` of `Fin 3`. -/
def cyc : Equiv.Perm (Fin 3) := ⟨![1, 2, 0], ![2, 0, 1], by decide, by decide⟩

/-- The algebra automorphism `x ↦ x ∘ cyc⁻¹` of `ℚ³`; it sends `e₀` to `e₁`. -/
def rot : (Fin 3 → ℚ) ≃ₐ[ℚ] (Fin 3 → ℚ) := AlgEquiv.piCongrLeft' ℚ (fun _ => ℚ) cyc

/-- The comultiplication `Δ x = x ⊗ 2` on `ℚ`. -/
def twiceComul : ℚ →ₗ[ℚ] ℚ ⊗[ℚ] ℚ := (TensorProduct.mk ℚ ℚ ℚ).flip 2

/-- The ground field `ℚ` is a commutative `ℚ`-algebra, also in the source's form
`μ ∘ τ = μ`.
Catalogue: qt-def-commutative-algebra. -/
theorem commutative_self : IsMulCommutative ℚ ∧
    LinearMap.mul' ℚ ℚ ∘ₗ (TensorProduct.comm ℚ ℚ ℚ).toLinearMap = LinearMap.mul' ℚ ℚ :=
  ⟨inferInstance, TensorProduct.ext' fun x y => by simp [mul_comm]⟩

/-- Non-instance: `2 × 2` rational matrices are not commutative, since
`(E₀₁ E₁₀)₀₀ = 1 ≠ 0 = (E₁₀ E₀₁)₀₀`.
Catalogue: qt-def-commutative-algebra. -/
theorem not_isMulCommutative_matrix : ¬ IsMulCommutative M2 := fun h => by
  have h1 := congrFun (congrFun
    (isMulCommutative_iff.1 h (!![0, 1; 0, 0] : M2) !![0, 0; 1, 0]) 0) 0
  simp at h1

/-- A finitely generated projective module (here `ℤ²`) is reflexive.
Catalogue: qt-def-reflexive-module. -/
theorem reflexive_int_two : Module.IsReflexive ℤ (Fin 2 → ℤ) := inferInstance

/-- Non-instance: `ℚ` is not a reflexive `ℤ`-module. Every `ℤ`-linear `f : ℚ → ℤ` is zero
(`f q = n f(q / n)` is divisible by every `n ≥ 1`), so `ℚ → ℚ**` sends `1` to `0`.
Catalogue: qt-def-reflexive-module. -/
theorem not_isReflexive_int_rat : ¬ Module.IsReflexive ℤ ℚ := fun h => by
  have hf : ∀ f : Module.Dual ℤ ℚ, f = 0 := fun f => LinearMap.ext fun q => by
    have hn : ((2 * (f q).natAbs + 1 : ℕ) : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.2 (Nat.succ_ne_zero _)
    have hq : ((2 * (f q).natAbs + 1 : ℕ) : ℤ) • (q / (2 * (f q).natAbs + 1 : ℕ)) = q := by
      rw [zsmul_eq_mul, Int.cast_natCast]
      field_simp
    have hd : ((2 * (f q).natAbs + 1 : ℕ) : ℤ) ∣ f q :=
      ⟨f (q / (2 * (f q).natAbs + 1 : ℕ)), by
        conv_lhs => rw [← hq]
        rw [map_zsmul, smul_eq_mul]⟩
    exact Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd (by rw [Int.natAbs_natCast]; omega)
  exact one_ne_zero (h.bijective_dual_eval'.1 (a₁ := (1 : ℚ)) (a₂ := 0)
    (LinearMap.ext fun f => by simp [hf f]))

/-- An algebra graded by a finite index set is automatically finite.
Catalogue: qt-def-finite-algebra. -/
theorem hasFiniteSupport_of_finite {ι R A : Type*} [DecidableEq ι] [AddMonoid ι] [Finite ι]
    [CommSemiring R] [Semiring A] [Algebra R A] (𝒜 : ι → Submodule R A) [GradedAlgebra 𝒜] :
    GradedAlgebra.HasFiniteSupport 𝒜 :=
  Set.toFinite _

/-- Non-instance: the Laurent polynomials `ℚ[ℤ]`, graded by degree, are not finite; every
component is one-dimensional.
Catalogue: qt-def-finite-algebra. -/
theorem not_hasFiniteSupport_laurent :
    ¬ GradedAlgebra.HasFiniteSupport
      (AddMonoidAlgebra.grade ℚ : ℤ → Submodule ℚ (AddMonoidAlgebra ℚ ℤ)) := fun h =>
  Set.infinite_univ (h.subset fun i _ hi => by
    have h1 := AddMonoidAlgebra.single_mem_grade i (1 : ℚ)
    rw [hi, Submodule.zero_eq_bot, Submodule.mem_bot, AddMonoidAlgebra.single_eq_zero] at h1
    exact one_ne_zero h1)

/-- Left action on the correct side: `(E₁₀ · f)(E₀₁) = f(E₀₁ E₁₀) = f(E₀₀) = 1` for
`f = (·)₀₀`. The wrong-sided `f(E₁₀ E₀₁) = f(E₁₁)` is `0`.
Catalogue: qt-def-k-dual-of-an-algebra-as-an-a-a-bimodule. -/
theorem dualBimodule_smul_entry :
    (Algebra.DualBimodule.ofDual ℚ M2).symm
      ((!![0, 0; 1, 0] : M2) • Algebra.DualBimodule.ofDual ℚ M2 entry00) !![0, 1; 0, 0] = 1 := by
  rw [Algebra.DualBimodule.ofDual_symm_smul, LinearEquiv.symm_apply_apply]
  show (!![0, 1; 0, 0] * !![0, 0; 1, 0] : M2) 0 0 = 1
  simp

/-- Right action on the correct side: `(f · E₀₁)(E₁₀) = f(E₀₁ E₁₀) = 1` for `f = (·)₀₀`.
Catalogue: qt-def-k-dual-of-an-algebra-as-an-a-a-bimodule. -/
theorem dualBimodule_op_smul_entry :
    (Algebra.DualBimodule.ofDual ℚ M2).symm
      (op (!![0, 1; 0, 0] : M2) • Algebra.DualBimodule.ofDual ℚ M2 entry00) !![0, 0; 1, 0] = 1 := by
  rw [Algebra.DualBimodule.ofDual_symm_op_smul, LinearEquiv.symm_apply_apply]
  show (!![0, 1; 0, 0] * !![0, 0; 1, 0] : M2) 0 0 = 1
  simp

/-- `Â^A` for every commutative ring `k` (the right `k`-tower on `Â` is what makes it a
bimodule): the trace of `n × n` matrices is invariant,
`(a · tr)(x) = tr(x a) = tr(a x) = (tr · a)(x)`.
Catalogue: qt-def-k-dual-of-an-algebra-as-an-a-a-bimodule. -/
theorem trace_mem_bimoduleInvariants_dualBimodule (k n : Type*) [CommRing k] [Fintype n]
    [DecidableEq n] :
    Algebra.DualBimodule.ofDual k (Matrix n n k) (Matrix.traceLinearMap n k k) ∈
      Submodule.bimoduleInvariants k (Matrix n n k) (Algebra.DualBimodule k (Matrix n n k)) := by
  show ∀ a : Matrix n n k, a • _ = op a • _
  intro a
  apply (Algebra.DualBimodule.ofDual k (Matrix n n k)).symm.injective
  refine LinearMap.ext fun x => ?_
  rw [Algebra.DualBimodule.ofDual_symm_smul, Algebra.DualBimodule.ofDual_symm_op_smul,
    LinearEquiv.symm_apply_apply]
  exact Matrix.trace_mul_comm x a

/-- `Â` of the two-dimensional algebra `ℚ × ℚ` is two-dimensional over `ℚ`.
Catalogue: qt-def-k-dual-of-an-algebra-as-an-a-a-bimodule. -/
theorem finrank_dualBimodule_prod : Module.finrank ℚ (Algebra.DualBimodule ℚ (ℚ × ℚ)) = 2 := by
  rw [← LinearEquiv.finrank_eq (Algebra.DualBimodule.ofDual ℚ (ℚ × ℚ)), Subspace.dual_finrank_eq,
    Module.finrank_prod, Module.finrank_self]

/-- Degenerate case `A = k`: over a field, `Â = Hom_k(k, k)` is one-dimensional, computed through
the `k`-linear equivalence `ofDual` (the `k`-action on `Â` is the one the `A`-action restricts to).
Catalogue: qt-def-k-dual-of-an-algebra-as-an-a-a-bimodule. -/
theorem finrank_dualBimodule_self (k : Type*) [Field k] :
    Module.finrank k (Algebra.DualBimodule k k) = 1 := by
  rw [← LinearEquiv.finrank_eq (Algebra.DualBimodule.ofDual k k), Subspace.dual_finrank_eq,
    Module.finrank_self]

/-- On `ℚ³` as a right module over itself, twisting by `rot` makes `e₀` act on `1` as
`1 · rot(e₀) = e₁`. The untwisted action gives `e₀` and `rot⁻¹` gives `e₂`.
Catalogue: qt-def-twist-of-a-module-by-an-automorphism. -/
theorem twist_rot_smul :
    op (Pi.single 0 1 : Fin 3 → ℚ) • Module.Twist.of rot (Fin 3 → ℚ) 1 =
      Module.Twist.of rot (Fin 3 → ℚ) (Pi.single 1 1) := by
  rw [Module.Twist.op_smul_of]
  congr 1
  ext i
  fin_cases i <;> simp [rot, cyc]

/-- Twisting twice by `rot`: `e₀` acts on `1` as `rot(rot(e₀)) = e₂`.
Catalogue: qt-def-twist-of-a-module-by-an-automorphism. -/
theorem twist_rot_twist_rot_smul :
    op (Pi.single 0 1 : Fin 3 → ℚ) •
        Module.Twist.of rot _ (Module.Twist.of rot (Fin 3 → ℚ) 1) =
      Module.Twist.of rot _ (Module.Twist.of rot (Fin 3 → ℚ) (Pi.single 2 1)) := by
  rw [Module.Twist.op_smul_of, Module.Twist.op_smul_of]
  congr 2
  ext i
  fin_cases i <;> simp [rot, cyc]

/-- The regular bimodule `ℚ³` twisted by `rot` (left action regular, right action through `rot`)
is a bimodule, and `1` is not invariant in it: `e₀ · 1 = e₀` but `1 ·_rot e₀ = e₁`. Untwisted,
`1` is invariant.
Catalogue: qt-def-twist-of-a-module-by-an-automorphism. -/
theorem one_not_mem_bimoduleInvariants_twist_rot :
    Module.Twist.of rot (Fin 3 → ℚ) 1 ∉
      Submodule.bimoduleInvariants ℚ (Fin 3 → ℚ) (Module.Twist rot (Fin 3 → ℚ)) := fun h => by
  have h1 := (show ∀ a : Fin 3 → ℚ, a • Module.Twist.of rot (Fin 3 → ℚ) 1 =
    op a • Module.Twist.of rot (Fin 3 → ℚ) 1 from h) (Pi.single 0 1)
  rw [Module.Twist.op_smul_of] at h1
  have h2 := congrFun (show (Pi.single 0 1 * 1 : Fin 3 → ℚ) =
    op (rot (Pi.single 0 1)) • (1 : Fin 3 → ℚ) from h1) 0
  simp [rot, cyc] at h2

/-- In the regular bimodule of `2 × 2` matrices the unit is invariant (`a 1 = 1 a`).
Catalogue: qt-not-invariant-submodule-of-a-bimodule. -/
theorem one_mem_bimoduleInvariants : (1 : M2) ∈ Submodule.bimoduleInvariants ℚ M2 M2 := by
  show ∀ a : M2, a • (1 : M2) = op a • (1 : M2)
  intro a
  rw [smul_eq_mul, op_smul_eq_mul, mul_one, one_mul]

/-- Non-instance: `E₀₁` is not invariant, since `E₁₀ E₀₁ = E₁₁ ≠ E₀₀ = E₀₁ E₁₀`.
Catalogue: qt-not-invariant-submodule-of-a-bimodule. -/
theorem e01_not_mem_bimoduleInvariants :
    (!![0, 1; 0, 0] : M2) ∉ Submodule.bimoduleInvariants ℚ M2 M2 := fun h => by
  have h1 := congrFun (congrFun
    ((show ∀ a : M2, a • (!![0, 1; 0, 0] : M2) = op a • (!![0, 1; 0, 0] : M2) from h)
      !![0, 0; 1, 0]) 1) 1
  simp at h1

/-- Over `ZMod 2` with `X = id`, `ker 2X = ⊤` (while `ker X = ⊥`).
Catalogue: qt-not-notation-ker-2x-m. -/
theorem kerTwoMul_id_zmod_two :
    Module.End.kerTwoMul (LinearMap.id : Module.End (ZMod 2) (ZMod 2)) = ⊤ := by
  have key : ∀ s : ZMod 2, (2 : ℕ) • s = 0 := by decide
  refine eq_top_iff.2 fun t _ => ?_
  rw [Module.End.kerTwoMul, LinearMap.mem_ker, LinearMap.smul_apply, LinearMap.id_apply]
  exact key t

/-- Over `ℤ` with `X = id`, `ker 2X = ⊥`.
Catalogue: qt-not-notation-ker-2x-m. -/
theorem kerTwoMul_id_int : Module.End.kerTwoMul (LinearMap.id : Module.End ℤ ℤ) = ⊥ := by
  refine eq_bot_iff.2 fun t ht => ?_
  rw [Module.End.kerTwoMul, LinearMap.mem_ker, LinearMap.smul_apply, LinearMap.id_apply] at ht
  simpa using ht

/-- `Σᵢ λᵢ F` for `F = x₀ + x₁` and `λ = (2, 3)` is `2 x₀ + 3 x₁`, so it is `5` at `(1, 1)`
(`(Σᵢ λᵢ) F` would give `10`).
Catalogue: qt-not-scalar-weighted-diagonal-map-shorthand. -/
theorem weightedPrecomp_sum :
    LinearMap.weightedPrecomp (k := ℚ) (I := Fin 2) (W := fun _ => ℚ) (N := ℚ)
      (LinearMap.proj (R := ℚ) (φ := fun _ : Fin 2 => ℚ) 0 +
        LinearMap.proj (R := ℚ) (φ := fun _ : Fin 2 => ℚ) 1) ![2, 3] ![1, 1] = 5 := by
  norm_num [LinearMap.weightedPrecomp]

/-- `Σᵢ λᵢ F` for the diagonal inclusion `F x = (x, x)` and `λ = (2, 3)` sends `1` to `(2, 3)`.
Catalogue: qt-not-scalar-weighted-diagonal-map-shorthand. -/
theorem weightedPostcomp_diag :
    LinearMap.weightedPostcomp
      (LinearMap.pi fun _ => LinearMap.id : ℚ →ₗ[ℚ] Fin 2 → ℚ) ![2, 3] 1 = ![2, 3] := by
  ext i
  fin_cases i <;> simp [LinearMap.weightedPostcomp]

/-- For a coassociative bimodule comultiplication, separability (`m ∘ Δ` bijective) is
equivalent to invertibility of `u = m Δ(1)`.
Catalogue: qt-def-separable-algebra-3. -/
theorem isSeparableFrobeniusComul_iff_isUnit {k A : Type*} [CommRing k] [Ring A] [Algebra k A]
    (Δ : A →ₗ[k] A ⊗[k] A)
    (hc : (TensorProduct.assoc k A A A).toLinearMap ∘ₗ Δ.rTensor A ∘ₗ Δ = Δ.lTensor A ∘ₗ Δ)
    (hl : ∀ x y : A, Δ (x * y) = (x ⊗ₜ[k] (1 : A)) * Δ y)
    (hr : ∀ x y : A, Δ (x * y) = Δ x * ((1 : A) ⊗ₜ[k] y)) :
    Algebra.IsSeparableFrobeniusComul k A Δ ↔ IsUnit (LinearMap.mul' k A (Δ 1)) := by
  have hL : ∀ x : A, LinearMap.mul' k A (Δ x) = x * LinearMap.mul' k A (Δ 1) := fun x => by
    rw [← mul_one x, hl, mul_one]
    induction Δ 1 using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => simp [mul_assoc]
    | add s t hs ht => rw [mul_add, map_add, hs, ht, map_add, mul_add]
  have hR : ∀ x : A, LinearMap.mul' k A (Δ x) = LinearMap.mul' k A (Δ 1) * x := fun x => by
    rw [← one_mul x, hr, one_mul]
    induction Δ 1 using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => simp [mul_assoc]
    | add s t hs ht => rw [add_mul, map_add, hs, ht, map_add, add_mul]
  constructor
  · intro h
    obtain ⟨y, hy⟩ := h.bijective_mul'_comp.2 1
    have hy' : LinearMap.mul' k A (Δ y) = 1 := hy
    exact ⟨⟨_, y, by rw [← hR, hy'], by rw [← hL, hy']⟩, rfl⟩
  · rintro ⟨v, hv⟩
    refine ⟨hc, hl, hr, fun x y hxy => ?_, fun y => ⟨y * ↑v⁻¹, ?_⟩⟩
    · have hxy' : LinearMap.mul' k A (Δ x) = LinearMap.mul' k A (Δ y) := hxy
      rw [hL x, hL y, ← hv] at hxy'
      exact v.isUnit.mul_right_cancel hxy'
    · change LinearMap.mul' k A (Δ (y * ↑v⁻¹)) = y
      rw [hL (y * ↑v⁻¹), ← hv, Units.inv_mul_cancel_right]

/-- `Δ x = x ⊗ 2` on `ℚ` is a separable Frobenius comultiplication with `u = m Δ(1) = 2 ≠ 1`, so
separable is weaker than special (`u = 1`).
Catalogue: qt-def-separable-algebra-3. -/
theorem twiceComul_isSeparable :
    Algebra.IsSeparableFrobeniusComul ℚ ℚ twiceComul ∧ LinearMap.mul' ℚ ℚ (twiceComul 1) ≠ 1 := by
  have hm : ∀ x : ℚ, (LinearMap.mul' ℚ ℚ ∘ₗ twiceComul) x = x * 2 := fun x => by
    simp [twiceComul]
  refine ⟨⟨LinearMap.ext_ring ?_, fun x y => ?_, fun x y => ?_, ⟨fun x y hxy => ?_, fun y => ?_⟩⟩,
    ?_⟩
  · simp [twiceComul]
  · simp [twiceComul, Algebra.TensorProduct.tmul_mul_tmul]
  · simp only [twiceComul, LinearMap.flip_apply, TensorProduct.mk_apply,
      Algebra.TensorProduct.tmul_mul_tmul, mul_one]
    rw [mul_comm x y, ← smul_eq_mul y x, TensorProduct.smul_tmul, smul_eq_mul, mul_comm y 2]
  · rw [hm, hm] at hxy
    exact mul_right_cancel₀ two_ne_zero hxy
  · exact ⟨y / 2, by rw [hm, div_mul_cancel₀ y two_ne_zero]⟩
  · simp [twiceComul]

/-- Non-instance: the zero comultiplication on `ℚ` is not separable.
Catalogue: qt-def-separable-algebra-3. -/
theorem not_isSeparable_zero : ¬ Algebra.IsSeparableFrobeniusComul ℚ ℚ 0 := fun h =>
  one_ne_zero (h.bijective_mul'_comp.1 (a₁ := (1 : ℚ)) (a₂ := 0) (by simp))

namespace MatrixComulPrep

open Matrix

variable {n : Type*} [Fintype n] [DecidableEq n] {k : Type*} [CommRing k]

/-- The comultiplication `Δ(x) = Σᵢⱼ x Eᵢⱼ ⊗ Eⱼᵢ` on `M_n(k)`. -/
def matrixComul : Matrix n n k →ₗ[k] Matrix n n k ⊗[k] Matrix n n k :=
  ∑ i, ∑ j, (TensorProduct.mk k _ _).flip (single j i (1 : k)) ∘ₗ
    LinearMap.mulRight k (single i j (1 : k))

theorem matrixComul_apply (x : Matrix n n k) :
    matrixComul x = ∑ i, ∑ j, (x * single i j (1 : k)) ⊗ₜ[k] single j i (1 : k) := by
  simp [matrixComul, LinearMap.sum_apply]

theorem single_mul_single' (a b i j : n) (c d : k) :
    single a b c * single i j d = if b = i then single a j (c * d) else 0 := by
  split_ifs with h
  · subst h; simp
  · exact Matrix.single_mul_single_of_ne c a b i h d

omit [Fintype n] in
theorem single_tmul_single (a j b : n) (c : k) :
    single a j c ⊗ₜ[k] single j b (1 : k) = single a j (1 : k) ⊗ₜ[k] single j b c := by
  have h₁ : single a j c = c • single a j (1 : k) := by simp
  have h₂ : single j b c = c • single j b (1 : k) := by simp
  rw [h₁, h₂, smul_tmul]

theorem matrixComul_single (a b : n) (c : k) :
    matrixComul (single a b c) = ∑ j, single a j c ⊗ₜ[k] single j b (1 : k) := by
  simp [matrixComul_apply, single_mul_single', ite_tmul, Finset.sum_ite_irrel]

/-- The Casimir element `Ω = Σᵢⱼ Eᵢⱼ ⊗ Eⱼᵢ` satisfies `(y ⊗ 1) Ω = Ω (1 ⊗ y)`. -/
theorem casimir_comm (y : Matrix n n k) :
    ∑ i, ∑ j, (y * single i j (1 : k)) ⊗ₜ[k] single j i (1 : k) =
      ∑ i, ∑ j, single i j (1 : k) ⊗ₜ[k] (single j i (1 : k) * y) := by
  induction y using Matrix.induction_on' with
  | h_zero => simp
  | h_add p q hp hq =>
    simp only [add_mul, mul_add, add_tmul, tmul_add, Finset.sum_add_distrib, hp, hq]
  | h_std_basis a b c =>
    simp [single_mul_single', ite_tmul, tmul_ite, Finset.sum_ite_irrel, single_tmul_single]

/-- `Δ` is coassociative. -/
theorem matrixComul_coassoc :
    (TensorProduct.assoc k _ _ _).toLinearMap ∘ₗ (matrixComul (n := n) (k := k)).rTensor _ ∘ₗ
      matrixComul = matrixComul.lTensor _ ∘ₗ matrixComul := by
  refine LinearMap.ext fun x => ?_
  induction x using Matrix.induction_on' with
  | h_zero => simp
  | h_add p q hp hq => simp only [map_add, hp, hq]
  | h_std_basis a b c =>
    simp only [LinearMap.comp_apply, matrixComul_single, map_sum, LinearMap.rTensor_tmul,
      LinearMap.lTensor_tmul, sum_tmul, tmul_sum, LinearEquiv.coe_coe, assoc_tmul]
    exact Finset.sum_comm

/-- `Δ(xy) = (x ⊗ 1) Δ(y)`. -/
theorem matrixComul_mul_left (x y : Matrix n n k) :
    matrixComul (x * y) = (x ⊗ₜ[k] (1 : Matrix n n k)) * matrixComul y := by
  simp [matrixComul_apply, Finset.mul_sum, Algebra.TensorProduct.tmul_mul_tmul, mul_assoc]

/-- `Δ(xy) = Δ(x) (1 ⊗ y)`. -/
theorem matrixComul_mul_right (x y : Matrix n n k) :
    matrixComul (x * y) = matrixComul x * ((1 : Matrix n n k) ⊗ₜ[k] y) := by
  have h := congrArg ((x ⊗ₜ[k] (1 : Matrix n n k)) * ·) (casimir_comm y)
  simp only [Finset.mul_sum, Algebra.TensorProduct.tmul_mul_tmul, one_mul] at h
  simp only [matrixComul_apply, Finset.sum_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one,
    mul_assoc, h]

/-- `m ∘ Δ = n · id`. -/
theorem mul'_matrixComul (x : Matrix n n k) :
    LinearMap.mul' k (Matrix n n k) (matrixComul x) = (Fintype.card n : k) • x := by
  simp [matrixComul_apply, mul_assoc, ← Finset.mul_sum, sum_single_one]
  rw [Nat.cast_smul_eq_nsmul, nsmul_eq_mul]

end MatrixComulPrep

/-- `A^k = A` for a `k`-algebra `A`: every element commutes with the scalars `c • 1`. -/
theorem mem_centralizer_smul_one (k : Type*) {A : Type*} [CommRing k] [Ring A] [Algebra k A]
    (x : A) : x ∈ Subring.centralizer (Set.range fun b : k => b • (1 : A)) := by
  rw [Subring.mem_centralizer_iff]
  rintro _ ⟨b, rfl⟩
  rw [smul_one_mul, mul_smul_one]

/-- `(M_n(K), Δ)` with `Δ(x) = Σᵢⱼ x Eᵢⱼ ⊗ Eⱼᵢ` is separable when `n` is invertible in the field
`K` (`m ∘ Δ = n · id`).
Catalogue: qt-def-separable-algebra-3. -/
theorem matrixComul_isSeparable_prep {n : Type*} [Fintype n] [DecidableEq n] {K : Type*}
    [Field K] (h : (Fintype.card n : K) ≠ 0) :
    Algebra.IsSeparableFrobeniusComul K (Matrix n n K) MatrixComulPrep.matrixComul := by
  have hu : IsUnit (LinearMap.mul' K (Matrix n n K) (MatrixComulPrep.matrixComul 1)) := by
    rw [MatrixComulPrep.mul'_matrixComul, ← Algebra.algebraMap_eq_smul_one]
    exact (IsUnit.mk0 _ h).map _
  exact (isSeparableFrobeniusComul_iff_isUnit (k := K) (A := Matrix n n K) _
    MatrixComulPrep.matrixComul_coassoc MatrixComulPrep.matrixComul_mul_left
    MatrixComulPrep.matrixComul_mul_right).2 hu

/-- Witness: the matrix algebra `M₂(ℚ)` with `Δ(x) = Σᵢⱼ x Eᵢⱼ ⊗ Eⱼᵢ`
(`Δ(E_ab) = Σⱼ E_aj ⊗ E_jb`) is a separable Frobenius algebra: `m ∘ Δ = 2 · id`. A
four-dimensional non-commutative algebra, not the ground field.
Catalogue: qt-def-separable-algebra-3. -/
theorem matrixComulTwo_prepWitness :
    Algebra.IsSeparableFrobeniusComul ℚ (Matrix (Fin 2) (Fin 2) ℚ) MatrixComulPrep.matrixComul :=
  matrixComul_isSeparable_prep (by norm_num)

/-- Agreement: for a `k`-algebra `A`, Mathlib's `IsMulCommutative A` is the source's condition
`μ ∘ τ = μ` on `A ⊗ A`.
Catalogue: qt-def-commutative-algebra. -/
theorem isMulCommutative_agreement {k A : Type*} [CommSemiring k] [Semiring A] [Algebra k A] :
    IsMulCommutative A ↔
      LinearMap.mul' k A ∘ₗ (TensorProduct.comm k A A).toLinearMap = LinearMap.mul' k A := by
  constructor
  · intro h
    refine TensorProduct.ext' fun x y => ?_
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.comm_tmul,
      LinearMap.mul'_apply]
    exact isMulCommutative_iff.1 h y x
  · intro h
    refine isMulCommutative_iff.2 fun a b => ?_
    have h1 := LinearMap.congr_fun h (b ⊗ₜ[k] a)
    simpa only [LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.comm_tmul,
      LinearMap.mul'_apply] using h1

/-- Agreement: Mathlib's `Module.IsReflexive R M` is the source's condition that the canonical
evaluation map `M → M**` (`Module.Dual.eval R M`) is an isomorphism, i.e. bijective.
Catalogue: qt-def-reflexive-module. -/
theorem isReflexive_agreement (R M : Type*) [CommRing R] [AddCommGroup M] [Module R M] :
    Module.IsReflexive R M ↔ Function.Bijective (Module.Dual.eval R M) :=
  ⟨fun h => h.bijective_dual_eval', fun h => ⟨h⟩⟩

/-- Agreement: for a Frobenius form `λ` of a `k`-algebra `A` (whose centraliser `A^k` is all of
`A`), `σ = FrobeniusForm.nakayama λ` is EGNO's Nakayama automorphism: for `x ∈ A`, `σ(x)` is the
unique `s` with `λ(x y) = λ(y s)` for all `y`.
Catalogue: qt-def-nakayama-automorphism. -/
theorem nakayama_agreement {k A : Type*} [CommRing k] [Ring A] [Algebra k A]
    (t : FrobeniusForm k A) (x s : A) :
    (∀ y, t.toLinearMap (x * y) = t.toLinearMap (y * s)) ↔
      s = (t.nakayama ⟨x, mem_centralizer_smul_one k x⟩ : A) := by
  have h : ∀ y, t.toLinearMap (y * (t.nakayama ⟨x, mem_centralizer_smul_one k x⟩ : A)) =
      t.toLinearMap (x * y) := fun y =>
    LinearMap.congr_fun (t.dualEquiv.apply_symm_apply (t.mulLeftForm ⟨x, _⟩)) y
  constructor
  · intro hs
    apply t.bijective_frobeniusHat.1
    refine LinearMap.ext fun y => ?_
    rw [LinearMap.frobeniusHat_apply, LinearMap.frobeniusHat_apply, h]
    exact (hs y).symm
  · rintro rfl y
    exact (h y).symm

open CategoryTheory in
/-- Agreement: `comFrob_k = CommFrob.Obj (ModuleCat k)` is the full subcategory of Frobenius algebras
over `k` on those whose multiplication is commutative: its morphisms `A ⟶ B` are the Frobenius
morphisms `A.toObj ⟶ B.toObj`, every object satisfies `μ ∘ τ = μ`, and every Frobenius algebra
with commutative multiplication is an object.
Catalogue: qt-def-category-of-commutative-frobenius-algebras. -/
theorem commFrob_agreement (k : Type) [CommRing k] :
    (∀ A B : CommFrob.Obj (ModuleCat.{0} k), Nonempty ((A ⟶ B) ≃ (A.toObj ⟶ B.toObj))) ∧
      (∀ A : CommFrob.Obj (ModuleCat.{0} k),
        (β_ A.X A.X).hom ≫ MonObj.mul (X := A.X) = MonObj.mul (X := A.X)) ∧
      ∀ (X : ModuleCat.{0} k) [FrobeniusObj X] [IsCommMonObj X],
        ∃ A : CommFrob.Obj (ModuleCat.{0} k), A.X = X :=
  ⟨fun A B => ⟨InducedCategory.homEquiv (F := CommFrob.Obj.toObj) (X := A) (Y := B)⟩,
    fun A => A.comm.mul_comm, fun X _ _ => ⟨⟨⟨X⟩⟩, rfl⟩⟩

/-- `(⊕ᵢ λᵢ · id)(1, 1)` for `λ = (2, 3)` has component `1` equal to `3`. Catches a diagonal
that drops (or misplaces) the weights, which would give `1` (or `2`).
Catalogue: qt-not-scalar-weighted-diagonal-map-shorthand. -/
theorem weightedDiagonal_two_three :
    LinearMap.weightedDiagonal (k := ℚ) (W := fun _ : Fin 2 => ℚ) ![2, 3] ![1, 1] 1 = 3 := by
  norm_num

end NakayamaSanity
