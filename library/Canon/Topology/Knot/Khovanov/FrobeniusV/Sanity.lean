import Canon.Topology.Knot.Khovanov.Basic
import Canon.Topology.Knot.Khovanov.FrobeniusV
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Module

/-!
# Tests for Khovanov's graded Frobenius algebra `V`

`V` lives on the dual numbers `k[ε]`, with `v₊ = 1` and `v₋ = ε`. The tests give the values of the
four structure maps on the basis, the algebra and coalgebra laws, commutativity, cocommutativity
and the Frobenius law, the nondegenerate form, the homogeneous pieces with the graded dimension
`q + q⁻¹`, the degrees of the four structure maps, the presentation `k[X]/(X²)`, the values of the
closed surfaces of genus `0`, `1`, `2`, and the agreement with the maps of the cube complex.
-/

namespace Khovanov.FrobeniusVSanity

open scoped TensorProduct
open DualNumber (eps)

section Values

variable (k : Type*) [Field k]

/-- Every element is `a v₊ + b v₋`. -/
theorem eq_fst_smul_one_add_snd_smul_eps (a : DualNumber k) :
    a = a.fst • (1 : DualNumber k) + a.snd • eps := by
  ext <;> simp

/-- `Δ(v₊) = v₊ ⊗ v₋ + v₋ ⊗ v₊`. -/
theorem comul_one : (gradedFrobeniusV k).2.2.1 1 =
    (1 : DualNumber k) ⊗ₜ[k] eps + eps ⊗ₜ[k] (1 : DualNumber k) := by
  simp [gradedFrobeniusV]

/-- `Δ(v₋) = v₋ ⊗ v₋`. -/
theorem comul_eps : (gradedFrobeniusV k).2.2.1 eps = eps ⊗ₜ[k] (eps : DualNumber k) := by
  simp [gradedFrobeniusV]

/-- The comultiplication of `a v₊ + b v₋`. -/
theorem comul_apply (a : DualNumber k) : (gradedFrobeniusV k).2.2.1 a =
    a.fst • ((1 : DualNumber k) ⊗ₜ[k] eps + eps ⊗ₜ[k] (1 : DualNumber k)) +
      a.snd • (eps ⊗ₜ[k] (eps : DualNumber k)) := by
  simp [gradedFrobeniusV]

/-- `ε(v₊) = 0`. -/
theorem counit_one : (gradedFrobeniusV k).2.2.2.1 1 = 0 := by
  simp [gradedFrobeniusV]

/-- `ε(v₋) = 1`. -/
theorem counit_eps : (gradedFrobeniusV k).2.2.2.1 eps = 1 := by
  simp [gradedFrobeniusV]

/-- The counit of `a v₊ + b v₋` is `b`. -/
theorem counit_apply (a : DualNumber k) : (gradedFrobeniusV k).2.2.2.1 a = a.snd :=
  rfl

/-- The unit map sends `1` to `v₊`. -/
theorem unit_one : (gradedFrobeniusV k).1 1 = 1 := by
  simp [gradedFrobeniusV]

/-- The unit map sends a scalar `c` to `c v₊`. -/
theorem unit_apply (c : k) : (gradedFrobeniusV k).1 c = c • (1 : DualNumber k) := by
  simp [gradedFrobeniusV, Algebra.algebraMap_eq_smul_one]

/-- The multiplication map is that of the algebra `k[ε]`. -/
theorem mul_eq : (gradedFrobeniusV k).2.1 = LinearMap.mul' k (DualNumber k) :=
  rfl

/-- The multiplication map sends `a ⊗ b` to the product of `a` and `b` in `k[ε]`. -/
theorem mul_tmul (a b : DualNumber k) : (gradedFrobeniusV k).2.1 (a ⊗ₜ[k] b) = a * b := by
  simp [gradedFrobeniusV]

/-- The products of the basis vectors: `v₊ v₊ = v₊`, `v₊ v₋ = v₋ v₊ = v₋` and `v₋ v₋ = 0`. -/
theorem mul_basis :
    (gradedFrobeniusV k).2.1 ((1 : DualNumber k) ⊗ₜ[k] (1 : DualNumber k)) = 1 ∧
      (gradedFrobeniusV k).2.1 ((1 : DualNumber k) ⊗ₜ[k] eps) = eps ∧
      (gradedFrobeniusV k).2.1 (eps ⊗ₜ[k] (1 : DualNumber k)) = eps ∧
      (gradedFrobeniusV k).2.1 (eps ⊗ₜ[k] (eps : DualNumber k)) = 0 := by
  simp [mul_tmul]

/-- The form `(a, b) ↦ ε(ab)` has the values `0`, `1`, `1`, `0` on the basis. -/
theorem counit_mul_basis :
    (gradedFrobeniusV k).2.2.2.1
        ((gradedFrobeniusV k).2.1 ((1 : DualNumber k) ⊗ₜ[k] (1 : DualNumber k))) = 0 ∧
      (gradedFrobeniusV k).2.2.2.1
        ((gradedFrobeniusV k).2.1 ((1 : DualNumber k) ⊗ₜ[k] eps)) = 1 ∧
      (gradedFrobeniusV k).2.2.2.1
        ((gradedFrobeniusV k).2.1 (eps ⊗ₜ[k] (1 : DualNumber k))) = 1 ∧
      (gradedFrobeniusV k).2.2.2.1
        ((gradedFrobeniusV k).2.1 (eps ⊗ₜ[k] (eps : DualNumber k))) = 0 := by
  simp [mul_tmul, counit_apply]

end Values

section Laws

variable (k : Type*) [Field k]

/-- The multiplication is associative and commutative, and `v₊ = ι(1)` is a unit for it. -/
theorem mul_laws (a b c : DualNumber k) :
    (gradedFrobeniusV k).2.1 ((gradedFrobeniusV k).2.1 (a ⊗ₜ[k] b) ⊗ₜ[k] c) =
        (gradedFrobeniusV k).2.1 (a ⊗ₜ[k] (gradedFrobeniusV k).2.1 (b ⊗ₜ[k] c)) ∧
      (gradedFrobeniusV k).2.1 (a ⊗ₜ[k] b) = (gradedFrobeniusV k).2.1 (b ⊗ₜ[k] a) ∧
      (gradedFrobeniusV k).2.1 ((gradedFrobeniusV k).1 1 ⊗ₜ[k] a) = a := by
  simp only [mul_tmul, unit_one, one_mul, and_true]
  exact ⟨mul_assoc a b c, mul_comm a b⟩

/-- Left counit law: `(ε ⊗ id) ∘ Δ = id`. -/
theorem counit_rTensor_comul (a : DualNumber k) :
    TensorProduct.lid k (DualNumber k)
      ((gradedFrobeniusV k).2.2.2.1.rTensor (DualNumber k) ((gradedFrobeniusV k).2.2.1 a)) = a := by
  rw [comul_apply]
  ext <;> simp [counit_apply]

/-- Right counit law: `(id ⊗ ε) ∘ Δ = id`. -/
theorem counit_lTensor_comul (a : DualNumber k) :
    TensorProduct.rid k (DualNumber k)
      ((gradedFrobeniusV k).2.2.2.1.lTensor (DualNumber k) ((gradedFrobeniusV k).2.2.1 a)) = a := by
  rw [comul_apply]
  ext <;> simp [counit_apply]

/-- Coassociativity: `(Δ ⊗ id) ∘ Δ = (id ⊗ Δ) ∘ Δ`. -/
theorem comul_coassoc (a : DualNumber k) :
    TensorProduct.assoc k (DualNumber k) (DualNumber k) (DualNumber k)
        ((gradedFrobeniusV k).2.2.1.rTensor (DualNumber k) ((gradedFrobeniusV k).2.2.1 a)) =
      (gradedFrobeniusV k).2.2.1.lTensor (DualNumber k) ((gradedFrobeniusV k).2.2.1 a) := by
  rw [comul_apply]
  simp [comul_one, comul_eps, TensorProduct.tmul_add, TensorProduct.add_tmul]
  abel

/-- Cocommutativity: swapping the two factors fixes `Δ(a)`. -/
theorem comm_comul (a : DualNumber k) :
    TensorProduct.comm k (DualNumber k) (DualNumber k) ((gradedFrobeniusV k).2.2.1 a) =
      (gradedFrobeniusV k).2.2.1 a := by
  rw [comul_apply]
  simp [add_comm]

/-- The Frobenius law, first half: `(m ⊗ id) ∘ (id ⊗ Δ) = Δ ∘ m`. -/
theorem mul_rTensor_comul (a b : DualNumber k) :
    (gradedFrobeniusV k).2.1.rTensor (DualNumber k)
        ((TensorProduct.assoc k (DualNumber k) (DualNumber k) (DualNumber k)).symm
          (a ⊗ₜ[k] (gradedFrobeniusV k).2.2.1 b)) =
      (gradedFrobeniusV k).2.2.1 ((gradedFrobeniusV k).2.1 (a ⊗ₜ[k] b)) := by
  rw [eq_fst_smul_one_add_snd_smul_eps k a, eq_fst_smul_one_add_snd_smul_eps k b]
  simp [comul_apply, mul_eq, TensorProduct.tmul_add, TensorProduct.add_tmul,
    TensorProduct.tmul_smul, TensorProduct.smul_tmul', smul_smul, mul_comm]
  simp only [← TensorProduct.smul_tmul', add_smul, TensorProduct.add_tmul]
  module

/-- The Frobenius law, second half: `(id ⊗ m) ∘ (Δ ⊗ id) = Δ ∘ m`. -/
theorem mul_lTensor_comul (a b : DualNumber k) :
    (gradedFrobeniusV k).2.1.lTensor (DualNumber k)
        (TensorProduct.assoc k (DualNumber k) (DualNumber k) (DualNumber k)
          ((gradedFrobeniusV k).2.2.1 a ⊗ₜ[k] b)) =
      (gradedFrobeniusV k).2.2.1 ((gradedFrobeniusV k).2.1 (a ⊗ₜ[k] b)) := by
  rw [eq_fst_smul_one_add_snd_smul_eps k a, eq_fst_smul_one_add_snd_smul_eps k b]
  simp [comul_apply, mul_eq, TensorProduct.tmul_add, TensorProduct.add_tmul,
    TensorProduct.tmul_smul, TensorProduct.smul_tmul', smul_smul, mul_comm]
  simp only [← TensorProduct.smul_tmul', add_smul, TensorProduct.add_tmul]
  module

/-- Merging after splitting is the multiplication by `2 v₋`. -/
theorem mul_comul (a : DualNumber k) :
    (gradedFrobeniusV k).2.1 ((gradedFrobeniusV k).2.2.1 a) = 2 * eps * a := by
  rw [comul_apply, mul_eq]
  ext <;> simp [two_mul]

/-- The form `(a, b) ↦ ε(ab)` is nondegenerate. -/
theorem eq_zero_of_counit_mul_eq_zero (a : DualNumber k)
    (h : ∀ b, (gradedFrobeniusV k).2.2.2.1 ((gradedFrobeniusV k).2.1 (a ⊗ₜ[k] b)) = 0) : a = 0 := by
  have h1 := h 1
  have h2 := h eps
  simp only [mul_tmul, counit_apply, mul_one, DualNumber.snd_mul, DualNumber.snd_eps,
    DualNumber.fst_eps, mul_zero, add_zero] at h1 h2
  ext
  · simpa using h2
  · simpa using h1

/-- The unit is not group-like: `Δ(v₊)` is not `v₊ ⊗ v₊`, so that `V` with this comultiplication
is not a bialgebra. -/
theorem comul_one_ne :
    (gradedFrobeniusV k).2.2.1 1 ≠ (1 : DualNumber k) ⊗ₜ[k] (1 : DualNumber k) := by
  intro h
  have h1 := congrArg (fun t => (LinearMap.mul' k (DualNumber k) t).fst) h
  simp [comul_one] at h1

/-- With this counit no comultiplication has a group-like unit: the counit law would fail at
`v₊`. -/
theorem not_exists_comul_one_eq_one_tmul_one :
    ¬∃ Δ : DualNumber k →ₗ[k] DualNumber k ⊗[k] DualNumber k,
      Δ 1 = (1 : DualNumber k) ⊗ₜ[k] (1 : DualNumber k) ∧
        ∀ a, TensorProduct.lid k (DualNumber k)
          ((gradedFrobeniusV k).2.2.2.1.rTensor (DualNumber k) (Δ a)) = a := by
  rintro ⟨Δ, h1, h⟩
  have h2 := congrArg TrivSqZeroExt.fst (h 1)
  simp [h1, counit_apply] at h2

end Laws

section Grading

variable (k : Type*) [Field k]

/-- The piece of degree `1` is the line through `v₊`. -/
theorem grading_one : (gradedFrobeniusV k).2.2.2.2 1 = Submodule.span k {1} := by
  simp [gradedFrobeniusV]

/-- The piece of degree `-1` is the line through `v₋`. -/
theorem grading_neg_one : (gradedFrobeniusV k).2.2.2.2 (-1) = Submodule.span k {eps} := by
  simp [gradedFrobeniusV]

/-- The pieces of the other degrees are zero. -/
theorem grading_eq_bot {m : ℤ} (h₁ : m ≠ 1) (h₂ : m ≠ -1) :
    (gradedFrobeniusV k).2.2.2.2 m = ⊥ := by
  simp [gradedFrobeniusV, h₁, h₂]

/-- Membership in a homogeneous piece, in coordinates. -/
theorem mem_grading_iff (m : ℤ) (a : DualNumber k) :
    a ∈ (gradedFrobeniusV k).2.2.2.2 m ↔ (m ≠ 1 → a.fst = 0) ∧ (m ≠ -1 → a.snd = 0) := by
  rcases eq_or_ne m 1 with rfl | h₁
  · rw [grading_one, Submodule.mem_span_singleton]
    constructor
    · rintro ⟨c, rfl⟩
      simp
    · intro h
      exact ⟨a.fst, by ext <;> simp [h.2]⟩
  rcases eq_or_ne m (-1) with rfl | h₂
  · rw [grading_neg_one, Submodule.mem_span_singleton]
    constructor
    · rintro ⟨c, rfl⟩
      simp
    · intro h
      exact ⟨a.snd, by ext <;> simp [h.1]⟩
  · rw [grading_eq_bot k h₁ h₂, Submodule.mem_bot]
    constructor
    · rintro rfl
      simp
    · intro h
      ext
      · exact h.1 h₁
      · exact h.2 h₂

/-- `v₊` is homogeneous of degree `1` and `v₋` of degree `-1`, and not the other way round. -/
theorem basis_mem_grading :
    (1 : DualNumber k) ∈ (gradedFrobeniusV k).2.2.2.2 1 ∧
      (eps : DualNumber k) ∈ (gradedFrobeniusV k).2.2.2.2 (-1) ∧
      (1 : DualNumber k) ∉ (gradedFrobeniusV k).2.2.2.2 (-1) ∧
      (eps : DualNumber k) ∉ (gradedFrobeniusV k).2.2.2.2 1 := by
  simp [mem_grading_iff]

/-- The homogeneous pieces of degrees `1` and `-1` are lines. -/
theorem finrank_grading :
    Module.finrank k ((gradedFrobeniusV k).2.2.2.2 1) = 1 ∧
      Module.finrank k ((gradedFrobeniusV k).2.2.2.2 (-1)) = 1 := by
  rw [grading_one, grading_neg_one]
  refine ⟨finrank_span_singleton one_ne_zero, finrank_span_singleton fun h => ?_⟩
  simpa using congrArg TrivSqZeroExt.snd h

/-- `V` is the direct sum of its homogeneous pieces. -/
theorem isInternal_grading : DirectSum.IsInternal (gradedFrobeniusV k).2.2.2.2 := by
  rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
  refine ⟨iSupIndep_def.2 fun i => Submodule.disjoint_def.2 fun a ha hs => ?_, ?_⟩
  · have hf : (⨆ (j) (_ : j ≠ i), (gradedFrobeniusV k).2.2.2.2 j) ≤
        Submodule.comap (if i = 1 then (TrivSqZeroExt.fstHom k k k).toLinearMap
          else 0 : DualNumber k →ₗ[k] k) ⊥ := by
      refine iSup₂_le fun j hj b hb => ?_
      rw [mem_grading_iff] at hb
      split_ifs with hi
      · exact hb.1 (hi ▸ hj)
      · simp
    have hs' : (⨆ (j) (_ : j ≠ i), (gradedFrobeniusV k).2.2.2.2 j) ≤
        Submodule.comap (if i = -1 then (TrivSqZeroExt.sndHom k k)
          else 0 : DualNumber k →ₗ[k] k) ⊥ := by
      refine iSup₂_le fun j hj b hb => ?_
      rw [mem_grading_iff] at hb
      split_ifs with hi
      · exact hb.2 (hi ▸ hj)
      · simp
    rw [mem_grading_iff] at ha
    have h1 := hf hs
    have h2 := hs' hs
    ext
    · by_cases hi : i = 1
      · simpa [hi] using h1
      · exact ha.1 hi
    · by_cases hi : i = -1
      · simpa [hi] using h2
      · exact ha.2 hi
  · rw [Submodule.eq_top_iff']
    intro a
    rw [eq_fst_smul_one_add_snd_smul_eps k a]
    exact add_mem
      (Submodule.mem_iSup_of_mem 1 (Submodule.smul_mem _ _ (basis_mem_grading k).1))
      (Submodule.mem_iSup_of_mem (-1) (Submodule.smul_mem _ _ (basis_mem_grading k).2.1))

/-- `V` has dimension `2`. -/
theorem finrank_eq_two : (gradedFrobeniusV k).2.2.2.2 1 ⊔ (gradedFrobeniusV k).2.2.2.2 (-1) = ⊤ ∧
    Module.finrank k (DualNumber k) = 2 := by
  refine ⟨?_, ?_⟩
  · rw [Submodule.eq_top_iff']
    intro a
    rw [eq_fst_smul_one_add_snd_smul_eps k a]
    exact add_mem
      (Submodule.mem_sup_left (Submodule.smul_mem _ _ (basis_mem_grading k).1))
      (Submodule.mem_sup_right (Submodule.smul_mem _ _ (basis_mem_grading k).2.1))
  · change Module.finrank k (k × k) = 2
    rw [Module.finrank_prod, Module.finrank_self]

/-- The graded dimension of `V` is `q + q⁻¹`. -/
theorem finsum_finrank_grading_smul_T :
    ∑ᶠ m : ℤ, Module.finrank k ((gradedFrobeniusV k).2.2.2.2 m) •
        (LaurentPolynomial.T m : LaurentPolynomial ℤ) =
      LaurentPolynomial.T 1 + LaurentPolynomial.T (-1) := by
  rw [finsum_eq_sum_of_support_subset (s := {1, -1})]
  · rw [Finset.sum_pair (by decide), (finrank_grading k).1, (finrank_grading k).2, one_smul,
      one_smul]
  · intro m hm
    by_contra h
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff, not_or] at h
    refine hm ?_
    change Module.finrank k ((gradedFrobeniusV k).2.2.2.2 m) • LaurentPolynomial.T m = 0
    rw [grading_eq_bot k h.1 h.2, finrank_bot, zero_smul]

/-- The multiplication lowers the degree by `1`. -/
theorem mul_mem_grading {i j : ℤ} {a b : DualNumber k} (ha : a ∈ (gradedFrobeniusV k).2.2.2.2 i)
    (hb : b ∈ (gradedFrobeniusV k).2.2.2.2 j) :
    (gradedFrobeniusV k).2.1 (a ⊗ₜ[k] b) ∈ (gradedFrobeniusV k).2.2.2.2 (i + j - 1) := by
  rw [mul_tmul]
  rw [mem_grading_iff] at ha hb ⊢
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rcases eq_or_ne i 1 with rfl | hi
    · rw [TrivSqZeroExt.fst_mul, hb.1 (by omega), mul_zero]
    · rw [TrivSqZeroExt.fst_mul, ha.1 hi, zero_mul]
  · rw [DualNumber.snd_mul]
    rcases eq_or_ne i 1 with rfl | hi
    · rw [hb.2 (by omega), ha.2 (by norm_num), mul_zero, zero_mul, add_zero]
    · rw [ha.1 hi, zero_mul, zero_add]
      rcases eq_or_ne i (-1) with rfl | hi'
      · rw [hb.1 (by omega), mul_zero]
      · rw [ha.2 hi', zero_mul]

/-- The comultiplication lowers the degree by `1`, the degree of `a ⊗ b` being the sum of the
degrees of `a` and of `b`. -/
theorem comul_mem_grading {i : ℤ} {a : DualNumber k} (ha : a ∈ (gradedFrobeniusV k).2.2.2.2 i) :
    (gradedFrobeniusV k).2.2.1 a ∈ ⨆ p : ℤ, Submodule.map₂ (TensorProduct.mk k _ _)
      ((gradedFrobeniusV k).2.2.2.2 p) ((gradedFrobeniusV k).2.2.2.2 (i - 1 - p)) := by
  have key : ∀ (p q : ℤ) (x y : DualNumber k), x ∈ (gradedFrobeniusV k).2.2.2.2 p →
      y ∈ (gradedFrobeniusV k).2.2.2.2 q → p + q = i - 1 →
      x ⊗ₜ[k] y ∈ ⨆ p : ℤ, Submodule.map₂ (TensorProduct.mk k _ _)
        ((gradedFrobeniusV k).2.2.2.2 p) ((gradedFrobeniusV k).2.2.2.2 (i - 1 - p)) := by
    intro p q x y hx hy hpq
    obtain rfl : q = i - 1 - p := by omega
    exact Submodule.mem_iSup_of_mem p (Submodule.apply_mem_map₂ _ hx hy)
  obtain ⟨h1, h2, -, -⟩ := basis_mem_grading k
  rw [mem_grading_iff] at ha
  rw [comul_apply]
  refine add_mem ?_ ?_
  · rcases eq_or_ne i 1 with rfl | hi
    · exact Submodule.smul_mem _ _ (add_mem (key 1 (-1) _ _ h1 h2 (by norm_num))
        (key (-1) 1 _ _ h2 h1 (by norm_num)))
    · rw [ha.1 hi, zero_smul]
      exact zero_mem _
  · rcases eq_or_ne i (-1) with rfl | hi
    · exact Submodule.smul_mem _ _ (key (-1) (-1) _ _ h2 h2 (by norm_num))
    · rw [ha.2 hi, zero_smul]
      exact zero_mem _

/-- The unit map raises the degree by `1`: the scalars, of degree `0`, land in degree `1`. -/
theorem unit_mem_grading (c : k) :
    (gradedFrobeniusV k).1 c ∈ (gradedFrobeniusV k).2.2.2.2 1 := by
  simp [mem_grading_iff, unit_apply]

/-- The counit raises the degree by `1`: it vanishes off the piece of degree `-1`. -/
theorem counit_eq_zero_of_mem_grading {i : ℤ} (hi : i ≠ -1) {a : DualNumber k}
    (ha : a ∈ (gradedFrobeniusV k).2.2.2.2 i) : (gradedFrobeniusV k).2.2.2.1 a = 0 :=
  ((mem_grading_iff k i a).1 ha).2 hi

end Grading

section Presentation

variable (k : Type*) [Field k]

open Polynomial in
/-- Evaluating a polynomial at `v₋` keeps its constant and its linear coefficient. -/
theorem aeval_eps (p : k[X]) :
    aeval (eps : DualNumber k) p = p.coeff 0 • (1 : DualNumber k) + p.coeff 1 • eps := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, hp, hq, coeff_add, coeff_add, add_smul, add_smul]; abel
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial, map_mul, aeval_C, map_pow, aeval_X, coeff_C_mul, coeff_C_mul,
      coeff_X_pow, coeff_X_pow]
    rcases n with _ | _ | n
    · simp [Algebra.algebraMap_eq_smul_one]
    · simp [Algebra.algebraMap_eq_smul_one]
    · have : (eps : DualNumber k) ^ (n + 1 + 1) = 0 := by
        rw [pow_succ, pow_succ, mul_assoc, DualNumber.eps_mul_eps, mul_zero]
      simp [this]

open Polynomial in
/-- `V` is `k[X]` modulo `X²` with `v₋` the class of `X`: evaluation at `v₋` is onto, and its
kernel is generated by `X²`. -/
theorem ker_aeval_eps :
    Function.Surjective (aeval (R := k) (eps : DualNumber k)) ∧
      RingHom.ker (aeval (R := k) (eps : DualNumber k)) = Ideal.span {(X : k[X]) ^ 2} := by
  refine ⟨fun a => ⟨C a.fst + C a.snd * X, ?_⟩, ?_⟩
  · rw [aeval_eps]
    ext <;> simp
  ext p
  rw [RingHom.mem_ker, aeval_eps, Ideal.mem_span_singleton, X_pow_dvd_iff]
  constructor
  · intro h d hd
    have h0 := congrArg TrivSqZeroExt.fst h
    have h1 := congrArg TrivSqZeroExt.snd h
    simp only [TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_smul, TrivSqZeroExt.fst_one,
      DualNumber.fst_eps, smul_eq_mul, mul_one, mul_zero, add_zero, TrivSqZeroExt.fst_zero,
      TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_smul, TrivSqZeroExt.snd_one, DualNumber.snd_eps,
      zero_add, TrivSqZeroExt.snd_zero] at h0 h1
    interval_cases d
    · exact h0
    · exact h1
  · intro h
    rw [h 0 (by norm_num), h 1 (by norm_num), zero_smul, zero_smul, add_zero]

open Polynomial in
/-- Under `V = k[X]/(X²)` the counit reads off the coefficient of `X`, the constants have degree
`1` and the multiples of `X` degree `-1`. -/
theorem counit_aeval_eps (p : k[X]) (c : k) :
    (gradedFrobeniusV k).2.2.2.1 (aeval (eps : DualNumber k) p) = p.coeff 1 ∧
      aeval (eps : DualNumber k) (C c) ∈ (gradedFrobeniusV k).2.2.2.2 1 ∧
      aeval (eps : DualNumber k) (C c * X) ∈ (gradedFrobeniusV k).2.2.2.2 (-1) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [aeval_eps, counit_apply]
    simp
  · rw [aeval_eps, mem_grading_iff]
    simp
  · rw [aeval_eps, mem_grading_iff]
    simp

end Presentation

section Surfaces

/-- The value of the sphere: `ε(ι(1)) = 0`. -/
theorem counit_unit_rat : (gradedFrobeniusV ℚ).2.2.2.1 ((gradedFrobeniusV ℚ).1 1) = 0 := by
  simp [gradedFrobeniusV]

/-- The value of the torus is the dimension of `V`: `ε(m(Δ(ι(1)))) = 2`. -/
theorem counit_mul_comul_unit_rat :
    (gradedFrobeniusV ℚ).2.2.2.1 ((gradedFrobeniusV ℚ).2.1
      ((gradedFrobeniusV ℚ).2.2.1 ((gradedFrobeniusV ℚ).1 1))) = 2 := by
  simp [gradedFrobeniusV]
  norm_num

/-- The value of the surface of genus two: `ε(m(Δ(m(Δ(ι(1)))))) = 0`. -/
theorem counit_mul_comul_mul_comul_unit_rat :
    (gradedFrobeniusV ℚ).2.2.2.1 ((gradedFrobeniusV ℚ).2.1
      ((gradedFrobeniusV ℚ).2.2.1 ((gradedFrobeniusV ℚ).2.1
        ((gradedFrobeniusV ℚ).2.2.1 ((gradedFrobeniusV ℚ).1 1))))) = 0 := by
  simp [gradedFrobeniusV]

/-- On a sample element: `Δ(3 v₊ + 5 v₋)` has coefficient `3` at `v₊ ⊗ v₋` and at `v₋ ⊗ v₊`,
`5` at `v₋ ⊗ v₋` and `0` at `v₊ ⊗ v₊`. -/
theorem comul_sample_rat :
    TensorProduct.lid ℚ ℚ (TensorProduct.map (TrivSqZeroExt.fstHom ℚ ℚ ℚ).toLinearMap
        (TrivSqZeroExt.sndHom ℚ ℚ) ((gradedFrobeniusV ℚ).2.2.1 ((3 : ℚ) • 1 + (5 : ℚ) • eps))) = 3 ∧
      TensorProduct.lid ℚ ℚ (TensorProduct.map (TrivSqZeroExt.sndHom ℚ ℚ)
        (TrivSqZeroExt.fstHom ℚ ℚ ℚ).toLinearMap
          ((gradedFrobeniusV ℚ).2.2.1 ((3 : ℚ) • 1 + (5 : ℚ) • eps))) = 3 ∧
      TensorProduct.lid ℚ ℚ (TensorProduct.map (TrivSqZeroExt.sndHom ℚ ℚ)
        (TrivSqZeroExt.sndHom ℚ ℚ) ((gradedFrobeniusV ℚ).2.2.1 ((3 : ℚ) • 1 + (5 : ℚ) • eps))) = 5 ∧
      TensorProduct.lid ℚ ℚ (TensorProduct.map (TrivSqZeroExt.fstHom ℚ ℚ ℚ).toLinearMap
        (TrivSqZeroExt.fstHom ℚ ℚ ℚ).toLinearMap
          ((gradedFrobeniusV ℚ).2.2.1 ((3 : ℚ) • 1 + (5 : ℚ) • eps))) = 0 := by
  simp [gradedFrobeniusV]

end Surfaces

section Samples

/-- `7 v₊` is homogeneous of degree `1`, `-2 v₋` of degree `-1`, and `v₊ + v₋` is not
homogeneous. -/
theorem sample_mem_grading_rat :
    (7 : ℚ) • (1 : DualNumber ℚ) ∈ (gradedFrobeniusV ℚ).2.2.2.2 1 ∧
      (-2 : ℚ) • (eps : DualNumber ℚ) ∈ (gradedFrobeniusV ℚ).2.2.2.2 (-1) ∧
      ∀ m : ℤ, (1 + eps : DualNumber ℚ) ∉ (gradedFrobeniusV ℚ).2.2.2.2 m := by
  refine ⟨by simp [mem_grading_iff], by simp [mem_grading_iff], fun m h => ?_⟩
  rw [mem_grading_iff] at h
  simp only [TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_one, DualNumber.fst_eps, add_zero,
    one_ne_zero, imp_false, not_not, TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_one,
    DualNumber.snd_eps, zero_add] at h
  omega

end Samples

section Linking

variable (k : Type*) [Field k]

/-- The comultiplication, the counit and the grading are those that the cube complex uses. -/
theorem eq_comul_counit_grading :
    (gradedFrobeniusV k).2.2.1 = comul k ∧ (gradedFrobeniusV k).2.2.2.1 = counit k ∧
      (gradedFrobeniusV k).2.2.2.2 = grading k :=
  ⟨rfl, rfl, rfl⟩

end Linking

end Khovanov.FrobeniusVSanity
