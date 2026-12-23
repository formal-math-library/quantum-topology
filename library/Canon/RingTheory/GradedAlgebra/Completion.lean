/-
Adapted from Mathlib, with changes (Apache License 2.0, see third_party/mathlib/LICENSE):
Mathlib/RingTheory/MvPowerSeries/Basic.lean
  Copyright (c) 2019 Johan Commelin. Authors: Johan Commelin, Kenny Lau
-/
import Canon.Algebra.Module.GradedModule.FilteredVectorSpace
import Canon.RingTheory.GradedAlgebra.Completion.Basic
import Mathlib.RingTheory.GradedAlgebra.Basic

/-!
# The graded completion of a graded algebra

If `A` carries a distributive product with `𝒜 p * 𝒜 q ⊆ 𝒜 (p + q)`, the graded completion
`GradedAlgebra.Completion 𝒜 = ∏ n, 𝒜 n` carries the degreewise product
`(a * b) n = ∑ a p * b q` over the pairs `p + q = n`, a finite sum in each degree. It is
distributive, bilinear over the scalars when the product of `A` is, and unital and associative
when `A` is. An element of `A`, a finite sum of homogeneous elements, gives the family of its
homogeneous components; this map from `A` to its completion is linear and multiplicative, so
that the product of the completion extends that of `A`.

## Main definitions

* `GradedAlgebra.instMulCompletion`, `GradedAlgebra.Completion.instNonUnitalNonAssocSemiring`:
  the degreewise product. Neither a unit nor associativity is asked of `A`.
* `GradedAlgebra.Completion.instSemiring`, `GradedAlgebra.Completion.instAlgebra`: the completion
  of a graded unital associative algebra is one.
* `GradedAlgebra.Completion.of`: the linear map from `A` to its completion.
* `GradedAlgebra.Completion.ofAlgHom`: the same map as a homomorphism of (not necessarily unital
  or associative) algebras.
-/

noncomputable section

open DirectSum

namespace GradedAlgebra

section Mul

variable {R A : Type*} [CommSemiring R] [NonUnitalNonAssocSemiring A] [Module R A]
  {𝒜 : ℕ → Submodule R A}

/-- The product of the graded completion: `(a * b) n = ∑ a p * b q` over the pairs `(p, q)` with
`p + q = n`. -/
instance instMulCompletion [SetLike.GradedMul 𝒜] : Mul (Completion 𝒜) where
  mul a b n := ⟨∑ ij ∈ Finset.antidiagonal n, (a ij.1 : A) * b ij.2,
    Submodule.sum_mem _ fun ij hij =>
      Finset.mem_antidiagonal.1 hij ▸ SetLike.mul_mem_graded (a ij.1).2 (b ij.2).2⟩

@[simp] theorem Completion.coe_mul_apply [SetLike.GradedMul 𝒜] (a b : Completion 𝒜)
    (n : ℕ) : ((a * b) n : A) = ∑ ij ∈ Finset.antidiagonal n, (a ij.1 : A) * b ij.2 := rfl

namespace Completion

variable [SetLike.GradedMul 𝒜]

instance instNonUnitalNonAssocSemiring : NonUnitalNonAssocSemiring (Completion 𝒜) where
  __ := instAddCommMonoid
  __ := instMulCompletion
  left_distrib a b c := funext fun n => Subtype.ext <| by
    simp only [coe_mul_apply, add_apply, Submodule.coe_add, mul_add, Finset.sum_add_distrib]
  right_distrib a b c := funext fun n => Subtype.ext <| by
    simp only [coe_mul_apply, add_apply, Submodule.coe_add, add_mul, Finset.sum_add_distrib]
  zero_mul a := funext fun n => Subtype.ext <| by
    rw [coe_mul_apply]
    exact Finset.sum_eq_zero fun ij _ => zero_mul (a ij.2 : A)
  mul_zero a := funext fun n => Subtype.ext <| by
    rw [coe_mul_apply]
    exact Finset.sum_eq_zero fun ij _ => mul_zero (a ij.1 : A)

instance instIsScalarTower [IsScalarTower R A A] :
    IsScalarTower R (Completion 𝒜) (Completion 𝒜) where
  smul_assoc r a b := funext fun n => Subtype.ext <| by
    simp only [smul_eq_mul, coe_mul_apply, smul_apply, Submodule.coe_smul, smul_mul_assoc,
      Finset.smul_sum]

instance instSMulCommClass [SMulCommClass R A A] :
    SMulCommClass R (Completion 𝒜) (Completion 𝒜) where
  smul_comm r a b := funext fun n => Subtype.ext <| by
    simp only [smul_eq_mul, coe_mul_apply, smul_apply, Submodule.coe_smul, mul_smul_comm,
      Finset.smul_sum]

end Completion

end Mul

namespace Completion

section Algebra

variable {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A] {𝒜 : ℕ → Submodule R A}
  [SetLike.GradedMonoid 𝒜]

instance instOne : One (Completion 𝒜) where
  one n := ⟨if n = 0 then 1 else 0, by
    split_ifs with h
    · exact h ▸ SetLike.GradedOne.one_mem
    · exact zero_mem _⟩

@[simp] theorem coe_one_apply (n : ℕ) :
    ((1 : Completion 𝒜) n : A) = if n = 0 then 1 else 0 := rfl

instance instSemiring : Semiring (Completion 𝒜) where
  __ := instNonUnitalNonAssocSemiring
  __ := instOne
  mul_assoc a b c := funext fun n => Subtype.ext <| by
    classical
    simp only [coe_mul_apply, Finset.sum_mul, Finset.mul_sum, Finset.sum_sigma']
    apply Finset.sum_nbij' (fun ⟨⟨_i, j⟩, ⟨k, l⟩⟩ ↦ ⟨(k, l + j), (l, j)⟩)
      (fun ⟨⟨i, _j⟩, ⟨k, l⟩⟩ ↦ ⟨(i + k, l), (i, k)⟩) <;>
      aesop (add simp [add_assoc, mul_assoc])
  one_mul a := funext fun n => Subtype.ext <| by
    rw [coe_mul_apply, Finset.sum_eq_single (0, n)]
    · rw [coe_one_apply, if_pos rfl, one_mul]
    · rintro ⟨i, j⟩ hij hne
      rw [coe_one_apply, if_neg, zero_mul]
      rintro rfl
      rw [Finset.mem_antidiagonal, zero_add] at hij
      exact hne (hij ▸ rfl)
    · simp only [Finset.mem_antidiagonal, zero_add, not_true_eq_false, IsEmpty.forall_iff]
  mul_one a := funext fun n => Subtype.ext <| by
    rw [coe_mul_apply, Finset.sum_eq_single (n, 0)]
    · rw [coe_one_apply, if_pos rfl, mul_one]
    · rintro ⟨i, j⟩ hij hne
      rw [coe_one_apply, if_neg, mul_zero]
      rintro rfl
      rw [Finset.mem_antidiagonal, add_zero] at hij
      exact hne (hij ▸ rfl)
    · simp only [Finset.mem_antidiagonal, add_zero, not_true_eq_false, IsEmpty.forall_iff]

instance instAlgebra : Algebra R (Completion 𝒜) :=
  Algebra.ofModule (fun r a b => smul_mul_assoc r a b) (fun r a b => mul_smul_comm r a b)

end Algebra

instance instRing {R' A' : Type*} [CommRing R'] [Ring A'] [Algebra R' A']
    {𝒜' : ℕ → Submodule R' A'} [SetLike.GradedMonoid 𝒜'] : Ring (Completion 𝒜') where
  __ := instSemiring
  __ := instAddCommGroup

section Of

variable {R A : Type*} [CommSemiring R] [AddCommMonoid A] [Module R A] {𝒜 : ℕ → Submodule R A}
  [Decomposition 𝒜]

/-- The linear map from a graded module `A = ⨁ n, 𝒜 n` to its graded completion: an element goes
to the family of its homogeneous components. -/
def of : A →ₗ[R] Completion 𝒜 :=
  LinearMap.pi (fun n => component R ℕ (fun n => 𝒜 n) n) ∘ₗ
    (decomposeLinearEquiv 𝒜).toLinearMap

@[simp] theorem of_apply (a : A) (n : ℕ) : of (𝒜 := 𝒜) a n = decompose 𝒜 a n := rfl

end Of

section OfMul

variable {R A : Type*} [CommSemiring R] [NonUnitalNonAssocSemiring A] [Module R A]
  {𝒜 : ℕ → Submodule R A} [SetLike.GradedMul 𝒜] [Decomposition 𝒜]

/-- The component of degree `n` of a product `a * b` in a graded algebra, not necessarily unital
or associative, is the sum of the products `a_p * b_q` of the components over `p + q = n`. -/
theorem coe_decompose_mul (a b : A) (n : ℕ) :
    (decompose 𝒜 (a * b) n : A) =
      ∑ ij ∈ Finset.antidiagonal n, (decompose 𝒜 a ij.1 : A) * decompose 𝒜 b ij.2 := by
  classical
  induction a using Decomposition.inductionOn 𝒜 generalizing n with
  | zero => simp
  | add a a' ha ha' =>
    simp only [add_mul, decompose_add, DirectSum.add_apply, Submodule.coe_add, ha, ha',
      Finset.sum_add_distrib]
  | homogeneous a =>
    rename_i i
    induction b using Decomposition.inductionOn 𝒜 generalizing n with
    | zero => simp
    | add b b' hb hb' =>
      simp only [mul_add, decompose_add, DirectSum.add_apply, Submodule.coe_add, hb, hb',
        Finset.sum_add_distrib]
    | homogeneous b =>
      rename_i j
      have hab : (a : A) * b ∈ 𝒜 (i + j) := SetLike.mul_mem_graded a.2 b.2
      have key : ∀ p q : ℕ, ((decompose 𝒜 (a : A) p : A) * (decompose 𝒜 (b : A) q : A)) =
          if (i, j) = (p, q) then (a : A) * b else 0 := by
        intro p q
        rw [decompose_coe, decompose_coe, coe_of_apply, coe_of_apply]
        by_cases hp : i = p <;> by_cases hq : j = q <;> simp [hp, hq]
      simp only [key]
      by_cases h : i + j = n
      · subst h
        rw [decompose_of_mem_same 𝒜 hab, Finset.sum_eq_single (i, j)]
        · rw [if_pos rfl]
        · intro pq _ hne
          rw [if_neg (Ne.symm hne)]
        · intro hmem
          exact absurd (Finset.mem_antidiagonal.2 (rfl : (i, j).1 + (i, j).2 = i + j)) hmem
      · rw [decompose_of_mem_ne 𝒜 hab h]
        refine (Finset.sum_eq_zero fun pq hpq => ?_).symm
        rw [if_neg]
        rintro heq
        have hpq' := Finset.mem_antidiagonal.1 hpq
        rw [← (Prod.ext_iff.1 heq).1, ← (Prod.ext_iff.1 heq).2] at hpq'
        exact h hpq'

/-- The map from a graded algebra to its graded completion is multiplicative. -/
theorem of_mul (a b : A) : of (𝒜 := 𝒜) (a * b) = of a * of b :=
  funext fun n => Subtype.ext <| by
    rw [coe_mul_apply, of_apply, coe_decompose_mul]
    rfl

/-- The map from a graded algebra `A = ⨁ n, 𝒜 n`, with a distributive product such that
`𝒜 p * 𝒜 q ⊆ 𝒜 (p + q)`, to its graded completion `∏ n, 𝒜 n`, sending an element to the family
of its homogeneous components. It is linear and multiplicative: the degreewise product of the
completion, `(a * b) n = ∑ a p * b q` over `p + q = n`, extends the product of `A`. Neither a
unit nor associativity is asked of `A`; when `A` has a unit in degree `0`, the map sends it to
the unit of the completion.

See more: cdm-vassiliev-book p.478
See more: cdm-vassiliev-book p.230
See more: cdm-vassiliev-book p.484 -/
def ofAlgHom : A →ₙₐ[R] Completion 𝒜 where
  toFun := of
  map_smul' := of.map_smul
  map_zero' := of.map_zero
  map_add' := of.map_add
  map_mul' := of_mul

@[simp] theorem ofAlgHom_apply (a : A) (n : ℕ) : ofAlgHom (R := R) (𝒜 := 𝒜) a n = decompose 𝒜 a n :=
  rfl

end OfMul

end Completion

end GradedAlgebra
