import Canon.Published3.Hodge.Lefschetz
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.Tactic.NoncommRing

/-!
# Tests of the Lefschetz operators

The contraction with `u ∧ v` is computed on products of two one-forms.  The degree operator is the
sum of the operators `eₐ ∧ ι eₐ*` of a basis.  For the standard two-form `∑ xⱼ ∧ yⱼ` in `n` pairs of
one-forms the commutator of `L` and `Λ` is the degree minus `n`.
-/

namespace Published3.Hodge.LefschetzSanity

open ExteriorAlgebra Module

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- A vector acts on one-forms by evaluation. -/
theorem contraction_ι_ι (u : Dual R M) (m : M) :
    contraction R M (ι R u) (ι R m) = algebraMap R _ (u m) := by
  rw [contraction, lift_ι_apply]
  exact CliffordAlgebra.contractLeft_ι _ _ m

/-- A vector acts as an antiderivation. -/
theorem contraction_ι_mul (u : Dual R M) (m : M) (α : ExteriorAlgebra R M) :
    contraction R M (ι R u) (ι R m * α) = u m • α - ι R m * contraction R M (ι R u) α := by
  rw [contraction, lift_ι_apply]
  exact CliffordAlgebra.contractLeft_ι_mul _ m α

/-- A vector contracts scalars to zero. -/
theorem contraction_ι_one (u : Dual R M) : contraction R M (ι R u) 1 = 0 := by
  rw [contraction, lift_ι_apply]
  exact CliffordAlgebra.contractLeft_one _ u

/-- The contraction of `m ∧ n` with `u ∧ v` is `v m * u n - v n * u m`. -/
theorem contraction_two (u v : Dual R M) (m n : M) :
    contraction R M (ι R u * ι R v) (ι R m * ι R n) =
      algebraMap R _ (v m * u n - v n * u m) := by
  rw [map_mul (contraction R M), End.mul_apply, contraction_ι_mul, contraction_ι_ι, map_sub,
    map_smul, contraction_ι_ι, ← Algebra.commutes, ← Algebra.smul_def, map_smul, contraction_ι_ι,
    map_sub, map_mul, map_mul, Algebra.smul_def, Algebra.smul_def]

/-- The dual Lefschetz operator takes `x ∧ y` to `1`. -/
theorem contraction_plane :
    contraction ℤ (ℤ × ℤ) (ι ℤ (LinearMap.snd ℤ ℤ ℤ) * ι ℤ (LinearMap.fst ℤ ℤ ℤ))
      (lefschetzOperator (ι ℤ (1, 0) * ι ℤ (0, 1)) 1) = 1 := by
  rw [lefschetzOperator, LinearMap.mulLeft_apply, mul_one, contraction_two]
  simp

/-- The form of the Lefschetz operator is the left factor. -/
theorem lefschetzOperator_ι_ι :
    lefschetzOperator (ι ℤ (1, 0)) (ι ℤ (0, 1)) = ι ℤ ((1, 0) : ℤ × ℤ) * ι ℤ (0, 1) :=
  rfl

/-- The degree operator is `k` on the forms of degree `k`. -/
theorem degreeOperator_of_mem {k : ℕ} {α : ExteriorAlgebra R M} (h : α ∈ ⋀[R]^k M) :
    degreeOperator R M α = (k : R) • α := by
  rw [degreeOperator, LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.coe_coe, DirectSum.decomposeLinearEquiv_apply,
    DirectSum.decompose_of_mem (fun k : ℕ => ⋀[R]^k M) h, DirectSum.lmap_of]
  exact DirectSum.decompose_symm_of (fun k : ℕ => ⋀[R]^k M) _

/-- The degree of the one-forms is one. -/
theorem degreeOperator_line : degreeOperator ℤ ℤ (ι ℤ 1) = ι ℤ 1 := by
  rw [degreeOperator_of_mem (k := 1) (by simpa only [pow_one] using LinearMap.mem_range_self _ _)]
  simp

/-- The degree operator is a derivation on products with one-forms. -/
theorem degreeOperator_ι_mul (m : M) (α : ExteriorAlgebra R M) :
    degreeOperator R M (ι R m * α) = ι R m * α + ι R m * degreeOperator R M α := by
  induction α using DirectSum.Decomposition.inductionOn fun k : ℕ => ⋀[R]^k M with
  | zero => simp
  | @homogeneous k a =>
    have h : ι R m * a ∈ ⋀[R]^(1 + k) M :=
      SetLike.GradedMul.mul_mem (A := fun k : ℕ => ⋀[R]^k M)
        (by simpa only [pow_one] using LinearMap.mem_range_self _ m) a.2
    rw [degreeOperator_of_mem h, degreeOperator_of_mem a.2, Nat.cast_add, Nat.cast_one, add_smul,
      one_smul, mul_smul_comm]
  | add a b ha hb => rw [mul_add, map_add, ha, hb, map_add, mul_add]; abel

/-- Two operators agree when they agree on `1` and take products with one-forms to the same. -/
theorem operator_ext {S T : End R (ExteriorAlgebra R M)} (h1 : S 1 = T 1)
    (h : ∀ m α, S α = T α → S (ι R m * α) = T (ι R m * α)) : S = T := by
  refine LinearMap.ext_on (ιMulti_span R M) ?_
  rintro _ ⟨⟨k, v⟩, rfl⟩
  show S (ιMulti R k v) = T (ιMulti R k v)
  induction k with
  | zero => simpa [ιMulti_zero_apply] using h1
  | succ k ih => rw [ιMulti_succ_apply]; exact h _ _ (ih _)

/-- The degree operator is the sum of the operators `eₐ ∧ ι eₐ*` of a basis. -/
theorem degreeOperator_eq_sum {σ : Type*} [Fintype σ] (b : Basis σ R M) :
    degreeOperator R M =
      ∑ a, lefschetzOperator (ι R (b a)) * contraction R M (ι R (b.coord a)) := by
  refine operator_ext ?_ fun m α h => ?_
  · rw [degreeOperator_of_mem (k := 0) SetLike.GradedOne.one_mem, LinearMap.sum_apply]
    simp [End.mul_apply, contraction_ι_one]
  · rw [degreeOperator_ι_mul, h, LinearMap.sum_apply, LinearMap.sum_apply, Finset.mul_sum]
    simp only [End.mul_apply, contraction_ι_mul, lefschetzOperator, LinearMap.mulLeft_apply,
      mul_sub, Finset.sum_sub_distrib]
    have h1 : ∑ a, ι R (b a) * (b.coord a m • α) = ι R m * α := by
      conv_rhs => rw [← b.sum_repr m, map_sum, Finset.sum_mul]
      simp
    have h2 : ∀ a, ι R (b a) * (ι R m * contraction R M (ι R (b.coord a)) α) =
        -(ι R m * (ι R (b a) * contraction R M (ι R (b.coord a)) α)) := fun a => by
      rw [← mul_assoc, ← mul_assoc, ← neg_mul, eq_neg_of_add_eq_zero_left (ι_add_mul_swap _ _)]
    rw [h1, Finset.sum_congr rfl fun a _ => h2 a, Finset.sum_neg_distrib, sub_neg_eq_add]

/-- A contraction and a product with one-forms anticommute up to a scalar. -/
theorem contraction_mul_lefschetzOperator (u : Dual R M) (m : M) :
    contraction R M (ι R u) * lefschetzOperator (ι R m) =
      u m • 1 - lefschetzOperator (ι R m) * contraction R M (ι R u) :=
  LinearMap.ext fun α => contraction_ι_mul u m α

/-- The Lefschetz operator of a two-form raises the degree by two. -/
theorem lie_degreeOperator_lefschetzOperator (m n : M) :
    ⁅degreeOperator R M, lefschetzOperator (ι R m * ι R n)⁆ =
      2 • lefschetzOperator (ι R m * ι R n) := by
  refine LinearMap.ext fun α => ?_
  simp only [Ring.lie_def, LinearMap.sub_apply, End.mul_apply, lefschetzOperator,
    LinearMap.mulLeft_apply, LinearMap.smul_apply, mul_assoc, degreeOperator_ι_mul, mul_add]
  abel

/-- The contraction with a vector lowers the degree by one. -/
theorem lie_degreeOperator_contraction_ι (u : Dual R M) :
    degreeOperator R M * contraction R M (ι R u) =
      contraction R M (ι R u) * degreeOperator R M - contraction R M (ι R u) := by
  refine operator_ext ?_ fun m α h => ?_
  · simp only [End.mul_apply, LinearMap.sub_apply, contraction_ι_one,
      degreeOperator_of_mem (R := R) (M := M) (k := 0) SetLike.GradedOne.one_mem]
    simp
  · simp only [End.mul_apply, LinearMap.sub_apply] at h ⊢
    simp only [contraction_ι_mul, degreeOperator_ι_mul, map_sub, map_add, map_smul, h, mul_sub]
    abel

/-- Two operators that lower the degree by one have a product that lowers it by two. -/
private theorem lower_two {S : Type*} [Ring S] {d u v : S} (hu : d * u = u * d - u)
    (hv : d * v = v * d - v) : d * (u * v) - u * v * d = -(2 • (u * v)) := by
  rw [← mul_assoc, hu, sub_mul, mul_assoc, hv]
  noncomm_ring

/-- The contraction with a bivector lowers the degree by two. -/
theorem lie_degreeOperator_contraction (u v : Dual R M) :
    ⁅degreeOperator R M, contraction R M (ι R u * ι R v)⁆ =
      -(2 • contraction R M (ι R u * ι R v)) := by
  rw [map_mul, Ring.lie_def]
  exact lower_two (lie_degreeOperator_contraction_ι u) (lie_degreeOperator_contraction_ι v)

/-- The commutator of `x ∧ y` with the inverse bivector, from the relations of one pair. -/
private theorem commutator_same {S : Type*} [Ring S] {a c A C : S} (haA : A * a = 1 - a * A)
    (hcA : A * c = -(c * A)) (haC : C * a = -(a * C)) (hcC : C * c = 1 - c * C) :
    a * c * (C * A) - C * A * (a * c) = a * A + c * C - 1 := by
  have h : C * A * (a * c) = C * c - C * a * (A * c) := by
    rw [mul_assoc, ← mul_assoc A, haA, sub_mul, mul_sub, one_mul]
    simp only [mul_assoc]
  rw [h, haC, hcA, neg_mul_neg, mul_assoc a C, ← mul_assoc C c, hcC]
  noncomm_ring

/-- The operators of different pairs commute. -/
private theorem commutator_ne {S : Type*} [Ring S] {a c A C : S} (haA : A * a = -(a * A))
    (hcA : A * c = -(c * A)) (haC : C * a = -(a * C)) (hcC : C * c = -(c * C)) :
    a * c * (C * A) - C * A * (a * c) = 0 := by
  have h : C * A * (a * c) = -(C * a * (A * c)) := by
    rw [mul_assoc, ← mul_assoc A, haA]
    noncomm_ring
  rw [h, haC, hcA, neg_mul_neg, mul_assoc a C, ← mul_assoc C c, hcC]
  noncomm_ring

/-- For the two-form `ω = ∑ xⱼ ∧ yⱼ` in `n` pairs of one-forms that are a basis, and for the inverse
bivector `∑ yⱼ* ∧ xⱼ*`, the commutator of `L` and `Λ` is the degree minus `n`. -/
theorem lie_lefschetzOperator_contraction {σ : Type*} [Fintype σ] (b : Basis (σ ⊕ σ) R M) :
    ⁅lefschetzOperator (∑ j, ι R (b (.inl j)) * ι R (b (.inr j))),
        contraction R M (∑ j, ι R (b.coord (.inr j)) * ι R (b.coord (.inl j)))⁆ =
      degreeOperator R M - (Fintype.card σ : R) • 1 := by
  classical
  let a : σ → End R (ExteriorAlgebra R M) := fun j => lefschetzOperator (ι R (b (.inl j)))
  let c : σ → End R (ExteriorAlgebra R M) := fun j => lefschetzOperator (ι R (b (.inr j)))
  let A : σ → End R (ExteriorAlgebra R M) := fun j => contraction R M (ι R (b.coord (.inl j)))
  let C : σ → End R (ExteriorAlgebra R M) := fun j => contraction R M (ι R (b.coord (.inr j)))
  have hL : lefschetzOperator (∑ j, ι R (b (.inl j)) * ι R (b (.inr j))) = ∑ j, a j * c j := by
    refine LinearMap.ext fun α => ?_
    simp [lefschetzOperator, a, c, Finset.sum_mul, mul_assoc]
  have hΛ : contraction R M (∑ j, ι R (b.coord (.inr j)) * ι R (b.coord (.inl j))) =
      ∑ j, C j * A j := by
    simp [A, C]
  have hD : degreeOperator R M = ∑ j, (a j * A j + c j * C j) := by
    rw [degreeOperator_eq_sum b, Fintype.sum_sum_type, Finset.sum_add_distrib]
  have hne : ∀ i j, i ≠ j → a i * c i * (C j * A j) - C j * A j * (a i * c i) = 0 := fun i j h => by
    apply commutator_ne
    all_goals
      refine (contraction_mul_lefschetzOperator _ _).trans ?_
      simp [h]
      rfl
  have heq : ∀ i, a i * c i * (C i * A i) - C i * A i * (a i * c i) =
      a i * A i + c i * C i - 1 := fun i => by
    apply commutator_same
    all_goals
      refine (contraction_mul_lefschetzOperator _ _).trans ?_
      simp
      rfl
  have h2 : (∑ j, C j * A j) * ∑ i, a i * c i = ∑ i, ∑ j, C j * A j * (a i * c i) := by
    rw [Finset.sum_mul_sum, Finset.sum_comm]
  rw [hL, hΛ, hD, Ring.lie_def, h2, Finset.sum_mul_sum, ← Finset.sum_sub_distrib]
  have h3 : ∀ i, ∑ j, a i * c i * (C j * A j) - ∑ j, C j * A j * (a i * c i) =
      a i * A i + c i * C i - 1 := fun i => by
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i (fun j _ h => hne i j h.symm) (by simp),
      heq i]
  rw [Finset.sum_congr rfl fun i _ => h3 i, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Nat.cast_smul_eq_nsmul]

end Published3.Hodge.LefschetzSanity
