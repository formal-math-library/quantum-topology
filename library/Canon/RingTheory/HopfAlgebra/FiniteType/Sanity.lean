import Canon.RingTheory.HopfAlgebra.FiniteType
import Mathlib.RingTheory.Bialgebra.GroupLike
import Mathlib.RingTheory.Bialgebra.MonoidAlgebra

/-!
# Tests for semigroup-like elements

Tests of `IsSemigroupLikeElem`: the basis elements of a monoid algebra and the powers of the
variable in Laurent polynomials are semigroup-like, a sum of two distinct basis elements and a
primitive generator of a free algebra are not, the semigroup-like elements are closed under
multiplication, and over a field they are `0` together with the elements that Mathlib calls
group-like.
-/

namespace SemigroupLikeSanity

open TensorProduct Coalgebra

section Coalgebra

variable {R A B : Type*} [CommSemiring R] [AddCommMonoid A] [Module R A] [Coalgebra R A]
  [AddCommMonoid B] [Module R B] [Coalgebra R B]

/-- Degenerate case: `0` is semigroup-like in every coalgebra, as `δ(0) = 0 = 0 ⊗ 0`. -/
theorem isSemigroupLikeElem_zero : IsSemigroupLikeElem R (0 : A) := by
  unfold IsSemigroupLikeElem
  rw [map_zero, zero_tmul]

/-- Property: an element that Mathlib calls group-like (`ε(a) = 1` and `δ(a) = a ⊗ a`) is
semigroup-like. -/
theorem isSemigroupLikeElem_of_isGroupLikeElem {a : A} (h : IsGroupLikeElem R a) :
    IsSemigroupLikeElem R a :=
  h.comul_eq_tmul_self

/-- Property: the counit fixes a semigroup-like element up to the scalar it returns:
`ε(a) • a = a`, by the counit axiom applied to `δ(a) = a ⊗ a`. -/
theorem counit_smul_self {a : A} (h : IsSemigroupLikeElem R a) : counit (R := R) a • a = a := by
  have h' : comul (R := R) a = a ⊗ₜ[R] a := h
  have key := congrArg (TensorProduct.lid R A) (Coalgebra.rTensor_counit_comul (R := R) a)
  rw [h', LinearMap.rTensor_tmul, TensorProduct.lid_tmul, TensorProduct.lid_tmul, one_smul] at key
  exact key

/-- Property: a homomorphism of coalgebras sends semigroup-like elements to semigroup-like
elements. -/
theorem isSemigroupLikeElem_map (f : A →ₗc[R] B) {a : A} (h : IsSemigroupLikeElem R a) :
    IsSemigroupLikeElem R (f a) := by
  have h' : comul (R := R) a = a ⊗ₜ[R] a := h
  unfold IsSemigroupLikeElem
  rw [← CoalgHomClass.map_comp_comul_apply, h', TensorProduct.map_tmul]
  rfl

end Coalgebra

section Field

variable {F A : Type*} [Field F]

/-- Characterisation: in a coalgebra over a field the semigroup-like elements are `0` and the
elements with `ε(a) = 1` and `δ(a) = a ⊗ a`; so the notion differs from Mathlib's group-like
elements exactly by admitting `0`. -/
theorem isSemigroupLikeElem_iff_eq_zero_or_isGroupLikeElem [AddCommGroup A] [Module F A]
    [Coalgebra F A] (a : A) : IsSemigroupLikeElem F a ↔ a = 0 ∨ IsGroupLikeElem F a := by
  constructor
  · intro h
    by_cases ha : a = 0
    · exact Or.inl ha
    · refine Or.inr ⟨?_, h⟩
      have key : (counit (R := F) a - 1) • a = 0 := by
        rw [sub_smul, one_smul, counit_smul_self h, sub_self]
      rcases smul_eq_zero.1 key with h0 | h0
      · exact sub_eq_zero.1 h0
      · exact absurd h0 ha
  · rintro (rfl | h)
    · exact isSemigroupLikeElem_zero
    · exact isSemigroupLikeElem_of_isGroupLikeElem h

/-- Link with the source's group-like elements: a semigroup-like element of a non-zero bialgebra
over a field that is invertible has counit `1`, so it is group-like in Mathlib's sense. -/
theorem isGroupLikeElem_of_isUnit [Ring A] [Bialgebra F A] [Nontrivial A] {a : A}
    (h : IsSemigroupLikeElem F a) (hu : IsUnit a) : IsGroupLikeElem F a :=
  ((isSemigroupLikeElem_iff_eq_zero_or_isGroupLikeElem a).1 h).resolve_left hu.ne_zero

/-- Value: in a field, seen as a bialgebra over itself, the semigroup-like elements are exactly
`0` and `1`. -/
theorem isSemigroupLikeElem_self_iff (r : F) : IsSemigroupLikeElem F r ↔ r = 0 ∨ r = 1 := by
  rw [isSemigroupLikeElem_iff_eq_zero_or_isGroupLikeElem, isGroupLikeElem_self]

end Field

section Bialgebra

variable {R A : Type*} [CommSemiring R] [Semiring A] [Bialgebra R A]

/-- Property: the unit of a bialgebra is semigroup-like. -/
theorem isSemigroupLikeElem_one : IsSemigroupLikeElem R (1 : A) :=
  Bialgebra.comul_one

/-- Property: the semigroup-like elements of a bialgebra are closed under multiplication, since
the comultiplication is multiplicative. -/
theorem isSemigroupLikeElem_mul {a b : A} (ha : IsSemigroupLikeElem R a)
    (hb : IsSemigroupLikeElem R b) : IsSemigroupLikeElem R (a * b) := by
  have ha' : comul (R := R) a = a ⊗ₜ[R] a := ha
  have hb' : comul (R := R) b = b ⊗ₜ[R] b := hb
  unfold IsSemigroupLikeElem
  rw [Bialgebra.comul_mul, ha', hb', Algebra.TensorProduct.tmul_mul_tmul]

end Bialgebra

section MonoidAlgebra

variable {F M : Type*} [Field F] [Monoid M]

/-- Example: every basis element `m` of the monoid algebra `F[M]` is semigroup-like. -/
theorem isSemigroupLikeElem_of (m : M) : IsSemigroupLikeElem F (MonoidAlgebra.of F M m) :=
  isSemigroupLikeElem_of_isGroupLikeElem (MonoidAlgebra.isGroupLikeElem_of m)

/-- Value: the semigroup-like elements of the monoid algebra `F[M]` over a field are `0` and the
basis elements `m ∈ M`, and nothing else. -/
theorem isSemigroupLikeElem_monoidAlgebra_iff (x : MonoidAlgebra F M) :
    IsSemigroupLikeElem F x ↔ x = 0 ∨ x ∈ Set.range (MonoidAlgebra.of F M) := by
  rw [isSemigroupLikeElem_iff_eq_zero_or_isGroupLikeElem,
    MonoidAlgebra.isGroupLikeElem_iff_mem_range_of]

/-- Non-example: the sum of two distinct basis elements of `F[M]` is not semigroup-like:
`δ(m + n) = m ⊗ m + n ⊗ n`, which lacks the cross terms of `(m + n) ⊗ (m + n)`. -/
theorem not_isSemigroupLikeElem_of_add_of {m n : M} (hmn : m ≠ n) :
    ¬ IsSemigroupLikeElem F (MonoidAlgebra.of F M m + MonoidAlgebra.of F M n) := by
  intro h
  have hm : IsGroupLikeElem F (MonoidAlgebra.of F M m) := MonoidAlgebra.isGroupLikeElem_of m
  have hn : IsGroupLikeElem F (MonoidAlgebra.of F M n) := MonoidAlgebra.isGroupLikeElem_of n
  have hc := counit_smul_self h
  rw [map_add, hm.counit_eq_one, hn.counit_eq_one] at hc
  have h2 := congrArg (fun x : MonoidAlgebra F M => x.coeff m) hc
  simp [hmn.symm] at h2

end MonoidAlgebra

/-- Example: each power `T ^ n` of the variable, `n ∈ ℤ`, is semigroup-like in the bialgebra of
Laurent polynomials over `ℚ`. -/
theorem isSemigroupLikeElem_laurent_T (n : ℤ) :
    IsSemigroupLikeElem ℚ (LaurentPolynomial.T n : LaurentPolynomial ℚ) :=
  LaurentPolynomial.comul_T n

/-- Non-example: `1 + T` is not semigroup-like in the Laurent polynomials over `ℚ`. -/
theorem not_isSemigroupLikeElem_laurent_one_add_T :
    ¬ IsSemigroupLikeElem ℚ (1 + LaurentPolynomial.T 1 : LaurentPolynomial ℚ) := by
  intro h
  have hc := counit_smul_self h
  rw [map_add, Bialgebra.counit_one, LaurentPolynomial.counit_T] at hc
  have h2 := congrArg (fun x : LaurentPolynomial ℚ => x.coeff 0) hc
  rw [← LaurentPolynomial.T_zero] at h2
  simp only [LaurentPolynomial.T] at h2
  simp [-LaurentPolynomial.single_eq_C_mul_T] at h2

/-- Degenerate case over `ℚ`: `0` is semigroup-like, although its counit is `0`, not `1`. -/
theorem isSemigroupLikeElem_rat_zero : IsSemigroupLikeElem ℚ (0 : ℚ) :=
  isSemigroupLikeElem_zero

/-- Non-example: `2 ∈ ℚ` is not semigroup-like, as `δ(2) = 2 • (1 ⊗ 1)` and
`2 ⊗ 2 = 4 • (1 ⊗ 1)`. -/
theorem not_isSemigroupLikeElem_rat_two : ¬ IsSemigroupLikeElem ℚ (2 : ℚ) := by
  rw [isSemigroupLikeElem_self_iff]
  norm_num

/-- Non-example: a generator `x` of the free algebra `ℚ⟨X⟩`, which is primitive for the
comultiplication `δ(x) = x ⊗ 1 + 1 ⊗ x`, is not semigroup-like: its counit is `0`, so
`ε(x) • x = x` would force `x = 0`. -/
theorem not_isSemigroupLikeElem_freeAlgebra_ι {X : Type} (x : X) :
    ¬ IsSemigroupLikeElem ℚ (FreeAlgebra.ι ℚ x) := by
  intro h
  have hc := counit_smul_self h
  have h0 : counit (R := ℚ) (FreeAlgebra.ι ℚ x) = 0 := by
    change FreeAlgebra.algebraMapInv (FreeAlgebra.ι ℚ x) = 0
    simp [FreeAlgebra.algebraMapInv]
  rw [h0, zero_smul] at hc
  exact FreeAlgebra.ι_ne_zero (R := ℚ) x hc.symm

end SemigroupLikeSanity
