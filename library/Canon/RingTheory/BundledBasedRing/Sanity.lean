/-
Tests for bundled based rings.
-/
import Canon.RingTheory.BundledBasedRing
import Canon.Lemmas.ZPlusRing.Basic
import Canon.Lemmas.ZPlusRing.Examples
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.LinearAlgebra.StdBasis

/-!
# Tests for bundled based rings

* Examples: the rings with basis `1, ω` and `ω² = 1 + bω`, among them the Yang–Lee ring, and
  the ring of square integer matrices with the transposition of the matrix units.
* The examples of the source: the group ring of a group with the inversion, the ring of square
  matrices, which is a multifusion ring and not a fusion ring, and the representation ring of
  the symmetric group on three letters with the identity as involution.
* Every ring with a basis that satisfies `IsBasedRing` is, up to an isomorphism of rings that
  matches the bases, the ring and basis of a bundled based ring: the structure is the
  proposition with its involution recorded.
* The involution is determined by the ring and the basis, and an isomorphism of rings that
  matches the bases matches the involutions.
* Formula (3.2), the identity as the sum of the basis elements occurring in it, the cyclic
  symmetry of the structure constants and the central elements of a based ring of finite rank.
* The Gaussian integers with the basis `1, i`, the rings with basis `1, ω` and `ω² = 1 - ω` or
  `ω² = 2 + ω`, and the centre of the group ring of the symmetric group on three letters with
  its class sums are not the ring and basis of a bundled based ring; a bundled based ring need
  not be commutative, its involution need not be the identity and its identity need not be a
  basis element.
-/

namespace BundledBasedRing

universe u v

open Module

/-! ### Examples -/

section Quadratic

/-- In the ring with basis `1, ω` and `ω² = a + bω` the map `τ` is the coefficient of `1`. -/
theorem tau_quadratic (a b : ℤ) (x : QuadraticAlgebra ℤ a b) :
    ZPlusRingB.tau (QuadraticAlgebra.basis a b) x = x.re :=
  QuadraticAlgebra.constr_indicator_apply a b x

/-- In the ring with basis `1, ω` and `ω² = a + bω` the additive map that fixes both basis
elements reverses products: it is the identity and the ring is commutative. -/
theorem constr_quadratic_mul (a b : ℤ) (x y : QuadraticAlgebra ℤ a b) :
    (QuadraticAlgebra.basis a b).constr ℤ (fun i => QuadraticAlgebra.basis a b (id i)) (x * y) =
      (QuadraticAlgebra.basis a b).constr ℤ (fun i => QuadraticAlgebra.basis a b (id i)) y *
        (QuadraticAlgebra.basis a b).constr ℤ (fun i => QuadraticAlgebra.basis a b (id i)) x := by
  simp only [id]
  rw [QuadraticAlgebra.constr_basis_apply, QuadraticAlgebra.constr_basis_apply,
    QuadraticAlgebra.constr_basis_apply, mul_comm]

/-- In the ring with basis `1, ω` and `ω² = 1 + bω` the square of a basis element has
coefficient `1` at `1`. -/
theorem tau_quadratic_mul_self (b : ℤ) (j : Fin 2) :
    ZPlusRingB.tau (QuadraticAlgebra.basis 1 b)
      (QuadraticAlgebra.basis 1 b (id j) * QuadraticAlgebra.basis 1 b j) = 1 := by
  rw [tau_quadratic]
  fin_cases j <;>
    simp [QuadraticAlgebra.basis_zero_eq_one, QuadraticAlgebra.basis_one_eq_omega,
      QuadraticAlgebra.re_one]

/-- In the ring with basis `1, ω` and `ω² = a + bω` the product of the two different basis
elements has coefficient `0` at `1`. -/
theorem tau_quadratic_mul_of_ne (a b : ℤ) (i j : Fin 2) (h : i ≠ id j) :
    ZPlusRingB.tau (QuadraticAlgebra.basis a b)
      (QuadraticAlgebra.basis a b i * QuadraticAlgebra.basis a b j) = 0 := by
  rw [tau_quadratic]
  fin_cases i <;> fin_cases j <;>
    simp [QuadraticAlgebra.basis_zero_eq_one, QuadraticAlgebra.basis_one_eq_omega] at h ⊢

/-- Example. The ring with basis `1, ω` and `ω² = 1 + bω`, for a natural number `b`; the
involution is the identity. -/
noncomputable def quadratic (b : ℕ) : BundledBasedRing.{0} where
  carrier := QuadraticAlgebra ℤ 1 b
  Index := Fin 2
  basis := QuadraticAlgebra.basis (1 : ℤ) (b : ℤ)
  isBasedRing :=
    ⟨⟨QuadraticAlgebra.basis_repr_mul_nonneg 1 b zero_le_one (Int.natCast_nonneg b),
      QuadraticAlgebra.basis_repr_one_nonneg 1 b⟩, id, fun _ => rfl, constr_quadratic_mul 1 b,
      tau_quadratic_mul_self b, tau_quadratic_mul_of_ne 1 b⟩
  star := id
  star_involutive _ := rfl
  star_mul := constr_quadratic_mul 1 b
  tau_star_mul := tau_quadratic_mul_self b
  tau_mul_of_ne := tau_quadratic_mul_of_ne 1 b

/-- Example. The Yang–Lee ring: basis `1, X` with `X² = 1 + X`, the involution being the
identity. -/
noncomputable def yangLee : BundledBasedRing.{0} :=
  quadratic 1

/-- Value. The first basis element of the Yang–Lee ring is the identity. -/
theorem yangLee_basis_zero : yangLee.basis (0 : Fin 2) = 1 :=
  QuadraticAlgebra.basis_zero_eq_one 1 _

/-- Value. In the Yang–Lee ring `X * X = 1 + X`. -/
theorem yangLee_basis_one_mul_basis_one :
    yangLee.basis (1 : Fin 2) * yangLee.basis (1 : Fin 2) = 1 + yangLee.basis (1 : Fin 2) := by
  have h := QuadraticAlgebra.basis_one_mul_basis_one (1 : ℤ) ((1 : ℕ) : ℤ)
  rw [QuadraticAlgebra.basis_zero_eq_one, one_smul, Nat.cast_one, one_smul] at h
  exact h

/-- The Yang–Lee ring is a fusion ring. -/
theorem isFusionRing_yangLee : IsFusionRing yangLee.basis :=
  ⟨yangLee.isBasedRing, ⟨(0 : Fin 2), yangLee_basis_zero⟩, Finite.of_fintype (Fin 2)⟩

end Quadratic

section Matrices

variable (n : Type u) [Fintype n] [DecidableEq n]

/-- In the ring of square integer matrices the map `τ` is the trace. -/
theorem tau_matrix (M : Matrix n n ℤ) : ZPlusRingB.tau (Matrix.stdBasis ℤ n n) M = M.trace :=
  Matrix.stdBasis_constr_indicator_apply M

/-- The additive map that exchanges the two indices of the matrix units is the transposition,
which reverses products. -/
theorem constr_swap_matrix_mul (x y : Matrix n n ℤ) :
    (Matrix.stdBasis ℤ n n).constr ℤ (fun p => Matrix.stdBasis ℤ n n p.swap) (x * y) =
      (Matrix.stdBasis ℤ n n).constr ℤ (fun p => Matrix.stdBasis ℤ n n p.swap) y *
        (Matrix.stdBasis ℤ n n).constr ℤ (fun p => Matrix.stdBasis ℤ n n p.swap) x := by
  rw [Matrix.stdBasis_constr_swap_apply, Matrix.stdBasis_constr_swap_apply,
    Matrix.stdBasis_constr_swap_apply, Matrix.transpose_mul]

/-- Example. The ring of square integer matrices with the basis of matrix units; the
involution exchanges the two indices of a matrix unit, so that the induced map is the
transposition. -/
noncomputable def matrixRing : BundledBasedRing.{u} where
  carrier := Matrix n n ℤ
  Index := n × n
  basis := Matrix.stdBasis ℤ n n
  isBasedRing :=
    ⟨⟨fun p q r => Matrix.stdBasis_repr_mul_nonneg p q r,
      fun p => Matrix.stdBasis_repr_one_nonneg p⟩, Prod.swap, Prod.swap_swap,
      constr_swap_matrix_mul n,
      fun j => by rw [tau_matrix, Matrix.trace_stdBasis_mul_stdBasis, if_pos rfl],
      fun i j h => by rw [tau_matrix, Matrix.trace_stdBasis_mul_stdBasis, if_neg h]⟩
  star := Prod.swap
  star_involutive := Prod.swap_swap
  star_mul := constr_swap_matrix_mul n
  tau_star_mul j := by
    rw [tau_matrix, Matrix.trace_stdBasis_mul_stdBasis, if_pos rfl]
  tau_mul_of_ne i j h := by
    rw [tau_matrix, Matrix.trace_stdBasis_mul_stdBasis, if_neg h]

end Matrices

/-! ### The proposition `IsBasedRing` -/

section Link

/-- A ring with a basis is a based ring in the sense of `IsBasedRing` exactly when it is, up
to an isomorphism of rings that matches the bases, the ring and basis of a bundled based
ring. -/
theorem isBasedRing_iff_exists {ι A : Type u} [Ring A] (b : Basis ι ℤ A) :
    IsBasedRing b ↔ ∃ (R : BundledBasedRing.{u}) (e : R.carrier ≃+* A) (f : R.Index ≃ ι),
      ∀ i, e (R.basis i) = b (f i) := by
  constructor
  · rintro ⟨hz, star, hinv, hanti, h1, h0⟩
    exact ⟨⟨A, ι, b, ⟨hz, star, hinv, hanti, h1, h0⟩, star, hinv, hanti, h1, h0⟩,
      RingEquiv.refl A, Equiv.refl ι, fun _ => rfl⟩
  · rintro ⟨R, e, f, h⟩
    exact R.isBasedRing.of_ringEquiv b e f h

/-- The involution of a bundled based ring is determined by its ring and its basis: a map
`s` of the index set with `τ (basis (s j) * basis j) = 1` for all `j` is the involution. -/
theorem eq_star_of_tau (R : BundledBasedRing.{u}) (s : R.Index → R.Index)
    (h : ∀ j, ZPlusRingB.tau R.basis (R.basis (s j) * R.basis j) = 1) : s = R.star :=
  ZPlusRingB.star_unique h R.tau_mul_of_ne

/-- An isomorphism of rings that matches the bases of two bundled based rings matches their
involutions. -/
theorem map_star (R : BundledBasedRing.{u}) (S : BundledBasedRing.{v})
    (e : R.carrier ≃+* S.carrier) (f : R.Index ≃ S.Index)
    (h : ∀ i, e (R.basis i) = S.basis (f i)) (i : R.Index) : f (R.star i) = S.star (f i) := by
  by_contra hne
  have h0 := S.tau_mul_of_ne _ _ hne
  rw [← h, ← h, ← map_mul, ZPlusRingB.tau_ringEquiv R.basis S.basis e f h, R.tau_star_mul] at h0
  exact one_ne_zero h0

end Link

/-! ### Properties -/

section Properties

variable (R : BundledBasedRing.{u})

/-- The structure constants of a bundled based ring are `≥ 0`. -/
theorem repr_mul_nonneg (i j k : R.Index) : 0 ≤ R.basis.repr (R.basis i * R.basis j) k :=
  R.isBasedRing.1.1 i j k

/-- Formula (3.2): `τ (basis i * basis j)` is `1` when `i = j*` and `0` otherwise. -/
theorem tau_basis_mul_basis [DecidableEq R.Index] (i j : R.Index) :
    ZPlusRingB.tau R.basis (R.basis i * R.basis j) = if i = R.star j then 1 else 0 :=
  ZPlusRingB.tau_basis_mul_basis R.tau_star_mul R.tau_mul_of_ne i j

/-- `τ (x * y) = τ (y * x)`. -/
theorem tau_mul_comm (x y : R.carrier) :
    ZPlusRingB.tau R.basis (x * y) = ZPlusRingB.tau R.basis (y * x) :=
  ZPlusRingB.tau_mul_comm R.star_involutive R.tau_star_mul R.tau_mul_of_ne x y

/-- The additive map induced by the involution fixes the identity. -/
theorem constr_star_one : R.basis.constr ℤ (fun i => R.basis (R.star i)) 1 = 1 :=
  ZPlusRingB.constr_star_one R.star_involutive R.star_mul

/-- Proposition 3.1.4: the identity is the sum of the basis elements that occur in it. -/
theorem one_eq_finsum : (1 : R.carrier) = ∑ᶠ i ∈ ZPlusRingB.unitIndices R.basis, R.basis i :=
  ZPlusRingB.one_eq_finsum R.star_involutive R.star_mul R.tau_star_mul R.tau_mul_of_ne

/-- Exercise 3.1.5 (i): a basis element occurring in the identity is idempotent. -/
theorem basis_mul_self_of_mem_unitIndices {i : R.Index}
    (hi : i ∈ ZPlusRingB.unitIndices R.basis) : R.basis i * R.basis i = R.basis i :=
  ZPlusRingB.basis_mul_self_of_mem_unitIndices R.isBasedRing.1 hi

/-- Exercise 3.1.5 (i): two distinct basis elements occurring in the identity have product
zero. -/
theorem basis_mul_basis_eq_zero_of_mem_unitIndices {i j : R.Index}
    (hi : i ∈ ZPlusRingB.unitIndices R.basis) (hj : j ∈ ZPlusRingB.unitIndices R.basis)
    (hij : i ≠ j) : R.basis i * R.basis j = 0 :=
  ZPlusRingB.basis_mul_basis_eq_zero_of_mem_unitIndices R.isBasedRing.1 hi hj hij

/-- Exercise 3.1.5 (i): the involution fixes the indices occurring in the identity. -/
theorem star_eq_self_of_mem_unitIndices {i : R.Index}
    (hi : i ∈ ZPlusRingB.unitIndices R.basis) : R.star i = i :=
  ZPlusRingB.star_eq_self_of_mem_unitIndices R.isBasedRing.1 R.tau_mul_of_ne hi

/-- Proposition 3.1.6: the structure constant `c i j (k*)` is invariant under cyclic
permutations of `i, j, k`. -/
theorem repr_mul_star_cyclic (i j k : R.Index) :
    R.basis.repr (R.basis i * R.basis j) (R.star k) =
      R.basis.repr (R.basis j * R.basis k) (R.star i) :=
  ZPlusRingB.repr_mul_star_cyclic R.star_involutive R.tau_star_mul R.tau_mul_of_ne i j k

/-- Proposition 3.1.8: in a bundled based ring of finite rank the element
`∑ i, basis i * x * basis (i*)` is central. -/
theorem sum_basis_mul_mul_star_comm [Fintype R.Index] (x y : R.carrier) :
    y * ∑ i, R.basis i * x * R.basis (R.star i) =
      (∑ i, R.basis i * x * R.basis (R.star i)) * y :=
  ZPlusRingB.sum_basis_mul_mul_star_comm R.star_involutive R.tau_star_mul R.tau_mul_of_ne x y

end Properties

/-! ### What is not a bundled based ring, and what is -/

section NonExamples

/-- The Gaussian integers with the basis `1, i` are not the ring and basis of a bundled based
ring: `i * i = -1`. -/
theorem not_exists_gaussian :
    ¬ ∃ (R : BundledBasedRing.{0}) (e : R.carrier ≃+* QuadraticAlgebra ℤ (-1) 0)
      (f : R.Index ≃ Fin 2), ∀ i, e (R.basis i) = QuadraticAlgebra.basis (-1) 0 (f i) := by
  rw [← isBasedRing_iff_exists]
  intro h
  have h0 := h.1.1 1 1 0
  rw [QuadraticAlgebra.basis_repr_mul] at h0
  simp at h0

/-- The ring with basis `1, ω` and `ω * ω = 1 - ω` is not the ring and basis of a bundled
based ring, although formula (3.2) holds in it with the identity as involution: the coordinate
of `ω * ω` at `ω` is `-1`. -/
theorem not_exists_quadratic_one_neg_one :
    ¬ ∃ (R : BundledBasedRing.{0}) (e : R.carrier ≃+* QuadraticAlgebra ℤ 1 (-1))
      (f : R.Index ≃ Fin 2), ∀ i, e (R.basis i) = QuadraticAlgebra.basis 1 (-1) (f i) := by
  rw [← isBasedRing_iff_exists]
  intro h
  have h0 := h.1.1 1 1 1
  rw [QuadraticAlgebra.basis_repr_mul] at h0
  simp at h0

/-- The ring of real representations of the cyclic group of order three, with basis `1, V`
and `V * V = 2 + V`, is not the ring and basis of a bundled based ring: `V * V` contains the
identity twice. -/
theorem not_exists_realRep :
    ¬ ∃ (R : BundledBasedRing.{0}) (e : R.carrier ≃+* QuadraticAlgebra ℤ 2 1)
      (f : R.Index ≃ Fin 2), ∀ i, e (R.basis i) = QuadraticAlgebra.basis 2 1 (f i) := by
  rw [← isBasedRing_iff_exists]
  have h2 : ZPlusRingB.tau (QuadraticAlgebra.basis (2 : ℤ) 1)
      (QuadraticAlgebra.basis 2 1 1 * QuadraticAlgebra.basis 2 1 1) = 2 := by
    rw [tau_quadratic, QuadraticAlgebra.basis_one_eq_omega]
    simp
  exact not_isBasedRing_of_tau _ 1 1 (by rw [h2]; decide) (by rw [h2]; decide)

/-- Example 3.1.9 (iii): the centre of the group ring of the symmetric group on three letters,
with the basis of class sums `1, c, t`, is not the ring and basis of a bundled based ring:
`τ (c * c) = 2`. -/
theorem not_exists_centerS3 :
    ¬ ∃ (R : BundledBasedRing.{0}) (e : R.carrier ≃+* StructureConstants.centerS3.Carrier)
      (f : R.Index ≃ Fin 3), ∀ i, e (R.basis i) = StructureConstants.centerS3.basis (f i) := by
  rw [← isBasedRing_iff_exists]
  exact not_isBasedRing_of_tau _ 1 1
    (by rw [StructureConstants.tau_basis_mul_basis]; decide)
    (by rw [StructureConstants.tau_basis_mul_basis]; decide)

/-- A bundled based ring need not be commutative: in the ring of `2 × 2` matrices the two
products of the matrix units `E₀₁` and `E₁₀` differ. -/
theorem exists_not_mul_comm : ∃ R : BundledBasedRing.{0}, ¬ ∀ x y : R.carrier, x * y = y * x := by
  refine ⟨matrixRing (Fin 2), fun h => ?_⟩
  have h1 : Matrix.stdBasis ℤ (Fin 2) (Fin 2) (0, 1) * Matrix.stdBasis ℤ (Fin 2) (Fin 2) (1, 0) =
      Matrix.stdBasis ℤ (Fin 2) (Fin 2) (1, 0) * Matrix.stdBasis ℤ (Fin 2) (Fin 2) (0, 1) :=
    h _ _
  rw [Matrix.stdBasis_mul_stdBasis, Matrix.stdBasis_mul_stdBasis, if_pos rfl, if_pos rfl] at h1
  exact absurd ((Matrix.stdBasis ℤ (Fin 2) (Fin 2)).injective h1) (by decide)

/-- The involution of a bundled based ring need not be the identity: in the ring of `2 × 2`
matrices it exchanges the matrix units `E₀₁` and `E₁₀`. -/
theorem exists_star_ne : ∃ (R : BundledBasedRing.{0}) (i : R.Index), R.star i ≠ i :=
  ⟨matrixRing (Fin 2), ((0, 1) : Fin 2 × Fin 2), fun h => absurd (congrArg Prod.fst h) (by decide)⟩

/-- The identity of a bundled based ring need not be a basis element: in the ring of `2 × 2`
matrices no matrix unit is the identity. -/
theorem exists_forall_basis_ne_one : ∃ R : BundledBasedRing.{0}, ∀ i, R.basis i ≠ 1 := by
  refine ⟨matrixRing (Fin 2), ?_⟩
  rintro ⟨i, j⟩ h
  have hk : Matrix.stdBasis ℤ (Fin 2) (Fin 2) (i, j) (i + 1) (i + 1) =
      (1 : Matrix (Fin 2) (Fin 2) ℤ) (i + 1) (i + 1) := congrFun (congrFun h (i + 1)) (i + 1)
  rw [Matrix.stdBasis_eq_single, Matrix.one_apply_eq, Matrix.single_apply] at hk
  fin_cases i <;> simp at hk

end NonExamples

/-! ### The examples of the source -/

section SourceExamples

/-- Example. The integral group ring of a group `G`, with the group elements as basis, is the
ring and basis of a bundled based ring, whose involution is the inversion of `G`. -/
theorem exists_groupRing (G : Type u) [Group G] :
    ∃ (R : BundledBasedRing.{u}) (e : R.carrier ≃+* MonoidAlgebra ℤ G) (f : R.Index ≃ G),
      (∀ i, e (R.basis i) = MonoidAlgebra.of ℤ G (f i)) ∧ ∀ i, f (R.star i) = (f i)⁻¹ := by
  classical
  have hτ : ∀ x : MonoidAlgebra ℤ G, ZPlusRingB.tau (MonoidAlgebra.basis G ℤ) x = x.coeff 1 :=
    MonoidAlgebra.basis_constr_indicator_apply
  have h1 : ∀ g : G, ZPlusRingB.tau (MonoidAlgebra.basis G ℤ)
      (MonoidAlgebra.basis G ℤ g⁻¹ * MonoidAlgebra.basis G ℤ g) = 1 := fun g => by
    rw [hτ, MonoidAlgebra.coeff_basis_mul_basis_one, if_pos rfl]
  have h0 : ∀ g h : G, g ≠ h⁻¹ → ZPlusRingB.tau (MonoidAlgebra.basis G ℤ)
      (MonoidAlgebra.basis G ℤ g * MonoidAlgebra.basis G ℤ h) = 0 := fun g h hne => by
    rw [hτ, MonoidAlgebra.coeff_basis_mul_basis_one, if_neg hne]
  exact ⟨⟨MonoidAlgebra ℤ G, G, MonoidAlgebra.basis G ℤ,
    ⟨⟨fun g h k => MonoidAlgebra.basis_repr_mul_nonneg g h k,
      fun g => MonoidAlgebra.basis_repr_one_nonneg g⟩, fun g => g⁻¹, inv_inv,
      MonoidAlgebra.basis_constr_inv_mul, h1, h0⟩, fun g => g⁻¹, inv_inv,
    MonoidAlgebra.basis_constr_inv_mul, h1, h0⟩,
    RingEquiv.refl _, Equiv.refl G, fun _ => rfl, fun _ => rfl⟩

/-- Example. For a finite group the group ring, with the group elements as basis, is a fusion
ring. -/
theorem exists_groupRing_isFusionRing (G : Type u) [Group G] [Finite G] :
    ∃ (R : BundledBasedRing.{u}) (e : R.carrier ≃+* MonoidAlgebra ℤ G) (f : R.Index ≃ G),
      (∀ i, e (R.basis i) = MonoidAlgebra.of ℤ G (f i)) ∧ IsFusionRing R.basis := by
  obtain ⟨R, e, f, h, -⟩ := exists_groupRing G
  refine ⟨R, e, f, h, R.isBasedRing, ⟨f.symm 1, e.injective ?_⟩, Finite.of_equiv G f.symm⟩
  rw [h, Equiv.apply_symm_apply, map_one, map_one]

/-- In the ring of square matrices the basis elements occurring in the identity are the
diagonal matrix units. -/
theorem unitIndices_matrixRing (n : Type u) [Fintype n] [DecidableEq n] :
    ZPlusRingB.unitIndices (matrixRing n).basis = {p : n × n | p.1 = p.2} :=
  Matrix.setOf_stdBasis_repr_one_ne_zero

/-- The ring of square matrices of any finite size is a multifusion ring. -/
theorem isMultifusionRing_matrixRing (n : Type u) [Fintype n] [DecidableEq n] :
    IsMultifusionRing (matrixRing n).basis :=
  ⟨(matrixRing n).isBasedRing, Finite.of_fintype (n × n)⟩

/-- The ring of `2 × 2` matrices is not a fusion ring. -/
theorem not_isFusionRing_matrixRing_two : ¬ IsFusionRing (matrixRing (Fin 2)).basis := by
  rintro ⟨-, ⟨⟨p, q⟩, hi⟩, -⟩
  have hk : Matrix.stdBasis ℤ (Fin 2) (Fin 2) (p, q) (p + 1) (p + 1) =
      (1 : Matrix (Fin 2) (Fin 2) ℤ) (p + 1) (p + 1) := congrFun (congrFun hi (p + 1)) (p + 1)
  rw [Matrix.stdBasis_eq_single, Matrix.one_apply_eq, Matrix.single_apply] at hk
  fin_cases p <;> simp at hk

/-- Example. The representation ring of the symmetric group on three letters, with basis
`1, χ, V` and `χ² = 1`, `χV = Vχ = V`, `V² = 1 + χ + V`, is the ring and basis of a bundled
based ring, whose involution is the identity. -/
theorem exists_repS3 :
    ∃ (R : BundledBasedRing.{0}) (e : R.carrier ≃+* StructureConstants.repS3.Carrier)
      (f : R.Index ≃ Fin 3),
      (∀ i, e (R.basis i) = StructureConstants.repS3.basis (f i)) ∧ ∀ i, R.star i = i := by
  obtain ⟨R, e, f, h⟩ := (isBasedRing_iff_exists StructureConstants.repS3.basis).1
    (StructureConstants.repS3.isBasedRing_basis id (by decide) (by decide) (by decide)
      (by decide) (by decide))
  refine ⟨R, e, f, h, fun i => ?_⟩
  have hid : (id : R.Index → R.Index) = R.star := by
    refine eq_star_of_tau R id fun j => ?_
    rw [id, ← ZPlusRingB.tau_ringEquiv R.basis StructureConstants.repS3.basis e f h, map_mul, h,
      StructureConstants.tau_basis_mul_basis]
    generalize f j = m
    revert m
    decide
  exact (congrFun hid i).symm

end SourceExamples

end BundledBasedRing
