/-
Tests for `ℤ₊`-rings, based rings, fusion rings and their isomorphisms.
-/
import Canon.Lemmas.PerronFrobenius.UnitalBased
import Canon.Lemmas.ZPlusRing.Basic
import Canon.Lemmas.ZPlusRing.Examples
import Canon.RingTheory.ZPlusRing
import Canon.RingTheory.ZPlusRing.Basic
import Canon.TensorCat.Grothendieck.Sanity
import Mathlib.Algebra.Group.TypeTags.Finite
import Mathlib.Algebra.MonoidAlgebra.MapDomain
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.LinearAlgebra.StdBasis

/-!
# Tests for `ℤ₊`-rings

The examples are those of Etingof–Gelaki–Nikshych–Ostrik, Example 3.1.9, on Mathlib's rings:

* matrix rings `Matₙ(ℤ)` with the matrix units `Matrix.stdBasis ℤ n n`;
* group rings `ℤG` with the group elements `MonoidAlgebra.basis G ℤ`;
* the rank two rings with `ω² = a + bω`, Mathlib's `QuadraticAlgebra ℤ a b` with the basis
  `1, ω`: the Yang–Lee ring is `a = b = 1`, the ring of real representations of the cyclic
  group of order three is `a = 2`, `b = 1`, and the Gaussian integers are `a = -1`, `b = 0`;
* the Ising ring, the representation ring of `S₃`, the centre of the group ring of `S₃` and
  the cubic ring `ℤ[x] / (x³ - 2x² - 1)`, built from their structure constants;
* the representation ring of `SU(2)`: the polynomial ring `ℤ[X]` with the basis of the
  polynomials `Polynomial.Chebyshev.S ℤ i`, which obeys the Clebsch–Gordan rule;
* the Grothendieck ring of the category of `G`-graded vector spaces with associativity twisted
  by a `3`-cocycle, which is isomorphic to the group ring `ℤG` as a based ring.

Two further families show the dependence on the basis and the case of several summands of the
identity: the ring `ℤ` with the basis `1` and with the basis `-1`, and the rings `ℤ^ι` with
the basis of the primitive idempotents `Pi.basisFun ℤ ι`.
-/

namespace ZPlusRingSanity

open Module

/-! ### Matrix rings -/

section Matrices

variable (n : Type*) [Fintype n] [DecidableEq n]

/-- The ring of square integer matrices with the basis of matrix units is a `ℤ₊`-ring. -/
theorem isZPlusRing_matrix : IsZPlusRing (Matrix.stdBasis ℤ n n) :=
  ⟨fun p q r => Matrix.stdBasis_repr_mul_nonneg p q r, fun p => Matrix.stdBasis_repr_one_nonneg p⟩

/-- The matrix units form a `ℤ₊`-basis of the ring of square integer matrices: a product of
two matrix units is a matrix unit or zero. -/
theorem isZPlusBasis_matrix : IsZPlusBasis (Matrix.stdBasis ℤ n n) :=
  fun p q r => Matrix.stdBasis_repr_mul_nonneg p q r

/-- In the matrix ring the basis elements occurring in the identity are the diagonal matrix
units. -/
theorem unitIndices_matrix :
    ZPlusRingB.unitIndices (Matrix.stdBasis ℤ n n) = {p | p.1 = p.2} :=
  Matrix.setOf_stdBasis_repr_one_ne_zero

/-- In the matrix ring the map `τ` is the trace. -/
theorem tau_matrix (M : Matrix n n ℤ) : ZPlusRingB.tau (Matrix.stdBasis ℤ n n) M = M.trace :=
  Matrix.stdBasis_constr_indicator_apply M

/-- The matrix ring is a based ring; the involution is the transposition of the indices. -/
theorem isBasedRing_matrix : IsBasedRing (Matrix.stdBasis ℤ n n) := by
  refine ⟨isZPlusRing_matrix n, Prod.swap, Prod.swap_swap, fun x y => ?_, fun j => ?_,
    fun i j h => ?_⟩
  · rw [Matrix.stdBasis_constr_swap_apply, Matrix.stdBasis_constr_swap_apply,
      Matrix.stdBasis_constr_swap_apply, Matrix.transpose_mul]
  · rw [tau_matrix, Matrix.trace_stdBasis_mul_stdBasis, if_pos rfl]
  · rw [tau_matrix, Matrix.trace_stdBasis_mul_stdBasis, if_neg h]

/-- The matrix ring is a multifusion ring. -/
theorem isMultifusionRing_matrix : IsMultifusionRing (Matrix.stdBasis ℤ n n) :=
  ⟨isBasedRing_matrix n, inferInstance⟩

/-- The matrix ring is a unital `ℤ₊`-ring only for matrices of size one. -/
theorem isUnitalZPlusRing_matrix_iff :
    IsUnitalZPlusRing (Matrix.stdBasis ℤ n n) ↔ Fintype.card n = 1 := by
  rw [Fintype.card_eq_one_iff]
  constructor
  · rintro ⟨-, ⟨i, j⟩, h⟩
    refine ⟨i, fun k => ?_⟩
    have hk := congrFun (congrFun h k) k
    rw [Matrix.stdBasis_eq_single, Matrix.one_apply_eq, Matrix.single_apply] at hk
    by_contra hne
    rw [if_neg (fun e => hne e.1.symm)] at hk
    exact zero_ne_one hk
  · rintro ⟨x, hx⟩
    refine ⟨(isZPlusRing_matrix n).1, (x, x), ?_⟩
    ext k l
    rw [Matrix.stdBasis_eq_single, Matrix.single_apply, Matrix.one_apply, hx k, hx l]
    simp

/-- The matrix ring is a fusion ring only for matrices of size one. -/
theorem isFusionRing_matrix_iff :
    IsFusionRing (Matrix.stdBasis ℤ n n) ↔ Fintype.card n = 1 := by
  rw [← isUnitalZPlusRing_matrix_iff]
  exact ⟨fun h => ⟨h.1.1.1, h.2.1⟩, fun h => ⟨isBasedRing_matrix n, h.2, inferInstance⟩⟩

end Matrices

/-- The ring of `2 × 2` integer matrices is a multifusion ring. -/
theorem isMultifusionRing_matrix_two :
    IsMultifusionRing (Matrix.stdBasis ℤ (Fin 2) (Fin 2)) :=
  isMultifusionRing_matrix (Fin 2)

/-- The ring of `2 × 2` integer matrices is not a unital `ℤ₊`-ring: its identity is the sum
of two basis elements. -/
theorem not_isUnitalZPlusRing_matrix_two :
    ¬ IsUnitalZPlusRing (Matrix.stdBasis ℤ (Fin 2) (Fin 2)) := by
  rw [isUnitalZPlusRing_matrix_iff]
  simp

/-- The ring of `2 × 2` integer matrices is not a fusion ring. -/
theorem not_isFusionRing_matrix_two :
    ¬ IsFusionRing (Matrix.stdBasis ℤ (Fin 2) (Fin 2)) := by
  rw [isFusionRing_matrix_iff]
  simp

/-! ### Group rings -/

section GroupRing

variable (G : Type*) [Group G]

/-- A group ring with the basis of group elements is a unital `ℤ₊`-ring. -/
theorem isUnitalZPlusRing_groupRing : IsUnitalZPlusRing (MonoidAlgebra.basis G ℤ) :=
  ⟨fun g h k => MonoidAlgebra.basis_repr_mul_nonneg g h k, 1, MonoidAlgebra.basis_one⟩

/-- The group elements form a `ℤ₊`-basis of a group ring: a product of two of them is a
group element. -/
theorem isZPlusBasis_groupRing : IsZPlusBasis (MonoidAlgebra.basis G ℤ) :=
  fun g h k => MonoidAlgebra.basis_repr_mul_nonneg g h k

/-- In a group ring the map `τ` is the coefficient of the identity element. -/
theorem tau_groupRing (x : MonoidAlgebra ℤ G) :
    ZPlusRingB.tau (MonoidAlgebra.basis G ℤ) x = x.coeff 1 :=
  MonoidAlgebra.basis_constr_indicator_apply x

/-- A group ring is a based ring; the involution is the inversion of the group. -/
theorem isBasedRing_groupRing : IsBasedRing (MonoidAlgebra.basis G ℤ) := by
  classical
  refine ⟨⟨fun g h k => MonoidAlgebra.basis_repr_mul_nonneg g h k,
    fun g => MonoidAlgebra.basis_repr_one_nonneg g⟩, fun g => g⁻¹, inv_inv,
    MonoidAlgebra.basis_constr_inv_mul, fun g => ?_, fun g h hne => ?_⟩
  · rw [tau_groupRing, MonoidAlgebra.coeff_basis_mul_basis_one, if_pos rfl]
  · rw [tau_groupRing, MonoidAlgebra.coeff_basis_mul_basis_one, if_neg hne]

/-- A group ring is a fusion ring exactly when the group is finite. -/
theorem isFusionRing_groupRing_iff : IsFusionRing (MonoidAlgebra.basis G ℤ) ↔ Finite G :=
  ⟨fun h => h.2.2, fun h => ⟨isBasedRing_groupRing G, ⟨1, MonoidAlgebra.basis_one⟩, h⟩⟩

/-- A group ring is a multifusion ring exactly when the group is finite. -/
theorem isMultifusionRing_groupRing_iff :
    IsMultifusionRing (MonoidAlgebra.basis G ℤ) ↔ Finite G :=
  ⟨fun h => h.2, fun h => ⟨isBasedRing_groupRing G, h⟩⟩

end GroupRing

/-- The group ring of the symmetric group on three letters, a group that is not commutative,
is a fusion ring. -/
theorem isFusionRing_groupRing_perm :
    IsFusionRing (MonoidAlgebra.basis (Equiv.Perm (Fin 3)) ℤ) :=
  (isFusionRing_groupRing_iff (Equiv.Perm (Fin 3))).2 inferInstance

/-- The group ring of the infinite cyclic group is a based ring of infinite rank: it is not
a multifusion ring. -/
theorem not_isMultifusionRing_groupRing_int :
    ¬ IsMultifusionRing (MonoidAlgebra.basis (Multiplicative ℤ) ℤ) := by
  rw [isMultifusionRing_groupRing_iff]
  exact not_finite_iff_infinite.2 inferInstance

/-! ### Rings of rank two -/

section Quadratic

variable (a b : ℤ)

/-- The basis `1, ω` of the ring with `ω² = a + bω` is a `ℤ₊`-basis exactly when `a` and `b`
are `≥ 0`. -/
theorem isZPlusBasis_quadratic_iff :
    IsZPlusBasis (QuadraticAlgebra.basis a b) ↔ 0 ≤ a ∧ 0 ≤ b := by
  constructor
  · intro h
    have h0 := h 1 1 0
    have h1 := h 1 1 1
    rw [QuadraticAlgebra.basis_repr_mul] at h0 h1
    exact ⟨by simpa using h0, by simpa using h1⟩
  · rintro ⟨ha, hb⟩
    exact QuadraticAlgebra.basis_repr_mul_nonneg a b ha hb

/-- The ring with `ω² = a + bω` and basis `1, ω` is a `ℤ₊`-ring exactly when `a` and `b` are
`≥ 0`. -/
theorem isZPlusRing_quadratic_iff :
    IsZPlusRing (QuadraticAlgebra.basis a b) ↔ 0 ≤ a ∧ 0 ≤ b := by
  rw [← isZPlusBasis_quadratic_iff]
  exact and_iff_left (QuadraticAlgebra.basis_repr_one_nonneg a b)

/-- The ring with `ω² = a + bω` and basis `1, ω` is a unital `ℤ₊`-ring exactly when `a` and
`b` are `≥ 0`. -/
theorem isUnitalZPlusRing_quadratic_iff :
    IsUnitalZPlusRing (QuadraticAlgebra.basis a b) ↔ 0 ≤ a ∧ 0 ≤ b := by
  rw [← isZPlusBasis_quadratic_iff]
  exact and_iff_left ⟨0, QuadraticAlgebra.basis_zero_eq_one a b⟩

/-- In the ring with basis `1, ω` the map `τ` is the coefficient of `1`. -/
theorem tau_quadratic (x : QuadraticAlgebra ℤ a b) :
    ZPlusRingB.tau (QuadraticAlgebra.basis a b) x = x.re :=
  QuadraticAlgebra.constr_indicator_apply a b x

/-- The ring with `ω² = a + bω` and basis `1, ω` is a based ring exactly when `a = 1` and
`b ≥ 0`: the coefficient of `1` in `ω²` must be one. -/
theorem isBasedRing_quadratic_iff :
    IsBasedRing (QuadraticAlgebra.basis a b) ↔ a = 1 ∧ 0 ≤ b := by
  constructor
  · rintro ⟨⟨hZ, -⟩, star, hinv, -, h1, h0⟩
    obtain ⟨-, hb⟩ := (isZPlusBasis_quadratic_iff a b).1 hZ
    refine ⟨?_, hb⟩
    have hs0 : star 0 = 0 := by
      by_contra hne
      have := h0 0 0 (fun e => hne e.symm)
      rw [tau_quadratic, QuadraticAlgebra.basis_zero_eq_one, mul_one,
        QuadraticAlgebra.re_one] at this
      exact one_ne_zero this
    have hs1 : star 1 = 1 := by
      by_contra hne
      have h10 : star 1 = 0 := by
        rcases Fin.exists_fin_two.1 ⟨star 1, rfl⟩ with h | h
        · exact h
        · exact absurd h hne
      have := hinv.injective (h10.trans hs0.symm)
      exact absurd this (by decide)
    have := h1 1
    rw [hs1, tau_quadratic, QuadraticAlgebra.basis_one_eq_omega] at this
    simpa using this
  · rintro ⟨rfl, hb⟩
    refine ⟨⟨QuadraticAlgebra.basis_repr_mul_nonneg 1 b zero_le_one hb,
      QuadraticAlgebra.basis_repr_one_nonneg 1 b⟩, id, fun _ => rfl, fun x y => ?_,
      fun j => ?_, fun i j h => ?_⟩
    · simp only [id]
      rw [QuadraticAlgebra.constr_basis_apply, QuadraticAlgebra.constr_basis_apply,
        QuadraticAlgebra.constr_basis_apply, mul_comm]
    · rw [tau_quadratic]
      fin_cases j <;>
        simp [QuadraticAlgebra.basis_zero_eq_one, QuadraticAlgebra.basis_one_eq_omega,
          QuadraticAlgebra.re_one]
    · rw [tau_quadratic]
      fin_cases i <;> fin_cases j <;>
        simp [QuadraticAlgebra.basis_zero_eq_one, QuadraticAlgebra.basis_one_eq_omega] at h ⊢

/-- The fusion rings of rank two in the basis `1, ω` are those with `ω² = 1 + bω`, `b ≥ 0`. -/
theorem isFusionRing_quadratic_iff :
    IsFusionRing (QuadraticAlgebra.basis a b) ↔ a = 1 ∧ 0 ≤ b := by
  rw [← isBasedRing_quadratic_iff]
  exact ⟨fun h => h.1, fun h => ⟨h, ⟨0, QuadraticAlgebra.basis_zero_eq_one a b⟩, inferInstance⟩⟩

/-- The multifusion rings of rank two in the basis `1, ω` are those with `ω² = 1 + bω`,
`b ≥ 0`. -/
theorem isMultifusionRing_quadratic_iff :
    IsMultifusionRing (QuadraticAlgebra.basis a b) ↔ a = 1 ∧ 0 ≤ b := by
  rw [← isBasedRing_quadratic_iff]
  exact and_iff_left inferInstance

end Quadratic

/-- The Yang–Lee ring, with basis `1, X` and `X² = 1 + X`, is a fusion ring. -/
theorem isFusionRing_yangLee : IsFusionRing (QuadraticAlgebra.basis (1 : ℤ) 1) :=
  (isFusionRing_quadratic_iff 1 1).2 ⟨rfl, zero_le_one⟩

/-- The Gaussian integers with the basis `1, i` do not form a `ℤ₊`-basis: `i² = -1`. -/
theorem not_isZPlusBasis_gaussian : ¬ IsZPlusBasis (QuadraticAlgebra.basis (-1 : ℤ) 0) := by
  rw [isZPlusBasis_quadratic_iff]
  simp

/-- The Gaussian integers with the basis `1, i` are not a `ℤ₊`-ring. -/
theorem not_isZPlusRing_gaussian : ¬ IsZPlusRing (QuadraticAlgebra.basis (-1 : ℤ) 0) :=
  fun h => not_isZPlusBasis_gaussian h.1

/-- The ring of real representations of the cyclic group of order three, with basis `1, V`
and `V² = 2 + V`, is a unital `ℤ₊`-ring. -/
theorem isUnitalZPlusRing_realRep : IsUnitalZPlusRing (QuadraticAlgebra.basis (2 : ℤ) 1) :=
  (isUnitalZPlusRing_quadratic_iff 2 1).2 ⟨by decide, by decide⟩

/-- The ring of real representations of the cyclic group of order three is not a based ring:
`V * V` contains the identity twice. -/
theorem not_isBasedRing_realRep : ¬ IsBasedRing (QuadraticAlgebra.basis (2 : ℤ) 1) := by
  rw [isBasedRing_quadratic_iff]
  simp

/-- The ring of real representations of the cyclic group of order three is not a multifusion
ring. -/
theorem not_isMultifusionRing_realRep :
    ¬ IsMultifusionRing (QuadraticAlgebra.basis (2 : ℤ) 1) :=
  fun h => not_isBasedRing_realRep h.1

/-- The ring of real representations of the cyclic group of order three is not a fusion
ring. -/
theorem not_isFusionRing_realRep : ¬ IsFusionRing (QuadraticAlgebra.basis (2 : ℤ) 1) :=
  fun h => not_isBasedRing_realRep h.1

/-! ### The integers and the diagonal rings -/

/-- The ring `ℤ` with the basis `1` has a `ℤ₊`-basis. -/
theorem isZPlusBasis_singleton : IsZPlusBasis (Basis.singleton Unit ℤ) := by
  intro i j k
  simp

/-- The basis `-1` of the ring `ℤ` is not a `ℤ₊`-basis: `(-1) * (-1) = -(-1)`.  Being a
`ℤ₊`-basis is a property of the basis, not of the ring. -/
theorem not_isZPlusBasis_neg_singleton :
    ¬ IsZPlusBasis ((Basis.singleton Unit ℤ).unitsSMul fun _ => -1) := by
  intro h
  have := h () () ()
  rw [Basis.repr_unitsSMul, Basis.unitsSMul_apply] at this
  simp at this

section Diagonal

variable (ι : Type*) [Finite ι]

/-- In the ring `ℤ^ι` every primitive idempotent occurs in the identity. -/
theorem unitIndices_pi : ZPlusRingB.unitIndices (Pi.basisFun ℤ ι) = Set.univ := by
  ext i
  simp [ZPlusRingB.mem_unitIndices]

/-- The ring `ℤ^ι` of a finite set `ι`, with the basis of the primitive idempotents, is a
multifusion ring; the involution is the identity. -/
theorem isMultifusionRing_pi : IsMultifusionRing (Pi.basisFun ℤ ι) := by
  classical
  have hc : (Pi.basisFun ℤ ι).constr ℤ (fun i => Pi.basisFun ℤ ι (id i)) = LinearMap.id :=
    (Pi.basisFun ℤ ι).ext fun i => by rw [Basis.constr_basis, id, LinearMap.id_apply]
  have hmul : ∀ i j, Pi.basisFun ℤ ι i * Pi.basisFun ℤ ι j =
      if i = j then Pi.basisFun ℤ ι j else 0 := fun i j => by
    ext k
    by_cases hij : i = j
    · subst hij; simp [Pi.single_apply]
    · by_cases hki : k = i
      · subst hki; simp [hij]
      · simp [Pi.single_apply, hij, hki]
  have hτ : ∀ i, ZPlusRingB.tau (Pi.basisFun ℤ ι) (Pi.basisFun ℤ ι i) = 1 := fun i => by
    rw [ZPlusRingB.tau_basis, if_pos (by rw [unitIndices_pi]; trivial)]
  refine ⟨⟨⟨fun i j k => ?_, fun i => ?_⟩, id, fun _ => rfl, fun x y => ?_, fun j => ?_,
    fun i j hij => ?_⟩, inferInstance⟩
  · rw [hmul]
    split_ifs
    · rw [Basis.repr_self, Finsupp.single_apply]
      split_ifs <;> norm_num
    · rw [map_zero, Finsupp.zero_apply]
  · simp
  · rw [hc]
    exact mul_comm x y
  · rw [id, hmul, if_pos rfl, hτ]
  · rw [hmul, if_neg (fun h : i = j => hij h), map_zero]

/-- The ring `ℤ^ι` is a fusion ring only when `ι` has one element: its identity is the sum
of all the primitive idempotents. -/
theorem isFusionRing_pi_iff : IsFusionRing (Pi.basisFun ℤ ι) ↔ Nat.card ι = 1 := by
  classical
  rw [Nat.card_eq_one_iff_unique]
  constructor
  · rintro ⟨-, ⟨i, hi⟩, -⟩
    refine ⟨⟨fun j k => ?_⟩, ⟨i⟩⟩
    have hj := congrFun hi j
    have hk := congrFun hi k
    rw [Pi.basisFun_apply, Pi.single_apply, Pi.one_apply] at hj hk
    have hji : j = i := by by_contra h; rw [if_neg h] at hj; exact zero_ne_one hj
    have hki : k = i := by by_contra h; rw [if_neg h] at hk; exact zero_ne_one hk
    rw [hji, hki]
  · rintro ⟨hs, ⟨i⟩⟩
    refine ⟨(isMultifusionRing_pi ι).1, ⟨i, ?_⟩, inferInstance⟩
    ext j
    rw [Pi.basisFun_apply, Pi.single_apply, Pi.one_apply, if_pos (Subsingleton.elim j i)]

end Diagonal

/-! ### Rings given by structure constants -/

/-- The Ising fusion ring: there is a ring with a basis `1, χ, V` such that `χ² = 1`,
`χV = Vχ = V` and `V² = 1 + χ`, and it is a fusion ring. -/
theorem exists_isFusionRing_ising :
    ∃ (A : Type) (_ : Ring A) (b : Basis (Fin 3) ℤ A),
      b 0 = 1 ∧ b 1 * b 1 = 1 ∧ b 1 * b 2 = b 2 ∧ b 2 * b 1 = b 2 ∧ b 2 * b 2 = 1 + b 1 ∧
        IsFusionRing b :=
  ⟨StructureConstants.ising.Carrier, inferInstance, StructureConstants.ising.basis,
    StructureConstants.ising_basis_zero, StructureConstants.ising_chi_mul_chi,
    StructureConstants.ising_chi_mul_V, StructureConstants.ising_V_mul_chi,
    StructureConstants.ising_V_mul_V,
    StructureConstants.ising.isBasedRing_basis id (by decide) (by decide) (by decide)
      (by decide) (by decide),
    ⟨0, StructureConstants.ising_basis_zero⟩, inferInstance⟩

/-- The representation ring of the symmetric group on three letters: there is a ring with a
basis `1, χ, V` such that `χ² = 1`, `χV = Vχ = V` and `V² = 1 + χ + V`, and it is a fusion
ring. -/
theorem exists_isFusionRing_repS3 :
    ∃ (A : Type) (_ : Ring A) (b : Basis (Fin 3) ℤ A),
      b 0 = 1 ∧ b 1 * b 1 = 1 ∧ b 1 * b 2 = b 2 ∧ b 2 * b 1 = b 2 ∧
        b 2 * b 2 = 1 + b 1 + b 2 ∧ IsFusionRing b :=
  ⟨StructureConstants.repS3.Carrier, inferInstance, StructureConstants.repS3.basis,
    StructureConstants.repS3_basis_zero, StructureConstants.repS3_chi_mul_chi,
    StructureConstants.repS3_chi_mul_V, StructureConstants.repS3_V_mul_chi,
    StructureConstants.repS3_V_mul_V,
    StructureConstants.repS3.isBasedRing_basis id (by decide) (by decide) (by decide)
      (by decide) (by decide),
    ⟨0, StructureConstants.repS3_basis_zero⟩, inferInstance⟩

/-- The centre of the group ring of the symmetric group on three letters, with the basis of
class sums `1, c, t` (`c² = 2 + c`, `ct = tc = 2t`, `t² = 3 + 3c`), is a unital `ℤ₊`-ring
that is not a based ring: `τ (c * c) = 2`. -/
theorem exists_isUnitalZPlusRing_not_isBasedRing_centerS3 :
    ∃ (A : Type) (_ : Ring A) (b : Basis (Fin 3) ℤ A),
      b 0 = 1 ∧ b 1 * b 1 = 1 + 1 + b 1 ∧ b 1 * b 2 = b 2 + b 2 ∧ b 2 * b 1 = b 2 + b 2 ∧
        b 2 * b 2 = 1 + 1 + 1 + (b 1 + b 1 + b 1) ∧ IsUnitalZPlusRing b ∧ ¬ IsBasedRing b :=
  ⟨StructureConstants.centerS3.Carrier, inferInstance, StructureConstants.centerS3.basis,
    StructureConstants.centerS3_basis_zero, StructureConstants.centerS3_c_mul_c,
    StructureConstants.centerS3_c_mul_t, StructureConstants.centerS3_t_mul_c,
    StructureConstants.centerS3_t_mul_t,
    ⟨StructureConstants.centerS3.isZPlusBasis_basis_iff.2 (by decide),
      0, StructureConstants.centerS3_basis_zero⟩,
    not_isBasedRing_of_tau _ 1 1
      (by rw [StructureConstants.tau_basis_mul_basis]; decide)
      (by rw [StructureConstants.tau_basis_mul_basis]; decide)⟩

/-- The anti-involution clause of a based ring is not redundant.  The ring
`ℤ[x] / (x³ - 2x² - 1)` with the basis `1, X = x, Y = x² - x`, in which `X² = X + Y`,
`XY = YX = 1 + X + Y` and `Y² = 2X + Y`, is a unital `ℤ₊`-ring of finite rank, and formula
(3.2) holds for the involution that exchanges `X` and `Y`.  It is not a based ring: the map
exchanging `X` and `Y` fixes `X² = X + Y`, which is not `Y² = 2X + Y`. -/
theorem exists_isUnitalZPlusRing_not_isBasedRing_cubic :
    ∃ (A : Type) (_ : Ring A) (b : Basis (Fin 3) ℤ A),
      b 0 = 1 ∧ b 1 * b 1 = b 1 + b 2 ∧ b 1 * b 2 = 1 + b 1 + b 2 ∧
        b 2 * b 1 = 1 + b 1 + b 2 ∧ b 2 * b 2 = b 1 + b 1 + b 2 ∧ IsUnitalZPlusRing b ∧
        (∀ i j, ZPlusRingB.tau b (b i * b j) = if i = Equiv.swap 1 2 j then 1 else 0) ∧
        ¬ IsBasedRing b := by
  have hτ : ∀ i j, ZPlusRingB.tau StructureConstants.cubic.basis
      (StructureConstants.cubic.basis i * StructureConstants.cubic.basis j) =
        if i = Equiv.swap 1 2 j then 1 else 0 := fun i j => by
    rw [StructureConstants.tau_basis_mul_basis]
    revert i j
    decide
  refine ⟨StructureConstants.cubic.Carrier, inferInstance, StructureConstants.cubic.basis,
    StructureConstants.cubic_basis_zero, StructureConstants.cubic_X_mul_X,
    StructureConstants.cubic_X_mul_Y, StructureConstants.cubic_Y_mul_X,
    StructureConstants.cubic_Y_mul_Y,
    ⟨StructureConstants.cubic.isZPlusBasis_basis_iff.2 (by decide),
      0, StructureConstants.cubic_basis_zero⟩, hτ, ?_⟩
  rintro ⟨-, star, -, hanti, h1, -⟩
  have hstar : ∀ j, star j = Equiv.swap 1 2 j := fun j => by
    have h := h1 j
    rw [hτ] at h
    by_contra hne
    rw [if_neg hne] at h
    exact zero_ne_one h
  have h := hanti (StructureConstants.cubic.basis 1) (StructureConstants.cubic.basis 1)
  rw [StructureConstants.cubic_X_mul_X, map_add, Basis.constr_basis, Basis.constr_basis,
    hstar 1, hstar 2, Equiv.swap_apply_left, Equiv.swap_apply_right,
    StructureConstants.cubic_Y_mul_Y] at h
  have h0 : StructureConstants.cubic.basis 1 = 0 := by
    have h' := sub_eq_zero.mpr h.symm
    have e : StructureConstants.cubic.basis 1 + StructureConstants.cubic.basis 1 +
        StructureConstants.cubic.basis 2 -
          (StructureConstants.cubic.basis 2 + StructureConstants.cubic.basis 1) =
        StructureConstants.cubic.basis 1 := by abel
    rwa [e] at h'
  exact StructureConstants.cubic.basis.ne_zero 1 h0

/-- A `ℤ₊`-basis that does not make its ring a `ℤ₊`-ring: the ring `ℤ × ℤ` with the basis
`e = (1, 0)`, `f = (2, 1)`.  The products of `e` and `f` have coefficients `≥ 0`, but the
identity is `f - e`. -/
theorem exists_isZPlusBasis_not_isZPlusRing :
    ∃ (A : Type) (_ : Ring A) (b : Basis (Fin 2) ℤ A),
      b 0 * b 0 = b 0 ∧ b 0 * b 1 = b 0 + b 0 ∧ b 1 * b 0 = b 0 + b 0 ∧
        b 1 * b 1 = b 0 + b 0 + b 1 ∧ 1 + b 0 = b 1 ∧ IsZPlusBasis b ∧ ¬ IsZPlusRing b :=
  ⟨StructureConstants.twisted.Carrier, inferInstance, StructureConstants.twisted.basis,
    StructureConstants.twisted_e_mul_e, StructureConstants.twisted_e_mul_f,
    StructureConstants.twisted_f_mul_e, StructureConstants.twisted_f_mul_f,
    StructureConstants.twisted_one_add_e,
    StructureConstants.twisted.isZPlusBasis_basis_iff.2 (by decide),
    fun h => absurd ((StructureConstants.twisted.isZPlusRing_basis_iff.1 h).2 0) (by decide)⟩

/-! ### The representation ring of `SU(2)` -/

/-- Example 3.1.9 (vi), the representation ring of `SU(2)`: in `ℤ[X]` the polynomials
`V i = Polynomial.Chebyshev.S ℤ i`, with `V 0 = 1` and `V 1 = X`, form a basis that obeys the
Clebsch–Gordan rule (3.4), `V i * V j = ∑ l ≤ min i j, V (i + j - 2 l)`.  With this basis
`ℤ[X]` is a unital based ring; it has infinite rank, so it is not a multifusion ring. -/
theorem exists_isBasedRing_clebschGordan :
    ∃ V : Basis ℕ ℤ (Polynomial ℤ), (∀ i : ℕ, V i = Polynomial.Chebyshev.S ℤ i) ∧ V 0 = 1 ∧
      V 1 = Polynomial.X ∧
      (∀ i j, V i * V j = ∑ l ∈ Finset.range (min i j + 1), V (i + j - 2 * l)) ∧
      IsBasedRing V ∧ IsUnitalZPlusRing V ∧ ¬ IsMultifusionRing V := by
  refine ⟨ClebschGordanRing.basis, ClebschGordanRing.basis_apply, ClebschGordanRing.basis_zero,
    ClebschGordanRing.basis_one, ClebschGordanRing.basis_mul_basis, ?_, ?_, ?_⟩
  · have hc : ClebschGordanRing.basis.constr ℤ (fun i => ClebschGordanRing.basis (id i)) =
        LinearMap.id := ClebschGordanRing.basis.ext fun i => by
      rw [Basis.constr_basis, id, LinearMap.id_apply]
    refine ⟨⟨ClebschGordanRing.repr_basis_mul_basis_nonneg, fun i => ?_⟩, id, fun _ => rfl,
      fun x y => ?_, fun j => ?_, fun i j hij => ?_⟩
    · rw [ClebschGordanRing.repr_one]; split_ifs <;> norm_num
    · rw [hc]; exact mul_comm x y
    · exact (ClebschGordanRing.constr_indicator_basis_mul_basis j j).trans (if_pos rfl)
    · exact (ClebschGordanRing.constr_indicator_basis_mul_basis i j).trans (if_neg hij)
  · exact ⟨ClebschGordanRing.repr_basis_mul_basis_nonneg, 0, ClebschGordanRing.basis_zero⟩
  · exact fun h => not_finite_iff_infinite.mpr inferInstance h.2

/-! ### First properties -/

section Properties

variable {ι A : Type*} [Ring A] (b : Basis ι ℤ A)

/-- The cone property: a basis is a `ℤ₊`-basis exactly when the product of two elements with
coordinates `≥ 0` has coordinates `≥ 0`. -/
theorem isZPlusBasis_iff_mul_nonneg :
    IsZPlusBasis b ↔ ∀ x y : A, (∀ i, 0 ≤ b.repr x i) → (∀ i, 0 ≤ b.repr y i) →
      ∀ i, 0 ≤ b.repr (x * y) i :=
  ⟨fun h _ _ hx hy => ZPlusRingB.repr_mul_nonneg b h hx hy, fun h i j =>
    h (b i) (b j) (ZPlusRingB.repr_basis_nonneg b i) (ZPlusRingB.repr_basis_nonneg b j)⟩

/-- A basis makes its ring a `ℤ₊`-ring exactly when the elements with coordinates `≥ 0` form
a subsemiring. -/
theorem isZPlusRing_iff_exists_subsemiring :
    IsZPlusRing b ↔ ∃ S : Subsemiring A, ∀ x, x ∈ S ↔ ∀ i, 0 ≤ b.repr x i := by
  constructor
  · intro h
    exact ⟨{  carrier := {x | ∀ i, 0 ≤ b.repr x i}
              mul_mem' := fun hx hy => (isZPlusBasis_iff_mul_nonneg b).1 h.1 _ _ hx hy
              one_mem' := h.2
              add_mem' := fun hx hy i => by
                rw [map_add, Finsupp.add_apply]
                exact add_nonneg (hx i) (hy i)
              zero_mem' := fun i => by rw [map_zero, Finsupp.zero_apply] }, fun x => Iff.rfl⟩
  · rintro ⟨S, hS⟩
    exact ⟨(isZPlusBasis_iff_mul_nonneg b).2 fun x y hx hy =>
      (hS _).1 (S.mul_mem ((hS x).2 hx) ((hS y).2 hy)), (hS 1).1 S.one_mem⟩

/-- Being a `ℤ₊`-basis does not depend on the indexing of the basis. -/
theorem isZPlusBasis_reindex_iff {ι' : Type*} (e : ι ≃ ι') :
    IsZPlusBasis (b.reindex e) ↔ IsZPlusBasis b := by
  constructor
  · intro h i j k
    have := h (e i) (e j) (e k)
    simpa using this
  · intro h i j k
    have := h (e.symm i) (e.symm j) (e.symm k)
    simpa using this

/-- A unital `ℤ₊`-ring is a `ℤ₊`-ring: an identity that is a basis element is a combination
of basis elements with coefficients `≥ 0`. -/
theorem isZPlusRing_of_isUnitalZPlusRing (h : IsUnitalZPlusRing b) : IsZPlusRing b := by
  classical
  obtain ⟨hb, i, hi⟩ := h
  refine ⟨hb, fun j => ?_⟩
  rw [← hi, Basis.repr_self, Finsupp.single_apply]
  split_ifs <;> simp

/-- A unital `ℤ₊`-ring is a `ℤ₊`-ring whose identity is a basis element. -/
theorem isUnitalZPlusRing_iff : IsUnitalZPlusRing b ↔ IsZPlusRing b ∧ ∃ i, b i = 1 :=
  ⟨fun h => ⟨isZPlusRing_of_isUnitalZPlusRing b h, h.2⟩, fun h => ⟨h.1.1, h.2⟩⟩

/-- In a unital `ℤ₊`-ring exactly one basis element occurs in the identity, and it is the
identity. -/
theorem unitIndices_of_isUnitalZPlusRing (h : IsUnitalZPlusRing b) :
    ∃ i, b i = 1 ∧ ZPlusRingB.unitIndices b = {i} := by
  classical
  obtain ⟨-, i, hi⟩ := h
  refine ⟨i, hi, ?_⟩
  ext j
  rw [ZPlusRingB.mem_unitIndices, ← hi, Basis.repr_self, Finsupp.single_apply,
    Set.mem_singleton_iff]
  split_ifs with hij
  · simp [hij]
  · simpa using fun e : j = i => hij e.symm

/-- In a unital `ℤ₊`-ring the map `τ` is the coefficient of the identity. -/
theorem tau_of_isUnitalZPlusRing (h : IsUnitalZPlusRing b) :
    ∃ i, b i = 1 ∧ ∀ x, ZPlusRingB.tau b x = b.repr x i := by
  classical
  obtain ⟨i, hi, hI⟩ := unitIndices_of_isUnitalZPlusRing b h
  refine ⟨i, hi, ZPlusRingB.addMonoidHom_ext_int b (f := ZPlusRingB.tau b)
    (g := (Finsupp.applyAddHom i).comp b.repr.toAddMonoidHom) fun j => ?_⟩
  rw [ZPlusRingB.tau_basis, hI]
  simp [Finsupp.single_apply]

/-- Exercise 3.3.2 on coordinates: in a unital based ring every basis element occurs in a
right multiple and in a left multiple of every other basis element. -/
theorem exists_repr_mul_ne_zero_of_isUnitalZPlusRing (hb : IsBasedRing b)
    (hu : IsUnitalZPlusRing b) (x z : ι) :
    (∃ y, b.repr (b x * b y) z ≠ 0) ∧ ∃ y, b.repr (b y * b x) z ≠ 0 := by
  obtain ⟨i₀, h1, hτ⟩ := tau_of_isUnitalZPlusRing b hu
  obtain ⟨-, star, hinv, -, hτ1, -⟩ := hb
  exact ZPlusRingB.UnitalBased.transitive_of_involutive b hu.1 h1 star hinv
    (fun j => by rw [← hτ]; exact hτ1 j) x z

/-- A fusion ring is a multifusion ring that is a unital `ℤ₊`-ring. -/
theorem isFusionRing_iff : IsFusionRing b ↔ IsMultifusionRing b ∧ IsUnitalZPlusRing b :=
  ⟨fun h => ⟨⟨h.1, h.2.2⟩, h.1.1.1, h.2.1⟩, fun h => ⟨h.1.1, h.2.2, h.1.2⟩⟩

/-- Proposition 3.1.4 on coordinates: in a based ring the identity has coordinates `0` and
`1` only. -/
theorem repr_one_of_isBasedRing (h : IsBasedRing b) (i : ι) :
    b.repr 1 i = 0 ∨ b.repr 1 i = 1 := by
  classical
  obtain ⟨-, star, hinv, hanti, h1, h0⟩ := h
  rw [ZPlusRingB.repr_one_eq hinv hanti h1 h0 i]
  split_ifs
  · exact Or.inr rfl
  · exact Or.inl rfl

/-- Proposition 3.1.4: in a based ring the identity is the sum of the basis elements that
occur in it. -/
theorem one_eq_finsum_of_isBasedRing (h : IsBasedRing b) :
    (1 : A) = ∑ᶠ i ∈ ZPlusRingB.unitIndices b, b i := by
  obtain ⟨-, star, hinv, hanti, h1, h0⟩ := h
  exact ZPlusRingB.one_eq_finsum hinv hanti h1 h0

/-- In a based ring `τ (x * y) = τ (y * x)`. -/
theorem tau_mul_comm_of_isBasedRing (h : IsBasedRing b) (x y : A) :
    ZPlusRingB.tau b (x * y) = ZPlusRingB.tau b (y * x) := by
  obtain ⟨-, star, hinv, -, h1, h0⟩ := h
  exact ZPlusRingB.tau_mul_comm hinv h1 h0 x y

/-- Exercise 3.1.5 (ii): being a based ring is a property of a `ℤ₊`-ring, the involution is
determined by formula (3.2). -/
theorem existsUnique_star_of_isBasedRing (h : IsBasedRing b) :
    ∃! star : ι → ι, (∀ j, ZPlusRingB.tau b (b (star j) * b j) = 1) ∧
      ∀ i j, i ≠ star j → ZPlusRingB.tau b (b i * b j) = 0 := by
  obtain ⟨-, star, -, -, h1, h0⟩ := h
  exact ⟨star, ⟨h1, h0⟩, fun star' h' => ZPlusRingB.star_unique h'.1 h0⟩

/-- Proposition 3.1.6: in a based ring with involution `i ↦ i*` the structure constant
`c i j (k*)`, which is `τ (b i * b j * b k)`, is invariant under cyclic permutations of
`i, j, k`. -/
theorem exists_star_cyclic_of_isBasedRing (h : IsBasedRing b) :
    ∃ star : ι → ι, Function.Involutive star ∧
      (∀ i j, ZPlusRingB.tau b (b i * b j) = 1 ↔ i = star j) ∧
      (∀ i j k, b.repr (b i * b j) (star k) = ZPlusRingB.tau b (b i * b j * b k)) ∧
      ∀ i j k, b.repr (b i * b j) (star k) = b.repr (b j * b k) (star i) := by
  classical
  obtain ⟨-, star, hinv, -, h1, h0⟩ := h
  refine ⟨star, hinv, fun i j => ?_, fun i j k => ?_,
    ZPlusRingB.repr_mul_star_cyclic hinv h1 h0⟩
  · rw [ZPlusRingB.tau_basis_mul_basis h1 h0]
    split_ifs with hij <;> simp [hij]
  · rw [ZPlusRingB.repr_mul_eq_tau hinv h1 h0, hinv k,
      ZPlusRingB.tau_mul_comm hinv h1 h0 (b k) (b i * b j)]

/-- Exercise 3.1.5 (i): in a `ℤ₊`-ring the basis elements occurring in the identity are
pairwise orthogonal idempotents. -/
theorem basis_mul_basis_of_mem_unitIndices (h : IsZPlusRing b) {i j : ι}
    (hi : i ∈ ZPlusRingB.unitIndices b) (hj : j ∈ ZPlusRingB.unitIndices b) :
    b i * b i = b i ∧ (i ≠ j → b i * b j = 0) :=
  ⟨ZPlusRingB.basis_mul_self_of_mem_unitIndices h hi,
    ZPlusRingB.basis_mul_basis_eq_zero_of_mem_unitIndices h hi hj⟩

/-- Exercise 3.1.5 (i): the involution of a based ring fixes the indices occurring in the
identity. -/
theorem exists_star_fixing_unitIndices_of_isBasedRing (h : IsBasedRing b) :
    ∃ star : ι → ι, (∀ i j, ZPlusRingB.tau b (b i * b j) = 1 ↔ i = star j) ∧
      ∀ i ∈ ZPlusRingB.unitIndices b, star i = i := by
  classical
  obtain ⟨hz, star, -, -, h1, h0⟩ := h
  refine ⟨star, fun i j => ?_, fun i hi => ZPlusRingB.star_eq_self_of_mem_unitIndices hz h0 hi⟩
  rw [ZPlusRingB.tau_basis_mul_basis h1 h0]
  split_ifs with hij <;> simp [hij]

/-- Proposition 3.1.8: in a based ring of finite rank, with involution `i ↦ i*`, the element
`∑ i, b i * x * b (i*)` is central for every `x`. -/
theorem exists_star_central_of_isBasedRing [Fintype ι] (h : IsBasedRing b) :
    ∃ star : ι → ι, (∀ i j, ZPlusRingB.tau b (b i * b j) = 1 ↔ i = star j) ∧
      ∀ x y : A, y * ∑ i, b i * x * b (star i) = (∑ i, b i * x * b (star i)) * y := by
  classical
  obtain ⟨-, star, hinv, -, h1, h0⟩ := h
  refine ⟨star, fun i j => ?_, ZPlusRingB.sum_basis_mul_mul_star_comm hinv h1 h0⟩
  rw [ZPlusRingB.tau_basis_mul_basis h1 h0]
  split_ifs with hij <;> simp [hij]

end Properties

/-! ### Isomorphisms of based rings -/

section Iso

variable {A A' A'' : Type*} [Ring A] [Ring A'] [Ring A'']

/-- The identity is an isomorphism of based rings. -/
theorem isBasedRingIso_refl (S : Set A) : IsBasedRingIso S S (RingEquiv.refl A) :=
  IsBasedRingIso.refl S

/-- The inverse of an isomorphism of based rings is one. -/
theorem isBasedRingIso_symm (S : Set A) (S' : Set A') (e : A ≃+* A')
    (h : IsBasedRingIso S S' e) : IsBasedRingIso S' S e.symm :=
  h.symm

/-- Isomorphisms of based rings compose. -/
theorem isBasedRingIso_trans (S : Set A) (S' : Set A') (S'' : Set A'') (e : A ≃+* A')
    (e' : A' ≃+* A'') (h : IsBasedRingIso S S' e) (h' : IsBasedRingIso S' S'' e') :
    IsBasedRingIso S S'' (e.trans e') :=
  h.trans h'

/-- Between rings with bases given as families, an isomorphism of based rings is a ring
isomorphism that matches the basis elements along a bijection of the index sets, and then
the two rings have the same structure constants. -/
theorem isBasedRingIso_range_iff_exists_equiv {ι ι' : Type*} (b : Basis ι ℤ A)
    (b' : Basis ι' ℤ A') (e : A ≃+* A') :
    IsBasedRingIso (Set.range b) (Set.range b') e ↔
      ∃ σ : ι ≃ ι', (∀ i, e (b i) = b' (σ i)) ∧
        ∀ i j k, b'.repr (b' (σ i) * b' (σ j)) (σ k) = b.repr (b i * b j) k := by
  rw [isBasedRingIso_range_iff]
  exact ⟨fun ⟨σ, hσ⟩ => ⟨σ, hσ, repr_mul_ringEquiv b b' e σ hσ⟩, fun ⟨σ, hσ, _⟩ => ⟨σ, hσ⟩⟩

/-- An isomorphism of based rings preserves the map `τ` of formula (3.1).  As formula (3.2)
reads the involution of a based ring off `τ`, it also matches the involutions. -/
theorem tau_of_isBasedRingIso {ι ι' : Type*} (b : Basis ι ℤ A) (b' : Basis ι' ℤ A')
    (e : A ≃+* A') (he : IsBasedRingIso (Set.range b) (Set.range b') e) (x : A) :
    ZPlusRingB.tau b' (e x) = ZPlusRingB.tau b x := by
  obtain ⟨σ, hσ⟩ := (isBasedRingIso_range_iff b b' e).mp he
  exact ZPlusRingB.tau_ringEquiv b b' e σ hσ x

/-- An isomorphism of based rings intertwines the involutions read off formula (3.2): the
bijection of the index sets along which `e` matches the bases carries `star` to `star'`. -/
theorem star_of_isBasedRingIso {ι ι' : Type*} (b : Basis ι ℤ A) (b' : Basis ι' ℤ A')
    (e : A ≃+* A') (he : IsBasedRingIso (Set.range b) (Set.range b') e) (star : ι → ι)
    (star' : ι' → ι') (h : ∀ i j, ZPlusRingB.tau b (b i * b j) = 1 ↔ i = star j)
    (h' : ∀ i j, ZPlusRingB.tau b' (b' i * b' j) = 1 ↔ i = star' j) :
    ∃ σ : ι ≃ ι', (∀ i, e (b i) = b' (σ i)) ∧ ∀ i, σ (star i) = star' (σ i) := by
  obtain ⟨σ, hσ⟩ := (isBasedRingIso_range_iff b b' e).mp he
  refine ⟨σ, hσ, fun i => (h' _ _).1 ?_⟩
  rw [← hσ, ← hσ, ← map_mul, ZPlusRingB.tau_ringEquiv b b' e σ hσ]
  exact (h _ _).2 rfl

/-- The notions of this file are invariant under isomorphisms of based rings: if `e` carries
the basis `b` onto the basis `b'`, then `b` makes its ring a `ℤ₊`-ring, a based ring or a
fusion ring exactly when `b'` does. -/
theorem isBasedRing_iff_of_isBasedRingIso {ι ι' : Type*} (b : Basis ι ℤ A) (b' : Basis ι' ℤ A')
    (e : A ≃+* A') (he : IsBasedRingIso (Set.range b) (Set.range b') e) :
    (IsZPlusRing b ↔ IsZPlusRing b') ∧ (IsBasedRing b ↔ IsBasedRing b') ∧
      (IsFusionRing b ↔ IsFusionRing b') := by
  obtain ⟨σ, hσ⟩ := (isBasedRingIso_range_iff b b' e).mp he
  have hσ' : ∀ i', e.symm (b' i') = b (σ.symm i') := fun i' => by
    rw [RingEquiv.symm_apply_eq, hσ, Equiv.apply_symm_apply]
  refine ⟨⟨fun h => h.of_ringEquiv b' e σ hσ, fun h => h.of_ringEquiv b e.symm σ.symm hσ'⟩,
    ⟨fun h => h.of_ringEquiv b' e σ hσ, fun h => h.of_ringEquiv b e.symm σ.symm hσ'⟩,
    fun ⟨h, ⟨i, hi⟩, hfin⟩ => ⟨h.of_ringEquiv b' e σ hσ, ⟨σ i, ?_⟩, Finite.of_equiv ι σ⟩,
    fun ⟨h, ⟨i', hi'⟩, hfin⟩ =>
      ⟨h.of_ringEquiv b e.symm σ.symm hσ', ⟨σ.symm i', ?_⟩, Finite.of_equiv ι' σ.symm⟩⟩
  · rw [← hσ, hi, map_one]
  · rw [← hσ', hi', map_one]

/-- An isomorphism of groups induces an isomorphism of based rings between the group
rings. -/
theorem isBasedRingIso_mapDomainRingEquiv {G H : Type*} [Group G] [Group H] (f : G ≃* H) :
    IsBasedRingIso (Set.range (MonoidAlgebra.basis G ℤ)) (Set.range (MonoidAlgebra.basis H ℤ))
      (MonoidAlgebra.mapDomainRingEquiv ℤ f) := by
  rw [isBasedRingIso_range_iff]
  refine ⟨f.toEquiv, fun g => ?_⟩
  simp [MonoidAlgebra.basis_apply]

/-- The conjugation `ω ↦ 1 - ω` of the Yang–Lee ring is a ring automorphism that is not an
isomorphism of based rings: it does not preserve the basis `1, ω`. -/
theorem not_isBasedRingIso_starRingAut :
    ¬ IsBasedRingIso (Set.range (QuadraticAlgebra.basis (1 : ℤ) 1))
      (Set.range (QuadraticAlgebra.basis (1 : ℤ) 1)) starRingAut := by
  intro h
  have hmem : (starRingAut : QuadraticAlgebra ℤ 1 1 ≃+* QuadraticAlgebra ℤ 1 1)
      (QuadraticAlgebra.basis 1 1 1) ∈ Set.range (QuadraticAlgebra.basis (1 : ℤ) 1) :=
    h ▸ Set.mem_image_of_mem _ (Set.mem_range_self 1)
  obtain ⟨i, hi⟩ := hmem
  have him := congrArg QuadraticAlgebra.im hi
  rw [QuadraticAlgebra.basis_one_eq_omega] at him
  fin_cases i
  · simp [QuadraticAlgebra.basis_zero_eq_one] at him
  · simp [QuadraticAlgebra.basis_one_eq_omega] at him

/-- An isomorphism of based rings reaches every basis element: the identity of the Yang–Lee
ring does not carry the one-element family `{1}` onto the basis `1, X`. -/
theorem not_isBasedRingIso_refl_singleton :
    ¬ IsBasedRingIso {1} (Set.range (QuadraticAlgebra.basis (1 : ℤ) 1))
      (RingEquiv.refl (QuadraticAlgebra ℤ 1 1)) := by
  intro h
  have hmem : QuadraticAlgebra.basis (1 : ℤ) 1 1 ∈
      (RingEquiv.refl (QuadraticAlgebra ℤ 1 1)) '' {1} := h ▸ Set.mem_range_self 1
  obtain ⟨x, hx, hx'⟩ := hmem
  rw [Set.mem_singleton_iff] at hx
  rw [hx] at hx'
  have him := congrArg QuadraticAlgebra.im hx'
  rw [QuadraticAlgebra.basis_one_eq_omega, RingEquiv.refl_apply, QuadraticAlgebra.im_one] at him
  exact zero_ne_one him

/-- An isomorphism of based rings sends basis elements to basis elements: the identity of the
Yang–Lee ring does not carry the basis `1, X` onto the one-element family `{1}`. -/
theorem not_isBasedRingIso_refl_range :
    ¬ IsBasedRingIso (Set.range (QuadraticAlgebra.basis (1 : ℤ) 1)) {1}
      (RingEquiv.refl (QuadraticAlgebra ℤ 1 1)) := by
  intro h
  have hmem : (RingEquiv.refl (QuadraticAlgebra ℤ 1 1)) (QuadraticAlgebra.basis (1 : ℤ) 1 1) ∈
      ({1} : Set (QuadraticAlgebra ℤ 1 1)) := h ▸ Set.mem_image_of_mem _ (Set.mem_range_self 1)
  rw [Set.mem_singleton_iff] at hmem
  have him := congrArg QuadraticAlgebra.im hmem
  rw [RingEquiv.refl_apply, QuadraticAlgebra.basis_one_eq_omega, QuadraticAlgebra.im_one] at him
  exact one_ne_zero him

end Iso

/-! ### Grothendieck rings -/

section Grothendieck

universe u v

/-- Proposition 4.10.3, the isomorphism of based rings: for a finite group `G` and a
`3`-cocycle `ω` with values in `kˣ`, the group ring `ℤG` with its basis of group elements is
isomorphic as a based ring to the Grothendieck ring of the category `Vec_G^ω` of `G`-graded
vector spaces with its basis of classes of simple objects. -/
theorem exists_isBasedRingIso_groupRing_vecG (k : Type u) [Field k] {G : Type v} [Group G]
    [Finite G] (ω : groupCohomology.mulCocycles₃ G kˣ) :
    ∃ e : MonoidAlgebra ℤ G ≃+* TensorCat.GrothendieckRing (TensorCat.VecG k ω),
      IsBasedRingIso (Set.range (MonoidAlgebra.basis G ℤ))
        (TensorCat.GrothendieckRing.simpleClasses (TensorCat.VecG k ω)) e := by
  obtain ⟨e, -, he⟩ := TensorCat.GrothendieckRing.Sanity.vecG_exists_ringEquiv k ω
  refine ⟨e, ?_⟩
  have hr : Set.range (MonoidAlgebra.basis G ℤ) = Set.range (MonoidAlgebra.of ℤ G) := by
    ext x
    simp [MonoidAlgebra.basis_apply, MonoidAlgebra.of_apply]
  unfold IsBasedRingIso
  rw [hr]
  exact he

end Grothendieck

/-! ### The structures that bundle a basis with its laws -/

section Bundled

variable {ι A : Type*} [Ring A]

/-- The condition on a basis is `Module.Basis.IsZPlusBasis`. -/
theorem isZPlusBasis_iff_basis (b : Basis ι ℤ A) : IsZPlusBasis b ↔ b.IsZPlusBasis :=
  Iff.rfl

/-- A basis makes the ring a `ℤ₊`-ring exactly when it is the basis of a `ZPlusRing`. -/
theorem isZPlusRing_iff_exists_zPlusRing (b : Basis ι ℤ A) :
    IsZPlusRing b ↔ ∃ R : ZPlusRing ι A, R.basis = b :=
  ⟨fun h => ⟨⟨b, h.1, h.2⟩, rfl⟩, fun ⟨R, hR⟩ => hR ▸ ⟨R.isZPlusBasis, R.repr_one_nonneg⟩⟩

/-- A basis makes the ring a based ring exactly when it is the basis of a `BasedRing`. -/
theorem isBasedRing_iff_exists_basedRing (b : Basis ι ℤ A) :
    IsBasedRing b ↔ ∃ R : BasedRing ι A, R.basis = b := by
  constructor
  · rintro ⟨hz, star, hinv, hanti, h1, h0⟩
    refine ⟨⟨⟨b, hz.1, hz.2⟩, star, hinv, hanti, fun i => ?_, h0⟩, rfl⟩
    have h := h1 (star i)
    rwa [hinv i] at h
  · rintro ⟨R, rfl⟩
    refine ⟨⟨R.isZPlusBasis, R.repr_one_nonneg⟩, R.dual, R.dual_involutive, R.dualMap_mul,
      fun j => ?_, R.tau_mul_of_ne⟩
    have h := R.tau_mul_dual (R.dual j)
    rwa [R.dual_involutive j] at h

/-- A basis makes the ring a multifusion ring exactly when it is the basis of a
`MultifusionRing`. -/
theorem isMultifusionRing_iff_exists_multifusionRing (b : Basis ι ℤ A) :
    IsMultifusionRing b ↔ ∃ R : MultifusionRing ι A, R.basis = b := by
  constructor
  · rintro ⟨hb, hfin⟩
    obtain ⟨R, rfl⟩ := (isBasedRing_iff_exists_basedRing b).1 hb
    exact ⟨⟨R, hfin⟩, rfl⟩
  · rintro ⟨R, rfl⟩
    exact ⟨(isBasedRing_iff_exists_basedRing _).2 ⟨R.toBasedRing, rfl⟩, R.finite_index⟩

/-- A basis makes the ring a fusion ring exactly when it is the basis of a `FusionRing`. -/
theorem isFusionRing_iff_exists_fusionRing (b : Basis ι ℤ A) :
    IsFusionRing b ↔ ∃ R : FusionRing ι A, R.basis = b := by
  constructor
  · rintro ⟨hb, hu, hfin⟩
    obtain ⟨R, rfl⟩ := (isBasedRing_iff_exists_basedRing b).1 hb
    exact ⟨⟨⟨R, hfin⟩, hu⟩, rfl⟩
  · rintro ⟨R, rfl⟩
    exact ⟨(isBasedRing_iff_exists_basedRing _).2 ⟨R.toBasedRing, rfl⟩, R.isUnital,
      R.finite_index⟩

end Bundled

end ZPlusRingSanity
