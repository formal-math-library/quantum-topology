/-
Tests for transitive rings and Frobenius–Perron dimensions in `ℤ₊`-rings.
-/
import Canon.Lemmas.Grothendieck.Fusion
import Canon.Lemmas.PerronFrobenius.FusionRing
import Canon.Lemmas.PerronFrobenius.Values
import Canon.Lemmas.ZPlusRing.SkewTriangular
import Canon.RingTheory.FrobeniusPerronDim
import Canon.TensorCat.FPdim

/-!
# Tests for Frobenius–Perron dimensions in `ℤ₊`-rings

The examples are those of Etingof–Gelaki–Nikshych–Ostrik, Sections 3.1 and 3.3, on Mathlib's
rings:

* group rings `ℤG` with the group elements `MonoidAlgebra.basis G ℤ`: every basis element has
  dimension `1` and the ring has dimension `|G|`;
* the rank two rings with `ω² = a + bω` and the basis `1, ω`, Mathlib's `QuadraticAlgebra ℤ a b`:
  for `a = b = 1`, the Yang–Lee ring, the dimension of `ω` is the golden ratio;
* the Ising ring, with dimensions `1, 1, √2`, and the representation ring of `S₃`, with
  dimensions `1, 1, 2`, built from their structure constants;
* matrix rings with the matrix units, which are not transitive and have no unit among the basis
  elements: there the dimension is not multiplicative (Remark 3.3.7).
* the upper triangular integer matrices of size two with a basis for which only the half of
  transitivity on right multiples holds.

The general properties are Propositions 3.3.4, 3.3.6, 3.3.9, 3.3.11 and 3.3.13, Corollary
3.3.10 and the remarks after Definition 3.3.12 of the same book.
-/

namespace FrobeniusPerronDimSanity

open Module ZPlusRingB

/-! ### Transitive rings -/

section Transitive

/-- The rank two ring with `ω² = a + bω` is transitive exactly when `a ≠ 0`. -/
theorem isTransitiveZPlusRing_quadratic_iff (a b : ℤ) :
    IsTransitiveZPlusRing (QuadraticAlgebra.basis a b) ↔ a ≠ 0 :=
  transitive_quadratic_iff a b

/-- The Yang–Lee ring, with `ω² = 1 + ω`, is transitive. -/
theorem isTransitiveZPlusRing_yangLee : IsTransitiveZPlusRing (QuadraticAlgebra.basis (1 : ℤ) 1) :=
  (isTransitiveZPlusRing_quadratic_iff 1 1).2 one_ne_zero

/-- The ring with `ω² = ω` is not transitive: the identity does not occur in any multiple
of `ω`. -/
theorem not_isTransitiveZPlusRing_idempotent :
    ¬ IsTransitiveZPlusRing (QuadraticAlgebra.basis (0 : ℤ) 1) :=
  fun h => (isTransitiveZPlusRing_quadratic_iff 0 1).1 h rfl

/-- The group ring of every group is transitive. -/
theorem isTransitiveZPlusRing_groupRing (G : Type*) [Group G] :
    IsTransitiveZPlusRing (MonoidAlgebra.basis G ℤ) :=
  fun x z => transitive_groupRing x z

/-- The group ring of the symmetric group on three letters is transitive. -/
theorem isTransitiveZPlusRing_groupRing_perm :
    IsTransitiveZPlusRing (MonoidAlgebra.basis (Equiv.Perm (Fin 3)) ℤ) :=
  isTransitiveZPlusRing_groupRing _

/-- The ring of integer matrices of size two with the matrix units is not transitive. -/
theorem not_isTransitiveZPlusRing_matrix_two :
    ¬ IsTransitiveZPlusRing (Matrix.stdBasis ℤ (Fin 2) (Fin 2)) :=
  not_transitive_stdBasis (i := (0 : Fin 2)) (j := 1) (by decide)

/-- In the ring of upper triangular integer matrices of size two with the basis `E₁₁`,
`E₁₁ + E₁₂ + E₂₂`, `E₁₁ + E₁₂ + 2 E₂₂`, every basis element occurs in a right multiple of every
basis element by a basis element: the half of transitivity on right multiples holds. -/
theorem exists_repr_mul_ne_zero_skewTriangular (x z : Fin 3) :
    ∃ y, StructureConstants.skewTriangular.basis.repr
      (StructureConstants.skewTriangular.basis x * StructureConstants.skewTriangular.basis y) z ≠
        0 :=
  StructureConstants.skewTriangular_exists_repr_mul_ne_zero x z

/-- That ring of upper triangular matrices is not transitive: the half of transitivity on left
multiples fails, since every left multiple of `E₁₁` by a basis element is `E₁₁`, in which the
second basis element does not occur. So the two halves of the definition are independent. -/
theorem not_isTransitiveZPlusRing_skewTriangular :
    ¬ IsTransitiveZPlusRing StructureConstants.skewTriangular.basis := by
  intro h
  obtain ⟨y, hy⟩ := (h 0 1).2
  exact hy (StructureConstants.skewTriangular_repr_mul_basis_zero y)

variable {ι A : Type*} [Ring A] (b : Basis ι ℤ A)

/-- A unital based ring is transitive (Exercise 3.3.2); the rank need not be finite. -/
theorem isTransitiveZPlusRing_of_isBasedRing (hb : IsBasedRing b) (h1 : ∃ i, b i = 1) :
    IsTransitiveZPlusRing b :=
  isTransitive_of_isBasedRing b hb h1

/-- A fusion ring is transitive. -/
theorem isTransitiveZPlusRing_of_isFusionRing (hb : IsFusionRing b) : IsTransitiveZPlusRing b :=
  isTransitive_of_isFusionRing b hb

/-- In a transitive ring with a finite `ℤ₊`-basis, every basis element occurs with a positive
coefficient in the product of the sum of all basis elements with any basis element, on either
side. -/
theorem repr_sum_mul_pos [Fintype ι] (hb : IsZPlusBasis b) (ht : IsTransitiveZPlusRing b)
    (j k : ι) :
    0 < b.repr ((∑ i, b i) * b j) k ∧ 0 < b.repr (b j * ∑ i, b i) k := by
  classical
  have h1 := leftMulReal_sum_pos b hb ht k j
  have h2 := rightMulReal_sum_pos b hb ht k j
  rw [leftMulReal_apply] at h1
  rw [rightMulReal_apply] at h2
  exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩

end Transitive

/-! ### The largest eigenvalue -/

section Eigenvalue

variable {ι A : Type*} [Ring A]

/-- The number `perronEigenvalue x` is non-negative. -/
theorem perronEigenvalue_nonneg (x : A) : 0 ≤ perronEigenvalue x :=
  Real.sSup_nonneg fun _ hr => hr.1

/-- Left multiplication by `1` has largest eigenvalue `1`, in a ring with a nonempty basis. -/
theorem perronEigenvalue_one [Nonempty ι] (b : Basis ι ℤ A) : perronEigenvalue (1 : A) = 1 :=
  sSup_eigenvalues_mul_one b

/-- Left multiplication by `-1` has no non-negative eigenvalue, and `perronEigenvalue` has its
default value `0`. -/
theorem perronEigenvalue_neg_one : perronEigenvalue (-1 : A) = 0 := by
  have hempty : {r : ℝ | 0 ≤ r ∧
      Module.End.HasEigenvalue ((LinearMap.mul ℤ A (-1)).baseChange ℝ) r} = ∅ := by
    refine Set.eq_empty_iff_forall_notMem.2 ?_
    rintro r ⟨hr, h⟩
    obtain ⟨v, hv⟩ := h.exists_hasEigenvector
    have hmul : LinearMap.mul ℤ A (-1) = -LinearMap.id := by
      ext y
      simp
    have h1 := hv.apply_eq_smul
    rw [hmul, LinearMap.baseChange_neg, LinearMap.baseChange_id, LinearMap.neg_apply,
      LinearMap.id_apply] at h1
    have h2 : (r + 1) • v = 0 := by
      rw [add_smul, one_smul, ← h1, neg_add_cancel]
    rcases smul_eq_zero.1 h2 with h3 | h3
    · linarith
    · exact hv.2 h3
  rw [perronEigenvalue, hempty, Real.sSup_empty]

/-- **The largest eigenvalue exists.** For an element `x` of a ring with a finite nonempty
`ℤ`-basis such that the products `x * b j` have non-negative coordinates, the set of the
non-negative real eigenvalues of left multiplication by `x` has a greatest element, and it is
`perronEigenvalue x`. -/
theorem isGreatest_perronEigenvalue [Finite ι] [Nonempty ι] (b : Basis ι ℤ A) (x : A)
    (hx : ∀ j k, 0 ≤ b.repr (x * b j) k) :
    IsGreatest {r : ℝ | 0 ≤ r ∧
      Module.End.HasEigenvalue ((LinearMap.mul ℤ A x).baseChange ℝ) r} (perronEigenvalue x) := by
  classical
  cases nonempty_fintype ι
  exact isGreatest_eigenvalues_mul b x hx

/-- **A positive eigenvector computes the largest eigenvalue.** Let `b` be a finite `ℤ₊`-basis
and `d` a positive function on the index set with `∑ k, c i j k * d k = d i * d j`, where
`c i j k` is the coordinate at `k` of `b i * b j`.  Then `perronEigenvalue (b i) = d i`. -/
theorem perronEigenvalue_basis_eq_of_pos [Fintype ι] (b : Basis ι ℤ A) (hb : IsZPlusBasis b)
    (d : ι → ℝ) (hd : ∀ i, 0 < d i)
    (h : ∀ i j, ∑ k, (b.repr (b i * b j) k : ℝ) * d k = d i * d j) (i : ι) :
    perronEigenvalue (b i) = d i :=
  ZPlusRingB.perronEigenvalue_basis_eq_of_pos b hb d hd h i

/-- In the Yang–Lee ring, with `ω² = 1 + ω`, left multiplication by `ω` has largest eigenvalue
the golden ratio. -/
theorem perronEigenvalue_yangLee :
    perronEigenvalue (QuadraticAlgebra.basis (1 : ℤ) 1 1) = Real.goldenRatio :=
  sSup_eigenvalues_mul_quadratic_one_one

/-- In the ring with `ω² = a + bω` and `a, b ≥ 0`, left multiplication by `ω` has largest
eigenvalue `(b + √(b² + 4a)) / 2`. -/
theorem perronEigenvalue_quadratic {a b : ℤ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    perronEigenvalue (QuadraticAlgebra.basis a b 1) = ((b : ℝ) + √((b : ℝ) ^ 2 + 4 * a)) / 2 :=
  sSup_eigenvalues_mul_quadratic_one ha hb

/-- In the Ising ring, left multiplication by the basis element `V` with `V² = 1 + χ` has
largest eigenvalue `√2`. -/
theorem perronEigenvalue_ising :
    perronEigenvalue (StructureConstants.ising.basis 2) = √2 :=
  sSup_eigenvalues_mul_ising_two

/-- In the Ising ring, `0` is also a non-negative eigenvalue of left multiplication by `V`:
the largest non-negative eigenvalue is not the only one. -/
theorem hasEigenvalue_zero_ising :
    Module.End.HasEigenvalue ((LinearMap.mul ℤ StructureConstants.ising.Carrier
      (StructureConstants.ising.basis 2)).baseChange ℝ) 0 ∧
      perronEigenvalue (StructureConstants.ising.basis 2) ≠ 0 := by
  refine ⟨zero_mem_eigenvalues_mul_ising_two.2, ?_⟩
  rw [perronEigenvalue_ising]
  positivity

/-- In the group ring of a finite group, left multiplication by a group element has largest
eigenvalue `1`. -/
theorem perronEigenvalue_groupRing {G : Type*} [Group G] [Finite G] (g : G) :
    perronEigenvalue (MonoidAlgebra.basis G ℤ g) = 1 :=
  sSup_eigenvalues_mul_groupRing g

/-- In a matrix ring, left multiplication by a diagonal matrix unit has largest
eigenvalue `1`. -/
theorem perronEigenvalue_stdBasis_diag {n : Type*} [Fintype n] [DecidableEq n] (i : n) :
    perronEigenvalue (Matrix.stdBasis ℤ n n (i, i)) = 1 :=
  sSup_eigenvalues_mul_stdBasis_diag i

/-- In a matrix ring, left multiplication by a matrix unit off the diagonal is nilpotent and
has largest eigenvalue `0`. -/
theorem perronEigenvalue_stdBasis_offDiag {n : Type*} [Fintype n] [DecidableEq n] {i j : n}
    (h : i ≠ j) : perronEigenvalue (Matrix.stdBasis ℤ n n (i, j)) = 0 :=
  sSup_eigenvalues_mul_stdBasis_offDiag h

end Eigenvalue

/-! ### The Frobenius–Perron theorem (Theorem 3.2.1) for `perronEigenvalue`

In a finite basis `b` the endomorphism "left multiplication by `x`" of `ℝ ⊗ A` has the integer
matrix `N_x = Algebra.leftMulMatrix b x`, whose entry `(k, j)` is the coordinate at `k` of
`x * b j`.  The tests below state the three parts of the theorem for this matrix and the number
`perronEigenvalue x`. -/

section FrobeniusPerronTheorem

open Matrix

variable {ι A : Type*} [Ring A] [Fintype ι] [DecidableEq ι] (b : Basis ι ℤ A) (x : A)

/-- In a finite basis `b`, a real number is an eigenvalue of left multiplication by `x` on
`ℝ ⊗ A` exactly when it is a real eigenvalue of the integer matrix `N_x` of left multiplication
by `x`. -/
theorem hasEigenvalue_baseChange_mul_iff (r : ℝ) :
    Module.End.HasEigenvalue ((LinearMap.mul ℤ A x).baseChange ℝ) r ↔
      ∃ v : ι → ℝ, v ≠ 0 ∧ (Algebra.leftMulMatrix b x).map (Int.cast : ℤ → ℝ) *ᵥ v = r • v := by
  rw [PerronFrobenius.hasEigenvalue_iff_exists_mulVec (Algebra.TensorProduct.basis ℝ b),
    toMatrix_baseChange_mul]
  rfl

/-- **The number `λ(N_x)` of the source.** In a finite basis `b`, `perronEigenvalue x` is the
supremum of the non-negative real eigenvalues of the integer matrix `N_x` of left multiplication
by `x`; in particular that supremum does not depend on the basis. -/
theorem perronEigenvalue_eq_sSup_leftMulMatrix :
    perronEigenvalue x = sSup {r : ℝ | 0 ≤ r ∧ ∃ v : ι → ℝ, v ≠ 0 ∧
      (Algebra.leftMulMatrix b x).map (Int.cast : ℤ → ℝ) *ᵥ v = r • v} := by
  simp only [perronEigenvalue, hasEigenvalue_baseChange_mul_iff b x]

variable [Nonempty ι]

/-- If the matrix `N_x` has non-negative entries, `perronEigenvalue x` is the maximum of the
Collatz–Wielandt quotients of `N_x`, the number `PerronFrobenius.perronRoot N_x`. -/
theorem perronEigenvalue_eq_perronRoot (hx : ∀ k j, 0 ≤ Algebra.leftMulMatrix b x k j) :
    perronEigenvalue x = PerronFrobenius.perronRoot
      ((Algebra.leftMulMatrix b x).map (Int.cast : ℤ → ℝ)) :=
  sSup_eigenvalues_mul_eq_perronRoot b x fun j k => by
    rw [← Algebra.leftMulMatrix_eq_repr_mul]
    exact hx k j

/-- **Frobenius–Perron theorem, part (1), eigenvector.** If the matrix `N_x` has non-negative
entries, it has an eigenvector with non-negative entries and eigenvalue `perronEigenvalue x`. -/
theorem exists_nonneg_eigenvector (hx : ∀ k j, 0 ≤ Algebra.leftMulMatrix b x k j) :
    ∃ v : ι → ℝ, v ≠ 0 ∧ (∀ i, 0 ≤ v i) ∧
      (Algebra.leftMulMatrix b x).map (Int.cast : ℤ → ℝ) *ᵥ v = perronEigenvalue x • v := by
  have hnn : ∀ k j, 0 ≤ (Algebra.leftMulMatrix b x).map (Int.cast : ℤ → ℝ) k j := fun k j => by
    simpa using hx k j
  obtain ⟨v, hv, h⟩ := PerronFrobenius.exists_eigenvector_mem_stdSimplex hnn
  obtain ⟨j, hj⟩ := PerronFrobenius.exists_pos_of_mem_stdSimplex hv
  exact ⟨v, Function.ne_iff.mpr ⟨j, hj.ne'⟩, hv.1, by
    rw [perronEigenvalue_eq_perronRoot b x hx, h]⟩

/-- **Frobenius–Perron theorem, part (1), domination.** If the matrix `N_x` has non-negative
entries, every complex eigenvalue `μ` of `N_x` satisfies `|μ| ≤ perronEigenvalue x`. -/
theorem norm_le_perronEigenvalue (hx : ∀ k j, 0 ≤ Algebra.leftMulMatrix b x k j) {μ : ℂ}
    {z : ι → ℂ} (hz : z ≠ 0)
    (h : (Algebra.leftMulMatrix b x).map (Int.cast : ℤ → ℂ) *ᵥ z = μ • z) :
    ‖μ‖ ≤ perronEigenvalue x := by
  have hnn : ∀ k j, 0 ≤ (Algebra.leftMulMatrix b x).map (Int.cast : ℤ → ℝ) k j := fun k j => by
    simpa using hx k j
  rw [perronEigenvalue_eq_perronRoot b x hx]
  refine PerronFrobenius.norm_le_perronRoot hnn hz ?_
  rw [← h]
  rfl

/-- **Frobenius–Perron theorem, part (2), eigenvector.** If the matrix `N_x` has strictly
positive entries, then `perronEigenvalue x` is positive, it has an eigenvector with strictly
positive entries, and every eigenvector for it is a multiple of that one. -/
theorem exists_pos_eigenvector (hx : ∀ k j, 0 < Algebra.leftMulMatrix b x k j) :
    0 < perronEigenvalue x ∧ ∃ v : ι → ℝ, (∀ i, 0 < v i) ∧
      (Algebra.leftMulMatrix b x).map (Int.cast : ℤ → ℝ) *ᵥ v = perronEigenvalue x • v ∧
      ∀ w : ι → ℝ,
        (Algebra.leftMulMatrix b x).map (Int.cast : ℤ → ℝ) *ᵥ w = perronEigenvalue x • w →
        ∃ c : ℝ, w = c • v := by
  have hpos : ∀ k j, 0 < (Algebra.leftMulMatrix b x).map (Int.cast : ℤ → ℝ) k j := fun k j => by
    simpa using hx k j
  rw [perronEigenvalue_eq_perronRoot b x fun k j => (hx k j).le]
  obtain ⟨v, -, hv, h, h0⟩ := PerronFrobenius.exists_pos_eigenvector hpos
  exact ⟨h0, v, hv, h, fun w hw => PerronFrobenius.eigenvector_unique hpos hv h hw⟩

/-- **Frobenius–Perron theorem, part (2), simplicity.** If the matrix `N_x` has strictly
positive entries, then `perronEigenvalue x` is a simple root of its characteristic
polynomial. -/
theorem rootMultiplicity_perronEigenvalue (hx : ∀ k j, 0 < Algebra.leftMulMatrix b x k j) :
    ((Algebra.leftMulMatrix b x).map (Int.cast : ℤ → ℝ)).charpoly.rootMultiplicity
      (perronEigenvalue x) = 1 := by
  have hpos : ∀ k j, 0 < (Algebra.leftMulMatrix b x).map (Int.cast : ℤ → ℝ) k j := fun k j => by
    simpa using hx k j
  rw [perronEigenvalue_eq_perronRoot b x fun k j => (hx k j).le]
  exact PerronFrobenius.rootMultiplicity_charpoly_perronRoot hpos

/-- **Frobenius–Perron theorem, part (2), strict domination.** If the matrix `N_x` has strictly
positive entries, every complex eigenvalue `μ` of `N_x` other than `perronEigenvalue x`
satisfies `|μ| < perronEigenvalue x`. -/
theorem norm_lt_perronEigenvalue (hx : ∀ k j, 0 < Algebra.leftMulMatrix b x k j) {μ : ℂ}
    {z : ι → ℂ} (hz : z ≠ 0)
    (h : (Algebra.leftMulMatrix b x).map (Int.cast : ℤ → ℂ) *ᵥ z = μ • z)
    (hμ : μ ≠ perronEigenvalue x) : ‖μ‖ < perronEigenvalue x := by
  have hpos : ∀ k j, 0 < (Algebra.leftMulMatrix b x).map (Int.cast : ℤ → ℝ) k j := fun k j => by
    simpa using hx k j
  rw [perronEigenvalue_eq_perronRoot b x fun k j => (hx k j).le] at hμ ⊢
  refine PerronFrobenius.norm_lt_perronRoot hpos hz ?_ hμ
  rw [← h]
  rfl

/-- **Frobenius–Perron theorem, part (3).** If the matrix `N_x` has non-negative entries and an
eigenvector `v` with strictly positive entries, then the eigenvalue of `v` is
`perronEigenvalue x`. -/
theorem perronEigenvalue_eq_of_pos_eigenvector (hx : ∀ k j, 0 ≤ Algebra.leftMulMatrix b x k j)
    {v : ι → ℝ} (hv : ∀ i, 0 < v i) {r : ℝ}
    (h : (Algebra.leftMulMatrix b x).map (Int.cast : ℤ → ℝ) *ᵥ v = r • v) :
    perronEigenvalue x = r := by
  have hnn : ∀ k j, 0 ≤ (Algebra.leftMulMatrix b x).map (Int.cast : ℤ → ℝ) k j := fun k j => by
    simpa using hx k j
  rw [perronEigenvalue_eq_perronRoot b x hx]
  exact (PerronFrobenius.eq_perronRoot_of_pos_eigenvector hnn hv h).symm

/-- If the matrix `N_x` has non-negative entries, `perronEigenvalue x` is a root of the
characteristic polynomial of `N_x`, hence an algebraic integer. -/
theorem isIntegral_perronEigenvalue (hx : ∀ k j, 0 ≤ Algebra.leftMulMatrix b x k j) :
    Polynomial.aeval (perronEigenvalue x) (Algebra.leftMulMatrix b x).charpoly = 0 ∧
      IsIntegral ℤ (perronEigenvalue x) := by
  rw [perronEigenvalue_eq_perronRoot b x hx]
  exact ⟨PerronFrobenius.aeval_perronRoot_charpoly _ hx,
    PerronFrobenius.isIntegral_perronRoot _ hx⟩

/-- If the matrix `N_x` has non-negative entries, `perronEigenvalue x` dominates its algebraic
conjugates: every complex root `z` of its minimal polynomial over `ℤ` has
`|z| ≤ perronEigenvalue x`. -/
theorem norm_le_perronEigenvalue_of_aeval_minpoly
    (hx : ∀ k j, 0 ≤ Algebra.leftMulMatrix b x k j) {z : ℂ}
    (hz : Polynomial.aeval z (minpoly ℤ (perronEigenvalue x)) = 0) :
    ‖z‖ ≤ perronEigenvalue x := by
  rw [perronEigenvalue_eq_perronRoot b x hx] at hz ⊢
  exact PerronFrobenius.norm_le_perronRoot_of_aeval_minpoly _ hx hz

end FrobeniusPerronTheorem

/-! ### The Frobenius–Perron dimension: values -/

section Values

variable {ι A : Type*} [Ring A] (b : Basis ι ℤ A)

/-- On a basis element the Frobenius–Perron dimension is the largest non-negative eigenvalue
of left multiplication. -/
theorem FPdim_basis (i : ι) : FPdim b (b i) = perronEigenvalue (b i) :=
  ZPlusRingB.FPdim_basis b i

/-- The Frobenius–Perron dimension is the additive extension of its values on the basis. -/
theorem FPdim_apply (x : A) :
    FPdim b x = (b.repr x).sum fun i c => (c : ℝ) * perronEigenvalue (b i) := by
  have h : FPdim b x = b.constr ℤ (fun i => perronEigenvalue (b i)) x := rfl
  rw [h, Basis.constr_apply]
  exact Finsupp.sum_congr fun i _ => by rw [zsmul_eq_mul]

/-- In the Yang–Lee ring the basis elements `1` and `ω` have Frobenius–Perron dimensions `1`
and the golden ratio. -/
theorem FPdim_yangLee :
    FPdim (QuadraticAlgebra.basis (1 : ℤ) 1) (QuadraticAlgebra.basis (1 : ℤ) 1 0) = 1 ∧
      FPdim (QuadraticAlgebra.basis (1 : ℤ) 1) (QuadraticAlgebra.basis (1 : ℤ) 1 1) =
        Real.goldenRatio :=
  ⟨(FPdim_basis _ 0).trans (sSup_eigenvalues_mul_quadratic_zero 1 1),
    (FPdim_basis _ 1).trans sSup_eigenvalues_mul_quadratic_one_one⟩

/-- In the Yang–Lee ring the element `1 - ω` has Frobenius–Perron dimension `1 - φ`, a negative
number: away from the basis the dimension is defined by additivity. -/
theorem FPdim_yangLee_sub :
    FPdim (QuadraticAlgebra.basis (1 : ℤ) 1)
      (QuadraticAlgebra.basis (1 : ℤ) 1 0 - QuadraticAlgebra.basis (1 : ℤ) 1 1) =
        1 - Real.goldenRatio := by
  rw [map_sub, FPdim_yangLee.1, FPdim_yangLee.2]

/-- In the Ising ring the basis elements `1`, `χ`, `V` have Frobenius–Perron dimensions
`1`, `1`, `√2`. -/
theorem FPdim_ising :
    FPdim StructureConstants.ising.basis (StructureConstants.ising.basis 0) = 1 ∧
      FPdim StructureConstants.ising.basis (StructureConstants.ising.basis 1) = 1 ∧
      FPdim StructureConstants.ising.basis (StructureConstants.ising.basis 2) = √2 :=
  ⟨(FPdim_basis _ 0).trans sSup_eigenvalues_mul_ising_zero,
    (FPdim_basis _ 1).trans sSup_eigenvalues_mul_ising_one,
    (FPdim_basis _ 2).trans sSup_eigenvalues_mul_ising_two⟩

/-- In the representation ring of `S₃` the basis elements `1`, `χ`, `V` have Frobenius–Perron
dimensions `1`, `1`, `2`. -/
theorem FPdim_repS3 :
    FPdim StructureConstants.repS3.basis (StructureConstants.repS3.basis 0) = 1 ∧
      FPdim StructureConstants.repS3.basis (StructureConstants.repS3.basis 1) = 1 ∧
      FPdim StructureConstants.repS3.basis (StructureConstants.repS3.basis 2) = 2 :=
  ⟨(FPdim_basis _ 0).trans sSup_eigenvalues_mul_repS3_zero,
    (FPdim_basis _ 1).trans sSup_eigenvalues_mul_repS3_one,
    (FPdim_basis _ 2).trans sSup_eigenvalues_mul_repS3_two⟩

/-- In the group ring of a finite group every group element has Frobenius–Perron
dimension `1`. -/
theorem FPdim_groupRing {G : Type*} [Group G] [Finite G] (g : G) :
    FPdim (MonoidAlgebra.basis G ℤ) (MonoidAlgebra.basis G ℤ g) = 1 :=
  (FPdim_basis _ g).trans (sSup_eigenvalues_mul_groupRing g)

end Values

/-! ### The Frobenius–Perron dimension: properties -/

section Properties

variable {ι A : Type*} [Ring A] (b : Basis ι ℤ A)

/-- The Frobenius–Perron dimension is multiplicative in a transitive ring with a finite
`ℤ₊`-basis (Proposition 3.3.6 (1)). -/
theorem FPdim_mul [Finite ι] (hb : IsZPlusBasis b) (ht : IsTransitiveZPlusRing b) (x y : A) :
    FPdim b (x * y) = FPdim b x * FPdim b y :=
  ZPlusRingB.FPdim_mul b hb ht x y

/-- The Frobenius–Perron dimension of `1` is `1` in a transitive ring with a finite nonempty
`ℤ₊`-basis. -/
theorem FPdim_one [Finite ι] [Nonempty ι] (hb : IsZPlusBasis b) (ht : IsTransitiveZPlusRing b) :
    FPdim b 1 = 1 :=
  ZPlusRingB.FPdim_one b hb ht

/-- Basis elements have Frobenius–Perron dimension at least `1` in a transitive ring with a
finite `ℤ₊`-basis (Proposition 3.3.4 (2)). -/
theorem one_le_FPdim_basis [Finite ι] (hb : IsZPlusBasis b) (ht : IsTransitiveZPlusRing b)
    (i : ι) : 1 ≤ FPdim b (b i) :=
  ZPlusRingB.one_le_FPdim_basis b hb ht i

/-- Frobenius–Perron dimensions are algebraic integers (Proposition 3.3.4 (1)). -/
theorem isIntegral_FPdim [Finite ι] [Nonempty ι] (hb : IsZPlusBasis b)
    (ht : IsTransitiveZPlusRing b) (x : A) : IsIntegral ℤ (FPdim b x) :=
  ZPlusRingB.isIntegral_FPdim b hb ht x

/-- The Frobenius–Perron dimension of a basis element dominates its conjugates: every complex
root of its minimal polynomial has norm at most that dimension (Proposition 3.3.4 (1)). -/
theorem norm_le_FPdim_basis [Finite ι] (hb : IsZPlusBasis b) (i : ι) {z : ℂ}
    (hz : Polynomial.aeval z (minpoly ℤ (FPdim b (b i))) = 0) : ‖z‖ ≤ FPdim b (b i) :=
  ZPlusRingB.norm_le_FPdim_basis_of_aeval_minpoly b hb i hz

/-- **Uniqueness of the dimension character** (Proposition 3.3.6 (3)): in a transitive ring
with a finite `ℤ₊`-basis, a ring homomorphism to the real numbers with non-negative values on
the basis is the Frobenius–Perron dimension. -/
theorem FPdim_eq_of_ringHom_nonneg [Finite ι] (hb : IsZPlusBasis b)
    (ht : IsTransitiveZPlusRing b) (χ : A →+* ℝ) (hχ : ∀ i, 0 ≤ χ (b i)) (x : A) :
    FPdim b x = χ x :=
  ZPlusRingB.FPdim_eq_of_ringHom_nonneg b hb ht χ hχ x

/-- A ring homomorphism to the real numbers that is positive on a finite `ℤ₊`-basis is the
Frobenius–Perron dimension; transitivity is not needed. -/
theorem FPdim_eq_of_ringHom_pos [Finite ι] (hb : IsZPlusBasis b) (χ : A →+* ℝ)
    (hχ : ∀ i, 0 < χ (b i)) (x : A) : FPdim b x = χ x :=
  ZPlusRingB.FPdim_eq_of_ringHom_pos b hb χ hχ x

/-- **Elements with non-negative coordinates** (Proposition 3.3.6 (4)): in a transitive ring
with a finite nonempty `ℤ₊`-basis, the Frobenius–Perron dimension of such an element is the
largest non-negative eigenvalue of its left multiplication. -/
theorem FPdim_eq_perronEigenvalue [Finite ι] [Nonempty ι] (hb : IsZPlusBasis b)
    (ht : IsTransitiveZPlusRing b) {x : A} (hx : ∀ i, 0 ≤ b.repr x i) :
    FPdim b x = perronEigenvalue x :=
  ZPlusRingB.FPdim_eq_perronEigenvalue b hb ht hx

/-- **The regular eigenvector** (Proposition 3.3.6 (2)): in a transitive ring with a finite
nonempty `ℤ₊`-basis there are positive numbers `r i` such that the element with coordinates
`r` is multiplied by `FPdim b x` under left multiplication by every `x` and under right
multiplication by every `x`. -/
theorem exists_regular_vector [Fintype ι] [Nonempty ι] (hb : IsZPlusBasis b)
    (ht : IsTransitiveZPlusRing b) :
    ∃ r : ι → ℝ, (∀ i, 0 < r i) ∧
      (∀ x k, ∑ j, (b.repr (x * b j) k : ℝ) * r j = FPdim b x * r k) ∧
      ∀ x k, ∑ j, (b.repr (b j * x) k : ℝ) * r j = FPdim b x * r k := by
  classical
  obtain ⟨r, hr, -, hl, hrr⟩ := ZPlusRingB.exists_regular_vector b hb ht
  refine ⟨r, hr, fun x k => ?_, fun x k => ?_⟩
  · have h := congrFun (hl x) k
    simpa [Matrix.mulVec, dotProduct, leftMulReal_apply] using h
  · have h := congrFun (hrr x) k
    simpa [Matrix.mulVec, dotProduct, rightMulReal_apply] using h

/-- **Invariance under anti-automorphisms** (Proposition 3.3.9): in a transitive ring with a
finite `ℤ₊`-basis, the Frobenius–Perron dimension is invariant under every additive map that
reverses products, fixes `1` and sends basis elements to basis elements. -/
theorem FPdim_antiHom [Finite ι] (hb : IsZPlusBasis b) (ht : IsTransitiveZPlusRing b)
    (σ : A →+ A) (h1 : σ 1 = 1) (hmul : ∀ x y, σ (x * y) = σ y * σ x)
    (hσ : ∀ i, ∃ j, σ (b i) = b j) (x : A) : FPdim b (σ x) = FPdim b x :=
  ZPlusRingB.FPdim_antiHom b hb ht σ h1 hmul hσ x

/-- **Homomorphisms preserve dimensions** (Proposition 3.3.13 (1)): a ring homomorphism between
transitive rings with finite `ℤ₊`-bases that sends basis elements to elements with non-negative
coordinates preserves Frobenius–Perron dimensions. -/
theorem FPdim_map {ι' A' : Type*} [Ring A'] [Finite ι] [Finite ι'] [Nonempty ι']
    (hb : IsZPlusBasis b) (ht : IsTransitiveZPlusRing b) (b' : Basis ι' ℤ A')
    (hb' : IsZPlusBasis b') (ht' : IsTransitiveZPlusRing b') (f : A →+* A')
    (hf : ∀ i j, 0 ≤ b'.repr (f (b i)) j) (x : A) : FPdim b' (f x) = FPdim b x :=
  ZPlusRingB.FPdim_map b hb ht b' hb' ht' f hf x

/-- **The unit is needed** (Remark 3.3.7): on the ring of integer matrices of size two with
its basis of matrix units the Frobenius–Perron dimension is not multiplicative. -/
theorem not_FPdim_mul_matrix_two :
    FPdim (Matrix.stdBasis ℤ (Fin 2) (Fin 2))
        (Matrix.stdBasis ℤ (Fin 2) (Fin 2) (0, 0) * Matrix.stdBasis ℤ (Fin 2) (Fin 2) (1, 1)) ≠
      FPdim (Matrix.stdBasis ℤ (Fin 2) (Fin 2)) (Matrix.stdBasis ℤ (Fin 2) (Fin 2) (0, 0)) *
        FPdim (Matrix.stdBasis ℤ (Fin 2) (Fin 2)) (Matrix.stdBasis ℤ (Fin 2) (Fin 2) (1, 1)) :=
  not_FPdim_mul_stdBasis (by decide)

/-- In a fusion ring the Frobenius–Perron dimension is a ring homomorphism with values at
least `1` on the basis. -/
theorem FPdim_fusionRing (hb : IsFusionRing b) :
    (∀ x y, FPdim b (x * y) = FPdim b x * FPdim b y) ∧ FPdim b 1 = 1 ∧
      ∀ i, 1 ≤ FPdim b (b i) :=
  ⟨FusionRing.FPdim_mul hb, FusionRing.FPdim_one hb, FusionRing.one_le_FPdim_basis hb⟩

/-- **Dimension one means invertible** (Corollary 3.3.10): in a fusion ring a basis element of
Frobenius–Perron dimension `1` has a two-sided inverse among the basis elements. -/
theorem exists_inverse_of_FPdim_eq_one (hb : IsFusionRing b) (i : ι) (hi : FPdim b (b i) = 1) :
    ∃ j, b i * b j = 1 ∧ b j * b i = 1 :=
  FusionRing.exists_inverse_of_FPdim_eq_one hb i hi

/-- **The canonical regular element** (Proposition 3.3.11): in a fusion ring the element
`R = ∑ FPdim (b j) • b j` is regular, that is left and right multiplication by every `x`
multiply its coordinate vector by `FPdim b x`. -/
theorem regular_element_fusionRing [Fintype ι] (hb : IsFusionRing b) (x : A) (k : ι) :
    ∑ j, (b.repr (x * b j) k : ℝ) * FPdim b (b j) = FPdim b x * FPdim b (b k) ∧
      ∑ j, (b.repr (b j * x) k : ℝ) * FPdim b (b j) = FPdim b x * FPdim b (b k) := by
  classical
  constructor
  · have h := congrFun (FusionRing.leftMulReal_mulVec_FPdim hb x) k
    simpa [Matrix.mulVec, dotProduct, leftMulReal_apply] using h
  · have h := congrFun (FusionRing.rightMulReal_mulVec_FPdim hb x) k
    simpa [Matrix.mulVec, dotProduct, rightMulReal_apply] using h

end Properties

/-! ### The Frobenius–Perron dimension of a ring -/

section Ring

variable {ι A : Type*} [Ring A] (b : Basis ι ℤ A)

/-- For a finite basis the Frobenius–Perron dimension of the ring is the value of `FPdim` at
the element `∑ FPdim (b i) • b i` of the ring tensored with the real numbers, written out: the
sum of the products `FPdim (b i) * FPdim (b i)`. -/
theorem FPdimRing_eq_sum_mul [Fintype ι] : FPdimRing b = ∑ i, FPdim b (b i) * FPdim b (b i) := by
  rw [FPdimRing_eq_sum]
  exact Finset.sum_congr rfl fun i _ => sq _

/-- The Yang–Lee ring has Frobenius–Perron dimension `(5 + √5) / 2`. -/
theorem FPdimRing_yangLee : FPdimRing (QuadraticAlgebra.basis (1 : ℤ) 1) = (5 + √5) / 2 := by
  rw [FPdimRing_eq_sum, Fin.sum_univ_two, FPdim_yangLee.1, FPdim_yangLee.2, Real.goldenRatio_sq,
    Real.goldenRatio]
  ring

/-- The Ising ring has Frobenius–Perron dimension `4`. -/
theorem FPdimRing_ising : FPdimRing StructureConstants.ising.basis = 4 := by
  rw [FPdimRing_eq_sum, Fin.sum_univ_three, FPdim_ising.1, FPdim_ising.2.1, FPdim_ising.2.2,
    Real.sq_sqrt (by norm_num)]
  norm_num

/-- The representation ring of `S₃` has Frobenius–Perron dimension `6`. -/
theorem FPdimRing_repS3 : FPdimRing StructureConstants.repS3.basis = 6 := by
  rw [FPdimRing_eq_sum, Fin.sum_univ_three, FPdim_repS3.1, FPdim_repS3.2.1, FPdim_repS3.2.2]
  norm_num

/-- The group ring of a finite group has Frobenius–Perron dimension the order of the group. -/
theorem FPdimRing_groupRing (G : Type*) [Group G] [Finite G] :
    FPdimRing (MonoidAlgebra.basis G ℤ) = Nat.card G := by
  cases nonempty_fintype G
  rw [FPdimRing_eq_sum, Finset.sum_congr rfl fun g _ => by rw [FPdim_groupRing g, one_pow],
    Finset.sum_const, Finset.card_univ, Nat.card_eq_fintype_card, nsmul_eq_mul, mul_one]

/-- The group ring of the symmetric group on three letters has Frobenius–Perron
dimension `6`. -/
theorem FPdimRing_groupRing_perm :
    FPdimRing (MonoidAlgebra.basis (Equiv.Perm (Fin 3)) ℤ) = 6 := by
  rw [FPdimRing_groupRing, Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
  norm_num [Nat.factorial]

/-- The Frobenius–Perron dimension of a fusion ring is an algebraic integer and is at least
`1`. -/
theorem FPdimRing_fusionRing (hb : IsFusionRing b) :
    IsIntegral ℤ (FPdimRing b) ∧ 1 ≤ FPdimRing b :=
  ⟨FusionRing.isIntegral_FPdimRing hb, FusionRing.one_le_FPdimRing hb⟩

/-- **Homomorphisms of fusion rings** (Proposition 3.3.13 (3)).  Let `f` be a ring homomorphism
between fusion rings whose matrix has entries `≥ 0` and such that every basis element of the
target occurs in the image of a basis element of the source.  Then `f` carries the canonical
regular element `∑ FPdim (b i) • b i` of the source to that of the target multiplied by the
quotient of the Frobenius–Perron dimensions of the two rings, and this quotient is an algebraic
integer. -/
theorem FPdimRing_div_of_ringHom {ι' A' : Type*} [Ring A'] (b' : Basis ι' ℤ A') [Fintype ι]
    (hb : IsFusionRing b) (hb' : IsFusionRing b') (f : A →+* A')
    (hf : ∀ i j, 0 ≤ b'.repr (f (b i)) j) (hsurj : ∀ j, ∃ i, b'.repr (f (b i)) j ≠ 0) :
    (∀ j, ∑ i, (b'.repr (f (b i)) j : ℝ) * FPdim b (b i)
        = FPdimRing b / FPdimRing b' * FPdim b' (b' j)) ∧
      IsIntegral ℤ (FPdimRing b / FPdimRing b') :=
  ⟨FusionRing.map_FPdim_basis hb hb' f hf hsurj,
    FusionRing.isIntegral_FPdimRing_div hb hb' f hf hsurj⟩

/-- **`FPdim(A) - 1` is totally non-negative** (remark after Definition 3.3.12): for a fusion
ring every complex root of the minimal polynomial over `ℤ` of `FPdimRing b - 1` is a
non-negative real number. -/
theorem FPdimRing_sub_one_totally_nonneg (hb : IsFusionRing b) {z : ℂ}
    (hz : Polynomial.aeval z (minpoly ℤ (FPdimRing b - 1)) = 0) : ∃ r : ℝ, 0 ≤ r ∧ z = r :=
  FusionRing.exists_nonneg_of_aeval_minpoly_FPdimRing_sub_one hb hz

end Ring

/-! ### Fusion categories -/

section Category

open CategoryTheory TensorCat

universe w v u

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [IsFusion k C]

include k in
/-- **Objects of a fusion category.** On the Grothendieck ring of a fusion category, with any basis
formed by the classes of the simple objects, the Frobenius–Perron dimension of the class of an
object is the Frobenius–Perron dimension `TensorCat.FPdim` of the object. -/
theorem FPdim_mk {ι : Type*} (b : Basis ι ℤ (GrothendieckRing C))
    (hb : Set.range b = GrothendieckRing.simpleClasses C) (X : C) :
    ZPlusRingB.FPdim b (GrothendieckRing.mk X) = TensorCat.FPdim X :=
  (GrothendieckRing.perronEigenvalue_mk_eq_FPdim k b hb X).symm

/-- **The dimension of a fusion category.** Over an algebraically closed field the classes of the
simple objects form a basis of the Grothendieck ring for which the Frobenius–Perron dimension of the
ring is that of the category, `TensorCat.FPdimCat`. -/
theorem exists_basis_FPdimRing_eq_FPdimCat [IsAlgClosed k] :
    ∃ b : Basis (SimpleClass C) ℤ (GrothendieckRing C),
      (∀ a, b a = GrothendieckRing.mk a.out) ∧ FPdimRing b = FPdimCat k C := by
  obtain ⟨b, hb, h⟩ := GrothendieckRing.exists_basis_finsum_sq_eq_FPdimRing k (C := C)
  exact ⟨b, hb, h.symm⟩

end Category

end FrobeniusPerronDimSanity
