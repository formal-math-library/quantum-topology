import Canon.Lemmas.PerronFrobenius.FusionRing
import Canon.Lemmas.PerronFrobenius.RegularElement
import Canon.RingTheory.FrobeniusPerronDim.Regular

/-!
# Tests for regular elements of a `ℤ₊`-ring

The predicate `IsRegularElementZPlusRing b R` is checked on the basis and in coordinates, where
it says that the coordinate vector of `R` is a positive common eigenvector of the matrices of
left multiplication. In the source's setting a regular element exists and is unique up to a
positive factor; in a fusion ring the sum of the basis elements weighted by their
Frobenius–Perron dimensions is one. Examples: the sum of the group elements in a group ring,
the class `1 + χ + 2 V` of the regular representation in the representation ring of the
symmetric group on three letters, `1 + φ ω` in the Yang–Lee ring, the positive reals in the ring
of integers. Non-examples: zero, negative multiples, `1 + χ + V` in that representation ring,
and an eigenvector with a vanishing coordinate in the ring `ℤ[ω] / (ω² = ω)`.
-/

namespace RegularElementSanity

open Module ZPlusRingB
open scoped TensorProduct Matrix

section Coordinates

variable {ι A : Type*} [Ring A] (b : Basis ι ℤ A)

/-- The condition on left multiplication may be checked on the basis elements. -/
theorem isRegularElement_iff_basis (R : ℝ ⊗[ℤ] A) :
    IsRegularElementZPlusRing b R ↔
      (∀ i, (1 : ℝ) ⊗ₜ[ℤ] b i * R = FPdim b (b i) • R) ∧
        ∀ i, 0 < (Algebra.TensorProduct.basis ℝ b).repr R i :=
  and_congr_left' (forall_one_tmul_mul_eq_iff_basis b (FPdim b) R)

/-- An element is regular exactly when its coordinate vector `v` has positive entries and
satisfies `N_x v = FPdim(x) v` for the matrix `N_x` of left multiplication by each `x`. -/
theorem isRegularElement_iff_mulVec [Fintype ι] [DecidableEq ι] (R : ℝ ⊗[ℤ] A) :
    IsRegularElementZPlusRing b R ↔
      (∀ x, leftMulReal b x *ᵥ ⇑((Algebra.TensorProduct.basis ℝ b).repr R) =
        FPdim b x • ⇑((Algebra.TensorProduct.basis ℝ b).repr R)) ∧
        ∀ i, 0 < (Algebra.TensorProduct.basis ℝ b).repr R i :=
  and_congr_left' (forall_congr' fun x => one_tmul_mul_eq_smul_iff_mulVec b x _ R)

/-- Written out: `R = ∑ j, r j ⊗ b j` is regular exactly when the `r j` are positive and
`∑ j, c j • r j = FPdim(x) • r k` for all `x` and `k`, where `c j` is the coordinate of `x * b j`
at `k`. -/
theorem isRegularElement_sum_tmul_iff [Fintype ι] (r : ι → ℝ) :
    IsRegularElementZPlusRing b (∑ j, r j ⊗ₜ[ℤ] b j) ↔
      (∀ x k, ∑ j, (b.repr (x * b j) k : ℝ) * r j = FPdim b x * r k) ∧ ∀ i, 0 < r i := by
  classical
  have hrepr : ⇑((Algebra.TensorProduct.basis ℝ b).repr (∑ j, r j ⊗ₜ[ℤ] b j)) = r :=
    funext fun i => repr_sum_tmul b r i
  rw [isRegularElement_iff_mulVec, hrepr]
  refine and_congr_left' (forall_congr' fun x => ?_)
  rw [funext_iff]
  refine forall_congr' fun k => ?_
  simp [Matrix.mulVec, dotProduct, leftMulReal_apply]

/-- A positive multiple of a regular element is regular. -/
theorem isRegularElement_smul {R : ℝ ⊗[ℤ] A} (hR : IsRegularElementZPlusRing b R) {c : ℝ}
    (hc : 0 < c) : IsRegularElementZPlusRing b (c • R) := by
  refine ⟨fun x => ?_, fun i => ?_⟩
  · rw [mul_smul_comm, hR.1 x, smul_comm]
  · rw [map_smul, Finsupp.smul_apply, smul_eq_mul]
    exact mul_pos hc (hR.2 i)

/-- A regular element of a ring with a nonempty basis is not zero. -/
theorem isRegularElement_ne_zero [Nonempty ι] {R : ℝ ⊗[ℤ] A}
    (hR : IsRegularElementZPlusRing b R) : R ≠ 0 := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  rintro rfl
  have h := hR.2 i
  simp at h

/-- A regular element determines the Frobenius–Perron dimension: the factor by which left
multiplication by `x` scales it is `FPdim b x`. -/
theorem FPdim_eq_of_mul_eq [Nonempty ι] {R : ℝ ⊗[ℤ] A} (hR : IsRegularElementZPlusRing b R)
    {x : A} {c : ℝ} (h : (1 : ℝ) ⊗ₜ[ℤ] x * R = c • R) : FPdim b x = c := by
  rw [hR.1 x] at h
  exact smul_left_injective ℝ (isRegularElement_ne_zero b hR) h

end Coordinates

section SourceSetting

variable {ι A : Type*} [Ring A] (b : Basis ι ℤ A)

/-- In the source's setting, a transitive ring with a finite nonempty `ℤ₊`-basis, a regular
element exists. -/
theorem exists_isRegularElement [Fintype ι] [Nonempty ι] (hb : IsZPlusBasis b)
    (ht : IsTransitiveZPlusRing b) : ∃ R, IsRegularElementZPlusRing b R := by
  classical
  obtain ⟨r, hr, -, hl, -⟩ := exists_regular_vector b hb ht
  refine ⟨∑ j, r j ⊗ₜ[ℤ] b j, (isRegularElement_iff_mulVec b _).2 ?_⟩
  have hrepr : ⇑((Algebra.TensorProduct.basis ℝ b).repr (∑ j, r j ⊗ₜ[ℤ] b j)) = r :=
    funext fun i => repr_sum_tmul b r i
  rw [hrepr]
  exact ⟨hl, hr⟩

/-- In the source's setting two regular elements differ by a positive factor. -/
theorem exists_pos_smul_eq [Fintype ι] [Nonempty ι] (hb : IsZPlusBasis b)
    (ht : IsTransitiveZPlusRing b) {R S : ℝ ⊗[ℤ] A} (hR : IsRegularElementZPlusRing b R)
    (hS : IsRegularElementZPlusRing b S) : ∃ c : ℝ, 0 < c ∧ S = c • R := by
  classical
  rw [isRegularElement_iff_mulVec] at hR hS
  obtain ⟨c, hc⟩ := regular_vector_unique b hb ht hR.2 (hR.1 _) (hS.1 _)
  obtain ⟨i⟩ := ‹Nonempty ι›
  refine ⟨c, ?_, ?_⟩
  · have h := congrFun hc i
    have hS' := hS.2 i
    rw [h, Pi.smul_apply, smul_eq_mul] at hS'
    exact pos_of_mul_pos_left hS' (hR.2 i).le
  · apply (Algebra.TensorProduct.basis ℝ b).repr.injective
    apply DFunLike.coe_injective
    rw [hc, map_smul, Finsupp.coe_smul]

/-- In the source's setting a regular element is also scaled by `FPdim b y` under right
multiplication by every `y`. -/
theorem mul_one_tmul_eq [Fintype ι] [Nonempty ι] (hb : IsZPlusBasis b)
    (ht : IsTransitiveZPlusRing b) {R : ℝ ⊗[ℤ] A} (hR : IsRegularElementZPlusRing b R) (y : A)
    (k : ι) :
    ∑ j, (b.repr (b j * y) k : ℝ) * (Algebra.TensorProduct.basis ℝ b).repr R j =
      FPdim b y * (Algebra.TensorProduct.basis ℝ b).repr R k := by
  classical
  obtain ⟨r, hr, -, hl, hrr⟩ := exists_regular_vector b hb ht
  have hR' := (isRegularElement_iff_mulVec b R).1 hR
  obtain ⟨c, hc⟩ := regular_vector_unique b hb ht hr (hl _) (hR'.1 _)
  have h := congrFun (hrr y) k
  simp only [Matrix.mulVec, dotProduct, rightMulReal_apply, Pi.smul_apply, smul_eq_mul] at h
  simp only [hc, Pi.smul_apply, smul_eq_mul]
  calc ∑ j, (b.repr (b j * y) k : ℝ) * (c * r j)
      = c * ∑ j, (b.repr (b j * y) k : ℝ) * r j := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring
    _ = FPdim b y * (c * r k) := by rw [h]; ring

/-- The canonical regular element of a fusion ring: the sum of the basis elements weighted by
their Frobenius–Perron dimensions is regular. -/
theorem isRegularElement_sum_FPdim [Fintype ι] (hb : IsFusionRing b) :
    IsRegularElementZPlusRing b (∑ j, FPdim b (b j) ⊗ₜ[ℤ] b j) := by
  classical
  refine (isRegularElement_iff_mulVec b _).2 ?_
  have hrepr : ⇑((Algebra.TensorProduct.basis ℝ b).repr (∑ j, FPdim b (b j) ⊗ₜ[ℤ] b j)) =
      fun j => FPdim b (b j) := funext fun i => repr_sum_tmul b _ i
  rw [hrepr]
  exact ⟨fun x => FusionRing.leftMulReal_mulVec_FPdim hb x, fun i =>
    lt_of_lt_of_le zero_lt_one (FusionRing.one_le_FPdim_basis hb i)⟩

end SourceSetting

section Values

/-- In the group ring of a finite group the sum of the group elements is regular. -/
theorem isRegularElement_groupRing (G : Type*) [Group G] [Fintype G] :
    IsRegularElementZPlusRing (MonoidAlgebra.basis G ℤ)
      (∑ g, (1 : ℝ) ⊗ₜ[ℤ] MonoidAlgebra.basis G ℤ g) := by
  refine (isRegularElement_iff_basis _ _).2 ⟨fun g => ?_, fun g => ?_⟩
  · rw [FPdim_basis_eq_sSup, sSup_eigenvalues_mul_groupRing g, one_smul, Finset.mul_sum]
    simp only [Algebra.TensorProduct.tmul_mul_tmul, mul_one, MonoidAlgebra.basis_mul_basis]
    exact Fintype.sum_bijective (fun h => g * h) (Group.mulLeft_bijective g) _ _ fun _ => rfl
  · rw [repr_sum_tmul]
    exact zero_lt_one

/-- In the Yang–Lee ring `ℤ[ω] / (ω² = 1 + ω)` the element `1 + φ ω`, with `φ` the golden ratio,
is regular. -/
theorem isRegularElement_yangLee :
    IsRegularElementZPlusRing (QuadraticAlgebra.basis (1 : ℤ) 1)
      ((1 : ℝ) ⊗ₜ[ℤ] QuadraticAlgebra.basis (1 : ℤ) 1 0 +
        Real.goldenRatio ⊗ₜ[ℤ] QuadraticAlgebra.basis (1 : ℤ) 1 1) := by
  have hsum : (1 : ℝ) ⊗ₜ[ℤ] QuadraticAlgebra.basis (1 : ℤ) 1 0 +
      Real.goldenRatio ⊗ₜ[ℤ] QuadraticAlgebra.basis (1 : ℤ) 1 1 =
      ∑ j, ![1, Real.goldenRatio] j ⊗ₜ[ℤ] QuadraticAlgebra.basis (1 : ℤ) 1 j := by
    rw [Fin.sum_univ_two]
    rfl
  refine (isRegularElement_iff_basis _ _).2 ⟨fun i => ?_, fun i => ?_⟩
  · fin_cases i
    · simp only [Fin.zero_eta]
      rw [FPdim_quadratic_one_one.1, one_smul, QuadraticAlgebra.basis_zero_eq_one,
        ← Algebra.TensorProduct.one_def, one_mul]
    · simp only [Fin.mk_one]
      rw [FPdim_quadratic_one_one.2, mul_add, Algebra.TensorProduct.tmul_mul_tmul,
        Algebra.TensorProduct.tmul_mul_tmul, QuadraticAlgebra.basis_one_mul_basis_one,
        QuadraticAlgebra.basis_zero_eq_one, mul_one, one_mul, one_smul, one_smul, smul_add,
        TensorProduct.tmul_add, TensorProduct.smul_tmul', TensorProduct.smul_tmul', smul_eq_mul,
        smul_eq_mul, mul_one, ← pow_two, Real.goldenRatio_sq, TensorProduct.add_tmul, mul_one]
      abel
  · rw [hsum, repr_sum_tmul]
    fin_cases i
    · exact zero_lt_one
    · exact Real.goldenRatio_pos

/-- In the Yang–Lee ring the element `1 + ω` is not regular: `ω` does not scale it. -/
theorem not_isRegularElement_yangLee_one_add :
    ¬IsRegularElementZPlusRing (QuadraticAlgebra.basis (1 : ℤ) 1)
      ((1 : ℝ) ⊗ₜ[ℤ] QuadraticAlgebra.basis (1 : ℤ) 1 0 +
        (1 : ℝ) ⊗ₜ[ℤ] QuadraticAlgebra.basis (1 : ℤ) 1 1) := by
  intro h
  have hsum : (1 : ℝ) ⊗ₜ[ℤ] QuadraticAlgebra.basis (1 : ℤ) 1 0 +
      (1 : ℝ) ⊗ₜ[ℤ] QuadraticAlgebra.basis (1 : ℤ) 1 1 =
      ∑ j, (fun _ => (1 : ℝ)) j ⊗ₜ[ℤ] QuadraticAlgebra.basis (1 : ℤ) 1 j := by
    rw [Fin.sum_univ_two]
  rw [hsum, isRegularElement_sum_tmul_iff] at h
  have h1 := h.1 (QuadraticAlgebra.basis (1 : ℤ) 1 1) 0
  rw [FPdim_quadratic_one_one.2, Fin.sum_univ_two] at h1
  simp only [QuadraticAlgebra.basis_repr_mul] at h1
  norm_num at h1
  exact absurd h1 (ne_of_lt Real.one_lt_goldenRatio)

/-- In the representation ring of the symmetric group on three letters, with basis the classes
`1`, `χ`, `V` of the trivial, the sign and the two-dimensional representation, the class
`1 + χ + 2 V` of the regular representation is regular. -/
theorem isRegularElement_repS3 :
    IsRegularElementZPlusRing StructureConstants.repS3.basis
      ((1 : ℝ) ⊗ₜ[ℤ] StructureConstants.repS3.basis 0 +
        (1 : ℝ) ⊗ₜ[ℤ] StructureConstants.repS3.basis 1 +
        (2 : ℝ) ⊗ₜ[ℤ] StructureConstants.repS3.basis 2) := by
  have hsum : (1 : ℝ) ⊗ₜ[ℤ] StructureConstants.repS3.basis 0 +
      (1 : ℝ) ⊗ₜ[ℤ] StructureConstants.repS3.basis 1 +
      (2 : ℝ) ⊗ₜ[ℤ] StructureConstants.repS3.basis 2 =
      ∑ j, repS3Dim j ⊗ₜ[ℤ] StructureConstants.repS3.basis j := by
    rw [Fin.sum_univ_three]
    rfl
  refine (isRegularElement_iff_basis _ _).2 ⟨fun i => ?_, fun i => ?_⟩
  · rw [FPdim_basis_eq_sSup, sSup_eigenvalues_mul_repS3 i]
    simp only [mul_add, Algebra.TensorProduct.tmul_mul_tmul, one_mul, smul_add,
      TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    fin_cases i
    · simp only [Fin.zero_eta, StructureConstants.repS3_basis_zero, one_mul]
      simp [repS3Dim]
    · simp only [Fin.mk_one, StructureConstants.repS3_chi_mul_chi,
        StructureConstants.repS3_chi_mul_V, StructureConstants.repS3_basis_zero, mul_one]
      simp [repS3Dim]
      abel
    · simp only [Fin.reduceFinMk, StructureConstants.repS3_V_mul_chi,
        StructureConstants.repS3_V_mul_V, StructureConstants.repS3_basis_zero, mul_one]
      simp [repS3Dim, TensorProduct.tmul_add]
      rw [show (2 * 2 : ℝ) = 1 + 1 + 2 by norm_num, TensorProduct.add_tmul,
        TensorProduct.add_tmul]
      abel
  · rw [hsum, repr_sum_tmul]
    exact repS3Dim_pos i

/-- In the representation ring of the symmetric group on three letters the element
`1 + χ + V` is not regular: `V` does not scale it by its dimension `2`. -/
theorem not_isRegularElement_repS3_one_add :
    ¬IsRegularElementZPlusRing StructureConstants.repS3.basis
      ((1 : ℝ) ⊗ₜ[ℤ] StructureConstants.repS3.basis 0 +
        (1 : ℝ) ⊗ₜ[ℤ] StructureConstants.repS3.basis 1 +
        (1 : ℝ) ⊗ₜ[ℤ] StructureConstants.repS3.basis 2) := by
  intro h
  have h2 := h.1 (StructureConstants.repS3.basis 2)
  rw [FPdim_basis_eq_sSup, sSup_eigenvalues_mul_repS3_two] at h2
  have h3 := congrArg (fun R => (Algebra.TensorProduct.basis ℝ StructureConstants.repS3.basis).repr
    R 0) h2
  simp only [mul_add, Algebra.TensorProduct.tmul_mul_tmul, smul_add, TensorProduct.smul_tmul',
    smul_eq_mul, mul_one, StructureConstants.repS3_V_mul_chi, StructureConstants.repS3_V_mul_V,
    StructureConstants.repS3_basis_zero] at h3
  simp only [TensorProduct.tmul_add, map_add, Finsupp.add_apply,
    Algebra.TensorProduct.basis_repr_tmul, ← StructureConstants.repS3_basis_zero,
    Basis.repr_self] at h3
  have h20 : (2 : Fin 3) ≠ 0 := by decide
  norm_num [Finsupp.single_apply, h20] at h3

end Values

section RankOne

/-- In the ring of integers with its basis `1` the regular elements are the positive reals. -/
theorem isRegularElement_int_iff (r : ℝ) :
    IsRegularElementZPlusRing (Basis.singleton Unit ℤ) (r ⊗ₜ[ℤ] (1 : ℤ)) ↔ 0 < r := by
  rw [isRegularElement_iff_basis]
  constructor
  · intro h
    simpa [Algebra.TensorProduct.basis_repr_tmul] using h.2 ()
  · intro hr
    refine ⟨fun i => ?_, fun i => ?_⟩
    · rw [Basis.singleton_apply, FPdim_singleton, Int.cast_one, one_smul,
        ← Algebra.TensorProduct.one_def, one_mul]
    · simpa [Algebra.TensorProduct.basis_repr_tmul] using hr

/-- In the ring of integers the element `2` is regular. -/
theorem isRegularElement_int_two :
    IsRegularElementZPlusRing (Basis.singleton Unit ℤ) ((2 : ℝ) ⊗ₜ[ℤ] (1 : ℤ)) :=
  (isRegularElement_int_iff 2).2 two_pos

/-- In the ring of integers the element `-1`, an eigenvector of every left multiplication, is
not regular: its coordinate is negative. -/
theorem not_isRegularElement_int_neg_one :
    ¬IsRegularElementZPlusRing (Basis.singleton Unit ℤ) ((-1 : ℝ) ⊗ₜ[ℤ] (1 : ℤ)) := by
  rw [isRegularElement_int_iff]
  norm_num

/-- Zero is not regular in the ring of integers. -/
theorem not_isRegularElement_int_zero :
    ¬IsRegularElementZPlusRing (Basis.singleton Unit ℤ) (0 : ℝ ⊗[ℤ] ℤ) := by
  intro h
  have h0 := h.2 ()
  simp at h0

end RankOne

section Idempotent

/-- In the ring `ℤ[ω] / (ω² = ω)`, which is not transitive, the element `ω` is scaled by
`FPdim x` under left multiplication by every `x`, is not zero and has coordinates `0` and `1`,
but it is not regular: a coordinate vanishes. -/
theorem not_isRegularElement_idempotent :
    (∀ x, (1 : ℝ) ⊗ₜ[ℤ] x * (1 : ℝ) ⊗ₜ[ℤ] QuadraticAlgebra.basis (0 : ℤ) 1 1 =
        FPdim (QuadraticAlgebra.basis (0 : ℤ) 1) x •
          (1 : ℝ) ⊗ₜ[ℤ] QuadraticAlgebra.basis (0 : ℤ) 1 1) ∧
      (Algebra.TensorProduct.basis ℝ (QuadraticAlgebra.basis (0 : ℤ) 1)).repr
        ((1 : ℝ) ⊗ₜ[ℤ] QuadraticAlgebra.basis (0 : ℤ) 1 1) 0 = 0 ∧
      (Algebra.TensorProduct.basis ℝ (QuadraticAlgebra.basis (0 : ℤ) 1)).repr
        ((1 : ℝ) ⊗ₜ[ℤ] QuadraticAlgebra.basis (0 : ℤ) 1 1) 1 = 1 ∧
      ¬IsRegularElementZPlusRing (QuadraticAlgebra.basis (0 : ℤ) 1)
        ((1 : ℝ) ⊗ₜ[ℤ] QuadraticAlgebra.basis (0 : ℤ) 1 1) := by
  have h0 : (Algebra.TensorProduct.basis ℝ (QuadraticAlgebra.basis (0 : ℤ) 1)).repr
      ((1 : ℝ) ⊗ₜ[ℤ] QuadraticAlgebra.basis (0 : ℤ) 1 1) 0 = 0 := by
    simp [Algebra.TensorProduct.basis_repr_tmul]
  refine ⟨(forall_one_tmul_mul_eq_iff_basis (QuadraticAlgebra.basis (0 : ℤ) 1) _ _).2
    fun i => ?_, h0, ?_, fun h => ?_⟩
  · rw [FPdim_quadratic_zero_one, one_smul, Algebra.TensorProduct.tmul_mul_tmul, mul_one]
    fin_cases i
    · simp only [Fin.zero_eta]
      rw [QuadraticAlgebra.basis_zero_eq_one, one_mul]
    · simp only [Fin.mk_one]
      rw [QuadraticAlgebra.basis_one_mul_basis_one, zero_smul, zero_add, one_smul]
  · simp [Algebra.TensorProduct.basis_repr_tmul]
  · have h1 := h.2 0
    rw [h0] at h1
    exact lt_irrefl 0 h1

end Idempotent

end RegularElementSanity
