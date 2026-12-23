import Canon.RingTheory.FrobeniusPerronDim.Regular.Sanity
import Canon.RingTheory.FrobeniusPerronDim.Sanity
import Canon.RingTheory.ZPlusRing.Basic.Sanity
import Canon.RingTheory.ZPlusRing.Examples
import Canon.RingTheory.ZPlusRing.FrobeniusPerron

/-!
# Tests for the Frobenius–Perron numbers of bundled rings

The numbers `λᵢ` are compared with the matrices of left multiplication and with `FPdim`, and are
computed on bundled rings that are shown to exist: the Ising ring (`1, 1, √2`), the
representation ring of the symmetric group on three letters (`1, 1, 2`), the rings
`G ∪ {X}` with `X² = n X + ∑ g` (`1` on `G`, `(n + √(n² + 4|G|)) / 2` at `X`) and group rings.

The canonical regular element is regular, has coordinate `1` at the unit and is the only regular
element with that coordinate; the linear extension of `FPdim` takes the value `FPdimRing` on it.
Its values are computed on the same rings and on the Yang–Lee ring.
-/

namespace ZPlusRingFrobeniusPerronSanity

open Module ZPlusRingB StructureConstants
open scoped TensorProduct Matrix

/-! ### The numbers attached to the basis elements -/

section Basis

variable {ι A : Type*} [Ring A]

/-- The basis of a bundled fusion ring makes the ring a fusion ring. -/
theorem isFusionRing_basis (R : FusionRing ι A) : IsFusionRing R.basis :=
  (ZPlusRingBasicSanity.exists_fusionRing_iff _).1 ⟨R, rfl⟩

/-- `λᵢ` is the value of the dimension function at `bᵢ`. -/
theorem frobeniusPerronDimBasis_eq_FPdim (R : ZPlusRing ι A) (i : ι) :
    R.frobeniusPerronDimBasis i = FPdim R.basis (R.basis i) :=
  (FrobeniusPerronDimSanity.FPdim_basis R.basis i).symm

/-- `λᵢ` is the supremum of the non-negative eigenvalues of the integer matrix of left
multiplication by `bᵢ` in the basis, with columns indexed by the factor on the right. -/
theorem frobeniusPerronDimBasis_eq_sSup_matrix [Fintype ι] [DecidableEq ι] (R : ZPlusRing ι A)
    (i : ι) :
    R.frobeniusPerronDimBasis i = sSup {r : ℝ | 0 ≤ r ∧ ∃ v : ι → ℝ, v ≠ 0 ∧
      (Algebra.leftMulMatrix R.basis (R.basis i)).map (Int.cast : ℤ → ℝ) *ᵥ v = r • v} :=
  FrobeniusPerronDimSanity.perronEigenvalue_eq_sSup_leftMulMatrix R.basis _

/-- In finite rank `λᵢ` is itself an eigenvalue, with an eigenvector whose entries are
non-negative. -/
theorem exists_eigenvector_frobeniusPerronDimBasis [Fintype ι] [DecidableEq ι]
    (R : ZPlusRing ι A) (i : ι) :
    ∃ v : ι → ℝ, v ≠ 0 ∧ (∀ j, 0 ≤ v j) ∧
      (Algebra.leftMulMatrix R.basis (R.basis i)).map (Int.cast : ℤ → ℝ) *ᵥ v =
        R.frobeniusPerronDimBasis i • v :=
  have : Nonempty ι := ⟨i⟩
  FrobeniusPerronDimSanity.exists_nonneg_eigenvector R.basis _ fun k j => by
    rw [Algebra.leftMulMatrix_eq_repr_mul]
    exact R.isZPlusBasis i j k

/-- In a fusion ring every `λᵢ` is at least `1`, in particular positive. -/
theorem one_le_frobeniusPerronDimBasis (R : FusionRing ι A) (i : ι) :
    1 ≤ R.toZPlusRing.frobeniusPerronDimBasis i := by
  rw [frobeniusPerronDimBasis_eq_FPdim]
  exact FusionRing.one_le_FPdim_basis (isFusionRing_basis R) i

/-- In a fusion ring the basis element that is the unit has `λ = 1`. -/
theorem frobeniusPerronDimBasis_of_basis_eq_one (R : FusionRing ι A) {i : ι}
    (hi : R.basis i = 1) : R.toZPlusRing.frobeniusPerronDimBasis i = 1 := by
  rw [frobeniusPerronDimBasis_eq_FPdim, hi]
  exact FusionRing.FPdim_one (isFusionRing_basis R)

/-- Positive numbers that multiply like the basis are the `λᵢ`. -/
theorem frobeniusPerronDimBasis_eq_of_pos [Fintype ι] (R : ZPlusRing ι A) (d : ι → ℝ)
    (hd : ∀ i, 0 < d i) (h : ∀ i j, ∑ k, (R.basis.repr (R.basis i * R.basis j) k : ℝ) * d k =
      d i * d j) : R.frobeniusPerronDimBasis = d :=
  funext fun i => perronEigenvalue_basis_eq_of_pos R.basis R.isZPlusBasis d hd h i

end Basis

section BasisValues

/-- The Ising fusion ring exists and has `λ = 1, 1, √2`.  The trace of left multiplication by
`V` is `0`, so `λ` is not the sum of the eigenvalues. -/
theorem exists_ising_frobeniusPerronDimBasis :
    ∃ R : FusionRing (Fin 3) ising.Carrier,
      R.toZPlusRing.frobeniusPerronDimBasis = ![1, 1, √2] := by
  obtain ⟨R, hR⟩ := ZPlusRingBasicSanity.exists_fusionRing_ising
  refine ⟨R, frobeniusPerronDimBasis_eq_of_pos _ isingDim isingDim_pos fun i j => ?_⟩
  simp only [hR, repr_basis_mul_basis]
  exact isingDim_mul i j

/-- The representation ring of the symmetric group on three letters exists as a fusion ring, and
its `λ` are the degrees `1, 1, 2`. -/
theorem exists_repS3_frobeniusPerronDimBasis :
    ∃ R : FusionRing (Fin 3) repS3.Carrier,
      R.basis = repS3.basis ∧ R.toZPlusRing.frobeniusPerronDimBasis = repS3Dim := by
  obtain ⟨R, hR⟩ := (ZPlusRingBasicSanity.exists_fusionRing_iff repS3.basis).2
    ⟨repS3.isBasedRing_basis id (by decide) (by decide) (by decide) (by decide) (by decide),
      ⟨0, repS3_basis_zero⟩, inferInstance⟩
  refine ⟨R, hR, frobeniusPerronDimBasis_eq_of_pos _ repS3Dim repS3Dim_pos fun i j => ?_⟩
  simp only [hR, repr_basis_mul_basis]
  exact repS3Dim_mul i j

/-- The group ring of a finite group exists as a fusion ring, and all its `λ` are `1`. -/
theorem exists_groupRing_frobeniusPerronDimBasis (G : Type*) [Group G] [Finite G] :
    ∃ R : FusionRing G (MonoidAlgebra ℤ G),
      R.toZPlusRing.frobeniusPerronDimBasis = fun _ => 1 := by
  obtain ⟨R, hR⟩ := ZPlusRingBasicSanity.exists_fusionRing_groupRing (G := G)
  refine ⟨R, funext fun g => ?_⟩
  rw [frobeniusPerronDimBasis_eq_FPdim, hR]
  exact FrobeniusPerronDimSanity.FPdim_groupRing g

variable (G : Type*) [Group G] [Fintype G] (n : ℕ)

/-- The positive root of `x² = n x + |G|`. -/
noncomputable def nearGroupRoot : ℝ := (n + √((n : ℝ) ^ 2 + 4 * Fintype.card G)) / 2

/-- In the ring with basis `G ∪ {X}`, `gX = Xg = X` and `X² = n X + ∑ g`, the group elements
have `λ = 1` and `X` has `λ` the positive root of `x² = n x + |G|`. -/
theorem frobeniusPerronDimBasis_groupExt :
    (FusionRing.groupExt G n).toZPlusRing.frobeniusPerronDimBasis =
      fun o => o.elim (nearGroupRoot G n) fun _ => 1 := by
  classical
  have hsq : nearGroupRoot G n ^ 2 = n * nearGroupRoot G n + Fintype.card G := by
    have hs := Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (n : ℝ) ^ 2 + 4 * Fintype.card G)
    rw [nearGroupRoot]
    linear_combination hs / 4
  have hb : ∀ o, GroupRingExt.basis G n o = o.elim (.mk 0 1) fun g => .mk (.single g 1) 0 := fun o =>
    (GroupRingExt.basis G n).repr.injective <| by
      ext o'
      cases o <;> cases o' <;> simp [Finsupp.single_apply]
  have hB : (FusionRing.groupExt G n).basis = GroupRingExt.basis G n := rfl
  refine frobeniusPerronDimBasis_eq_of_pos _ _ (fun o => ?_) fun i j => ?_
  · cases o with
    | none =>
      have : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
      simp only [Option.elim, nearGroupRoot]
      positivity
    | some g => exact one_pos
  · simp only [hB, Fintype.sum_option]
    rcases i with _ | g <;> rcases j with _ | h <;>
      simp [hb, Finsupp.single_apply, MonoidAlgebra.coeff_sum]
    linear_combination -hsq

/-- `TY_G`: the element `X` has `λ = √|G|`. -/
theorem frobeniusPerronDimBasis_tambaraYamagami :
    (FusionRing.tambaraYamagami G).toZPlusRing.frobeniusPerronDimBasis none =
      √(Fintype.card G) := by
  rw [FusionRing.tambaraYamagami, frobeniusPerronDimBasis_groupExt]
  change nearGroupRoot G 0 = _
  rw [nearGroupRoot, Nat.cast_zero, zero_pow two_ne_zero, zero_add, zero_add,
    Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), show (4 : ℝ) = 2 ^ 2 by norm_num,
    Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
  ring

end BasisValues

/-! ### The canonical regular element -/

section Canonical

variable {ι A : Type*} [Ring A] [Fintype ι] (R : FusionRing ι A)

/-- The coordinate at `bᵢ` of the canonical regular element is `λᵢ`. -/
theorem repr_canonicalRegularElement (i : ι) :
    (Algebra.TensorProduct.basis ℝ R.basis).repr R.canonicalRegularElement i =
      R.toZPlusRing.frobeniusPerronDimBasis i := by
  rw [frobeniusPerronDimBasis_eq_FPdim]
  exact repr_sum_tmul R.basis _ i

/-- The canonical regular element has coordinate `1` at the unit. -/
theorem repr_canonicalRegularElement_one {i : ι} (hi : R.basis i = 1) :
    (Algebra.TensorProduct.basis ℝ R.basis).repr R.canonicalRegularElement i = 1 := by
  rw [repr_canonicalRegularElement, frobeniusPerronDimBasis_of_basis_eq_one R hi]

/-- It is a regular element. -/
theorem isRegularElement_canonical :
    IsRegularElementZPlusRing R.basis R.canonicalRegularElement :=
  RegularElementSanity.isRegularElement_sum_FPdim R.basis (isFusionRing_basis R)

/-- Left multiplication by every `x` scales it by `FPdim x`. -/
theorem one_tmul_mul_canonicalRegularElement (x : A) :
    (1 : ℝ) ⊗ₜ[ℤ] x * R.canonicalRegularElement =
      FPdim R.basis x • R.canonicalRegularElement :=
  (isRegularElement_canonical R).1 x

/-- It is the only regular element with coordinate `1` at the unit. -/
theorem eq_canonicalRegularElement {S : ℝ ⊗[ℤ] A} (hS : IsRegularElementZPlusRing R.basis S)
    {i : ι} (hi : R.basis i = 1)
    (h1 : (Algebra.TensorProduct.basis ℝ R.basis).repr S i = 1) :
    S = R.canonicalRegularElement := by
  have hf := isFusionRing_basis R
  have : Nonempty ι := ⟨i⟩
  obtain ⟨c, -, hc⟩ := RegularElementSanity.exists_pos_smul_eq R.basis R.isZPlusBasis
    (FrobeniusPerronDimSanity.isTransitiveZPlusRing_of_isFusionRing R.basis hf)
    (isRegularElement_canonical R) hS
  rw [hc, map_smul, Finsupp.smul_apply, repr_canonicalRegularElement_one R hi, smul_eq_mul,
    mul_one] at h1
  rw [hc, h1, one_smul]

/-- Every real-linear map on `ℝ ⊗ A` that extends `FPdim` takes at the canonical regular element
the value `FPdimRing`, the dimension of the fusion ring. -/
theorem extension_canonicalRegularElement (L : ℝ ⊗[ℤ] A →ₗ[ℝ] ℝ)
    (hL : ∀ x, L ((1 : ℝ) ⊗ₜ[ℤ] x) = FPdim R.basis x) :
    L R.canonicalRegularElement = FPdimRing R.basis := by
  rw [FusionRing.canonicalRegularElement, map_sum, FrobeniusPerronDimSanity.FPdimRing_eq_sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← hL, ← smul_eq_mul, ← map_smul, TensorProduct.smul_tmul', smul_eq_mul, mul_one, hL]

/-- Such an extension exists. -/
theorem exists_extension :
    ∃ L : ℝ ⊗[ℤ] A →ₗ[ℝ] ℝ, ∀ x, L ((1 : ℝ) ⊗ₜ[ℤ] x) = FPdim R.basis x := by
  refine ⟨(Algebra.TensorProduct.basis ℝ R.basis).constr ℝ fun i => FPdim R.basis (R.basis i),
    fun x => ?_⟩
  rw [FrobeniusPerronDimSanity.FPdim_apply, Basis.constr_apply_fintype]
  rw [Finsupp.sum_fintype _ _ fun i => by simp]
  simp [Algebra.TensorProduct.basis_repr_tmul, Basis.equivFun_apply,
    FrobeniusPerronDimSanity.FPdim_basis]

end Canonical

section CanonicalValues

/-- In the Ising ring the canonical regular element is `1 + χ + √2 V`, and the ring has
dimension `4`; the unweighted sum `1 + χ + V` is a different element. -/
theorem exists_ising_canonicalRegularElement :
    ∃ R : FusionRing (Fin 3) ising.Carrier, R.basis = ising.basis ∧
      (∀ i, (Algebra.TensorProduct.basis ℝ R.basis).repr R.canonicalRegularElement i =
        ![1, 1, √2] i) ∧ R.canonicalRegularElement ≠ ∑ i, (1 : ℝ) ⊗ₜ[ℤ] R.basis i ∧
      FPdimRing R.basis = 4 := by
  obtain ⟨R, hR⟩ := ZPlusRingBasicSanity.exists_fusionRing_ising
  have hd : R.toZPlusRing.frobeniusPerronDimBasis = ![1, 1, √2] :=
    frobeniusPerronDimBasis_eq_of_pos _ isingDim isingDim_pos fun i j => by
      simp only [hR, repr_basis_mul_basis]
      exact isingDim_mul i j
  refine ⟨R, hR, fun i => by rw [repr_canonicalRegularElement, hd], fun h => ?_, ?_⟩
  · have h2 := congrArg (fun S => (Algebra.TensorProduct.basis ℝ R.basis).repr S 2) h
    simp only [repr_canonicalRegularElement, hd, repr_sum_tmul] at h2
    have : (√2 : ℝ) = 1 := by simpa using h2
    exact irrational_sqrt_two.ne_one this
  · rw [hR]
    exact FrobeniusPerronDimSanity.FPdimRing_ising

/-- In the representation ring of the symmetric group on three letters the canonical regular
element is the class `1 + χ + 2 V` of the regular representation. -/
theorem exists_repS3_canonicalRegularElement :
    ∃ R : FusionRing (Fin 3) repS3.Carrier, R.basis = repS3.basis ∧
      R.canonicalRegularElement = (1 : ℝ) ⊗ₜ[ℤ] repS3.basis 0 +
        (1 : ℝ) ⊗ₜ[ℤ] repS3.basis 1 + (2 : ℝ) ⊗ₜ[ℤ] repS3.basis 2 := by
  obtain ⟨R, hR, hd⟩ := exists_repS3_frobeniusPerronDimBasis
  refine ⟨R, hR, ?_⟩
  rw [FusionRing.canonicalRegularElement, Fin.sum_univ_three]
  have h : ∀ i, FPdim R.basis (R.basis i) = repS3Dim i := fun i =>
    (frobeniusPerronDimBasis_eq_FPdim R.toZPlusRing i).symm.trans (congrFun hd i)
  rw [h, h, h, hR]
  simp [repS3Dim]

/-- In the Yang–Lee ring the canonical regular element is `1 + φ ω`, with `φ` the golden
ratio. -/
theorem exists_yangLee_canonicalRegularElement :
    ∃ R : FusionRing (Fin 2) (QuadraticAlgebra ℤ 1 1),
      R.canonicalRegularElement = (1 : ℝ) ⊗ₜ[ℤ] QuadraticAlgebra.basis (1 : ℤ) 1 0 +
        Real.goldenRatio ⊗ₜ[ℤ] QuadraticAlgebra.basis (1 : ℤ) 1 1 := by
  obtain ⟨R, hR, -⟩ := ZPlusRingBasicSanity.exists_fusionRing_yangLee
  refine ⟨R, ?_⟩
  rw [FusionRing.canonicalRegularElement, Fin.sum_univ_two, hR,
    FrobeniusPerronDimSanity.FPdim_yangLee.1, FrobeniusPerronDimSanity.FPdim_yangLee.2]

/-- In a group ring the canonical regular element is the sum of the group elements. -/
theorem exists_groupRing_canonicalRegularElement (G : Type*) [Group G] [Fintype G] :
    ∃ R : FusionRing G (MonoidAlgebra ℤ G),
      R.canonicalRegularElement = ∑ g, (1 : ℝ) ⊗ₜ[ℤ] MonoidAlgebra.basis G ℤ g := by
  obtain ⟨R, hR⟩ := ZPlusRingBasicSanity.exists_fusionRing_groupRing (G := G)
  refine ⟨R, Finset.sum_congr rfl fun g _ => ?_⟩
  rw [hR, FrobeniusPerronDimSanity.FPdim_groupRing g]

end CanonicalValues

end ZPlusRingFrobeniusPerronSanity
