import Canon.Subfactor.Witnesses.MatrixAmplification
import Canon.Subfactor.ConditionalExpectation

/-!
# The slice of a state over a system of matrix units

Let `e` be a system of matrix units in a von Neumann algebra `M` on `K`
(`MatrixAmplification.IsMatrixUnits`), so that `M` is the tensor product of the relative
commutant `N = unitsCommutant M e` of the units with the `ι × ι` matrices, the units being the
operators `1 ⊗ e i j`. For weights `w m ≥ 0` with sum `1` the map

`T ↦ ∑ m, w m • coeff e m m T`

is the slice `id ⊗ φ` of the state `φ` of the matrices with weights `w`: it is a conditional
expectation of `M` onto `N` (`MatrixAmplification.isExpectation_slice`) and sends `a * e k l` to
`φ (e k l) • a`, that is to `w k • a` for `k = l` and to `0` otherwise
(`MatrixAmplification.slice_mul_unit`).
-/

open scoped ComplexOrder

namespace MatrixAmplification

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The slice of the state with weights `w` over the matrix units `e`:
`T ↦ ∑ m, w m • coeff e m m T`, where `coeff e m m T = ∑ k, e k m * T * e m k`. -/
noncomputable def slice (e : ι → ι → K →L[ℂ] K) (w : ι → ℝ) (T : K →L[ℂ] K) : K →L[ℂ] K :=
  ∑ m, (w m : ℂ) • coeff e m m T

variable {e : ι → ι → K →L[ℂ] K} {M : VonNeumannAlgebra K} {w : ι → ℝ}

/-- The coefficients of a matrix unit: `coeff e i j (e k l)` is `1` for `i = k` and `l = j`, and
`0` otherwise. -/
theorem coeff_unit_eq (he : IsMatrixUnits e) (i j k l : ι) :
    coeff e i j (e k l) = if i = k ∧ l = j then 1 else 0 := by
  unfold coeff
  by_cases h : i = k ∧ l = j
  · obtain ⟨rfl, rfl⟩ := h
    rw [if_pos ⟨rfl, rfl⟩]
    have h1 : ∀ p ∈ Finset.univ, e p i * e i l * e l p = e p p := fun p _ => by
      rw [he.mul_same, he.mul_same]
    rw [Finset.sum_congr rfl h1, he.2.1]
  · rw [if_neg h]
    refine Finset.sum_eq_zero fun p _ => ?_
    by_cases hik : i = k
    · have hlj : l ≠ j := fun hlj => h ⟨hik, hlj⟩
      rw [mul_assoc, he.mul_of_ne k hlj, mul_zero]
    · rw [he.mul_of_ne p hik, zero_mul]

omit [CompleteSpace K] [DecidableEq ι] in
/-- Coefficients are linear on the right over operators commuting with the units. -/
theorem coeff_mul_right {b : K →L[ℂ] K} (hb : ∀ i j, e i j * b = b * e i j) (i j : ι)
    (T : K →L[ℂ] K) : coeff e i j (T * b) = coeff e i j T * b := by
  unfold coeff
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [mul_assoc, mul_assoc, mul_assoc, mul_assoc, hb j k]

/-- An operator commuting with the units is its own diagonal coefficient. -/
theorem coeff_of_comm (he : IsMatrixUnits e) {a : K →L[ℂ] K}
    (ha : ∀ i j, e i j * a = a * e i j) (m : ι) : coeff e m m a = a := by
  have h := coeff_mul_left ha m m (1 : K →L[ℂ] K)
  rwa [mul_one, coeff_one he, mul_one] at h

/-- The diagonal coefficients of a positive operator are positive. -/
theorem coeff_nonneg (he : IsMatrixUnits e) (m : ι) {T : K →L[ℂ] K} (hT : 0 ≤ T) :
    0 ≤ coeff e m m T := by
  unfold coeff
  refine Finset.sum_nonneg fun k _ => ?_
  rw [← he.2.2 m k]
  exact star_left_conjugate_nonneg hT (e m k)

/-- **The slice of a state is a conditional expectation.** For a system of matrix units `e` in a
von Neumann algebra `M` and weights `w m ≥ 0` with sum `1`, the map
`T ↦ ∑ m, w m • coeff e m m T` is a conditional expectation of `M` onto the relative commutant
of the units. -/
theorem isExpectation_slice (he : IsMatrixUnits e) (hM : ∀ i j, e i j ∈ M)
    (hw : ∀ m, 0 ≤ w m) (hw1 : ∑ m, w m = 1) :
    Subfactor.IsExpectation (unitsCommutant M e) M (slice e w) := by
  have hcomm : ∀ a ∈ unitsCommutant M e, ∀ i j, e i j * a = a * e i j :=
    fun a ha => ((mem_unitsCommutant_iff he).mp ha).2
  refine ⟨unitsCommutant_le he, fun x hx => ?_, fun x _ y _ => ?_, fun c x _ => ?_,
    fun x _ hx => ?_, fun a ha x _ b hb => ?_, fun a ha => ?_⟩
  · exact sum_mem fun m _ => (unitsCommutant M e).smul_mem _ (coeff_mem he hM m m hx)
  · simp only [slice, coeff_add, smul_add, Finset.sum_add_distrib]
  · simp only [slice, coeff_smul, Finset.smul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [smul_comm]
  · exact Finset.sum_nonneg fun m _ =>
      smul_nonneg (Complex.zero_le_real.mpr (hw m)) (coeff_nonneg he m hx)
  · simp only [slice, coeff_mul_right (hcomm b hb), coeff_mul_left (hcomm a ha), Finset.mul_sum,
      Finset.sum_mul, mul_smul_comm, smul_mul_assoc]
  · simp only [slice, coeff_of_comm he (hcomm a ha)]
    rw [← Finset.sum_smul, ← Complex.ofReal_sum, hw1, Complex.ofReal_one, one_smul]

/-- The slice of `a * e k l`, for `a` commuting with the units, is `w k • a` for `k = l` and `0`
otherwise: the slice is `id ⊗ φ` for the state `φ` of the matrices with `φ (e k k) = w k` and
`φ (e k l) = 0` for `k ≠ l`. -/
theorem slice_mul_unit (he : IsMatrixUnits e) (w : ι → ℝ) {a : K →L[ℂ] K}
    (ha : ∀ i j, e i j * a = a * e i j) (k l : ι) :
    slice e w (a * e k l) = if k = l then (w k : ℂ) • a else 0 := by
  simp only [slice, coeff_mul_left ha, coeff_unit_eq he]
  by_cases hkl : k = l
  · subst hkl
    rw [if_pos rfl, Finset.sum_eq_single k]
    · rw [if_pos ⟨rfl, rfl⟩, mul_one]
    · intro m _ hm
      rw [if_neg fun h => hm h.1, mul_zero, smul_zero]
    · intro h
      exact absurd (Finset.mem_univ k) h
  · rw [if_neg hkl]
    refine Finset.sum_eq_zero fun m _ => ?_
    rw [if_neg fun h => hkl (h.1.symm.trans h.2.symm), mul_zero, smul_zero]

end MatrixAmplification
