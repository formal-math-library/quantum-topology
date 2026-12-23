import Canon.Lemmas.Subfactor.PimsnerPopaSum
import Canon.Lemmas.Subfactor.TraceExpectation
import Canon.Subfactor.Witnesses.MatrixAmplification

/-!
# Block-diagonal subalgebras of a matrix amplification

Witnesses for inclusions with a nontrivial relative commutant.

* `MatrixAmplification.blockCommutant M e c`: for a system of matrix units `e` in `M` and a
  colouring `c` of the indices, the operators of `M` that commute with the units `e i j` with
  `c i = c j`. For `M = M₀ ⊗ Mₙ(ℂ)` this is the direct sum over the colours of the copies
  `M₀ ⊗ 1` in the diagonal blocks.
* `MatrixAmplification.isQuasiBasis_blockUnits`: the rescaled matrix units
  `√(blockSize c j) • e i j` form a Pimsner–Popa basis of `M` over the block commutant, for the
  trace-preserving conditional expectation.
* `MatrixAmplification.sum_blockUnits_mul_star`, `sum_blockUnits_mul_unit_mul_star`,
  `sum_blockUnits_mul_mul_star`, `sum_unit_mul_mul_unit`: the sums `∑ b * x * star b` over this
  basis.

The file only provides examples and lemmas; it defines no notion of the library.
-/

open ContinuousLinearMap

namespace MatrixAmplification

open VonNeumannAlgebra

section Block

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
variable {ι κ : Type*}

/-- The operators of a von Neumann algebra `M` that commute with those matrix units `e i j` whose
indices `i` and `j` have the same colour under `c`, as a von Neumann algebra. For the matrices
over an algebra `M₀` these are the block-diagonal matrices, with one block for each colour, whose
blocks are scalar matrices over `M₀`. -/
noncomputable def blockCommutant (M : VonNeumannAlgebra K) (e : ι → ι → K →L[ℂ] K)
    (c : ι → κ) : VonNeumannAlgebra K where
  toStarSubalgebra := StarSubalgebra.centralizer ℂ
    ((M.commutant : Set (K →L[ℂ] K)) ∪ {T | ∃ i j, c i = c j ∧ e i j = T})
  centralizer_centralizer' := Set.centralizer_centralizer_centralizer _

/-- The number of indices with the same colour as `j`. -/
def blockSize [Fintype ι] [DecidableEq κ] (c : ι → κ) (j : ι) : ℕ :=
  (Finset.univ.filter fun k => c k = c j).card

/-- The matrix units, with `e i j` rescaled by the square root of the size of the block
of `j`. -/
noncomputable def blockUnits [Fintype ι] [DecidableEq κ] (e : ι → ι → K →L[ℂ] K) (c : ι → κ)
    (p : ι × ι) : K →L[ℂ] K :=
  ((Real.sqrt (blockSize c p.2) : ℝ) : ℂ) • e p.1 p.2

/-- A block contains its index, so its size is positive. -/
theorem blockSize_pos [Fintype ι] [DecidableEq κ] (c : ι → κ) (j : ι) : 0 < blockSize c j :=
  Finset.card_pos.mpr ⟨j, by simp⟩

variable [Fintype ι] [DecidableEq ι]
variable {M : VonNeumannAlgebra K} {e : ι → ι → K →L[ℂ] K} {c : ι → κ}

/-- Membership in the block commutant. -/
theorem mem_blockCommutant_iff (he : IsMatrixUnits e) {T : K →L[ℂ] K} :
    T ∈ blockCommutant M e c ↔ T ∈ M ∧ ∀ i j, c i = c j → e i j * T = T * e i j := by
  show T ∈ StarSubalgebra.centralizer ℂ
    ((M.commutant : Set (K →L[ℂ] K)) ∪ {T | ∃ i j, c i = c j ∧ e i j = T}) ↔ _
  rw [StarSubalgebra.mem_centralizer_iff]
  constructor
  · intro h
    refine ⟨?_, fun i j hij => (h (e i j) (Or.inr ⟨i, j, hij, rfl⟩)).1⟩
    rw [← M.commutant_commutant, VonNeumannAlgebra.mem_commutant_iff]
    intro g hg
    exact (h g (Or.inl hg)).1
  · rintro ⟨hT, hcomm⟩ g (hg | ⟨i, j, hij, rfl⟩)
    · have h1 := VonNeumannAlgebra.mem_commutant_iff.mp hg T hT
      have h2 := VonNeumannAlgebra.mem_commutant_iff.mp (star_mem hg) T hT
      exact ⟨h1.symm, h2.symm⟩
    · refine ⟨hcomm i j hij, ?_⟩
      show star (e i j) * T = T * star (e i j)
      rw [he.2.2]
      exact hcomm j i hij.symm

/-- The block commutant is contained in the algebra. -/
theorem blockCommutant_le (he : IsMatrixUnits e) : blockCommutant M e c ≤ M :=
  fun _ hT => ((mem_blockCommutant_iff he).mp hT).1

/-- The block commutant contains the operators commuting with all the units. -/
theorem unitsCommutant_le_blockCommutant (he : IsMatrixUnits e) :
    unitsCommutant M e ≤ blockCommutant M e c := fun _ hT =>
  (mem_blockCommutant_iff he).mpr ⟨((mem_unitsCommutant_iff he).mp hT).1,
    fun i j _ => ((mem_unitsCommutant_iff he).mp hT).2 i j⟩

/-- For a constant colouring the block commutant is the commutant of all the units. -/
theorem blockCommutant_const (he : IsMatrixUnits e) (a : κ) :
    blockCommutant M e (fun _ : ι => a) = unitsCommutant M e := by
  refine le_antisymm (fun T hT => ?_) (unitsCommutant_le_blockCommutant he)
  exact (mem_unitsCommutant_iff he).mpr ⟨((mem_blockCommutant_iff he).mp hT).1,
    fun i j => ((mem_blockCommutant_iff he).mp hT).2 i j rfl⟩

/-- The diagonal units commute with the block commutant. -/
theorem unit_mem_commutant_blockCommutant (he : IsMatrixUnits e) (k : ι) :
    e k k ∈ (blockCommutant M e c).commutant := by
  rw [VonNeumannAlgebra.mem_commutant_iff]
  intro g hg
  exact (((mem_blockCommutant_iff he).mp hg).2 k k rfl).symm

/-- A trace takes the value `(card ι)⁻¹` at every diagonal unit. -/
theorem IsMatrixUnits.trace_unit (he : IsMatrixUnits e) (hM : ∀ i j, e i j ∈ M)
    {τ : (K →L[ℂ] K) → ℂ} (hτ : M.IsTrace τ) (k : ι) :
    τ (e k k) = (Fintype.card ι : ℂ)⁻¹ := by
  have h1 : ∀ l, τ (e l l) = τ (e k k) := by
    intro l
    rw [← he.mul_same l k l, hτ.mul_comm (hM l k) (hM k l), he.mul_same]
  have h2 : ∑ l, τ (e l l) = 1 := by
    rw [← hτ.map_sum Finset.univ _ (fun l _ => hM l l), he.2.1, hτ.map_one]
  rw [Finset.sum_congr rfl (fun l _ => h1 l), Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul] at h2
  have h3 : (Fintype.card ι : ℂ) ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at h2
    exact zero_ne_one h2
  exact eq_inv_of_mul_eq_one_right h2

/-- The trace-preserving conditional expectation onto the block commutant, at `e j i * x`: the
average of the `e k i * x * e j k` over the indices `k` in the block of `j`. -/
theorem traceExpectation_blockCommutant_unit_mul [DecidableEq κ] (he : IsMatrixUnits e)
    (hM : ∀ i j, e i j ∈ M) {τ : (K →L[ℂ] K) → ℂ} (hτ : M.IsTrace τ) (c : ι → κ) (i j : ι)
    {x : K →L[ℂ] K} (hx : x ∈ M) :
    traceExpectation (blockCommutant M e c) τ (e j i * x) =
      (blockSize c j : ℂ)⁻¹ •
        ∑ k ∈ Finset.univ.filter (fun k => c k = c j), e k i * x * e j k := by
  have hm : (blockSize c j : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (blockSize_pos c j).ne'
  have hterm : ∀ k, e k i * x * e j k ∈ M := fun k => mul_mem (mul_mem (hM k i) hx) (hM j k)
  refine hτ.traceExpectation_eq (blockCommutant_le he) (mul_mem (hM j i) hx) ?_ ?_
  · rw [mem_blockCommutant_iff he]
    refine ⟨M.smul_mem _ (sum_mem fun k _ => hterm k), fun a b hab => ?_⟩
    rw [mul_smul_comm, smul_mul_assoc, Finset.mul_sum, Finset.sum_mul]
    congr 1
    have h1 : ∀ k ∈ Finset.univ.filter (fun k => c k = c j), e a b * (e k i * x * e j k)
        = if b = k then e a i * x * e j b else 0 := by
      intro k _
      by_cases hk : b = k
      · subst hk
        rw [if_pos rfl, ← mul_assoc, ← mul_assoc, he.mul_same]
      · rw [if_neg hk, ← mul_assoc, ← mul_assoc, he.mul_of_ne a hk, zero_mul, zero_mul]
    have h2 : ∀ k ∈ Finset.univ.filter (fun k => c k = c j), e k i * x * e j k * e a b
        = if a = k then e a i * x * e j b else 0 := by
      intro k _
      by_cases hk : a = k
      · subst hk
        rw [if_pos rfl, mul_assoc, he.mul_same]
      · rw [if_neg hk, mul_assoc, he.mul_of_ne j (Ne.symm hk), mul_zero]
    rw [Finset.sum_congr rfl h1, Finset.sum_congr rfl h2, Finset.sum_ite_eq, Finset.sum_ite_eq]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hab]
  · intro a ha
    have haM : a ∈ M := blockCommutant_le he ha
    have hcomm := ((mem_blockCommutant_iff he).mp ha).2
    rw [smul_mul_assoc, hτ.map_smul _ (mul_mem (sum_mem fun k _ => hterm k) haM), Finset.sum_mul,
      hτ.map_sum _ _ (fun k _ => mul_mem (hterm k) haM)]
    have h1 : ∀ k ∈ Finset.univ.filter (fun k => c k = c j),
        τ (e k i * x * e j k * a) = τ (e j i * x * a) := by
      intro k hk
      have hkj : c j = c k := ((Finset.mem_filter.mp hk).2).symm
      calc τ (e k i * x * e j k * a) = τ (e k i * (x * a * e j k)) := by
            rw [mul_assoc (e k i * x), hcomm j k hkj]
            simp only [mul_assoc]
        _ = τ (x * a * e j k * e k i) :=
            hτ.mul_comm (hM k i) (mul_mem (mul_mem hx haM) (hM j k))
        _ = τ (x * a * e j i) := by rw [mul_assoc (x * a), he.mul_same]
        _ = τ (e j i * (x * a)) := hτ.mul_comm (mul_mem hx haM) (hM j i)
        _ = τ (e j i * x * a) := by rw [mul_assoc]
    rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul]
    show (blockSize c j : ℂ)⁻¹ * ((blockSize c j : ℂ) * τ (e j i * x * a)) = _
    rw [← mul_assoc, inv_mul_cancel₀ hm, one_mul]

/-- The star of a rescaled matrix unit. -/
theorem star_blockUnits [DecidableEq κ] (he : IsMatrixUnits e) (c : ι → κ) (p : ι × ι) :
    star (blockUnits e c p) = ((Real.sqrt (blockSize c p.2) : ℝ) : ℂ) • e p.2 p.1 := by
  unfold blockUnits
  rw [star_smul, he.2.2, Complex.star_def, Complex.conj_ofReal]

/-- The rescaled matrix units form a Pimsner–Popa basis of `M` over the block commutant, for the
trace-preserving conditional expectation. -/
theorem isQuasiBasis_blockUnits [DecidableEq κ] (he : IsMatrixUnits e)
    (hM : ∀ i j, e i j ∈ M) {τ : (K →L[ℂ] K) → ℂ} (hτ : M.IsTrace τ) (c : ι → κ) :
    Subfactor.IsQuasiBasis M (traceExpectation (blockCommutant M e c) τ)
      (blockUnits e c) := by
  have hE := hτ.isExpectation_traceExpectation (blockCommutant_le (c := c) he)
  refine ⟨fun p => M.smul_mem _ (hM _ _), fun x hx => ?_⟩
  have hterm : ∀ p : ι × ι, blockUnits e c p *
      traceExpectation (blockCommutant M e c) τ (star (blockUnits e c p) * x)
        = e p.1 p.1 * x * e p.2 p.2 := by
    rintro ⟨i, j⟩
    have hm : (0 : ℝ) ≤ (blockSize c j : ℝ) := Nat.cast_nonneg _
    have hm' : (blockSize c j : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (blockSize_pos c j).ne'
    rw [star_blockUnits he, smul_mul_assoc, hE.map_smul _ (mul_mem (hM j i) hx),
      traceExpectation_blockCommutant_unit_mul he hM hτ c i j hx]
    show ((Real.sqrt (blockSize c j) : ℝ) : ℂ) • e i j *
      ((Real.sqrt (blockSize c j) : ℝ) : ℂ) • (blockSize c j : ℂ)⁻¹ •
        ∑ k ∈ Finset.univ.filter (fun k => c k = c j), e k i * x * e j k = e i i * x * e j j
    rw [smul_mul_assoc, mul_smul_comm, mul_smul_comm, smul_smul, smul_smul, Finset.mul_sum]
    have h1 : ∀ k ∈ Finset.univ.filter (fun k => c k = c j), e i j * (e k i * x * e j k)
        = if j = k then e i i * x * e j j else 0 := by
      intro k _
      by_cases hk : j = k
      · subst hk
        rw [if_pos rfl, ← mul_assoc, ← mul_assoc, he.mul_same]
      · rw [if_neg hk, ← mul_assoc, ← mul_assoc, he.mul_of_ne i hk, zero_mul, zero_mul]
    rw [Finset.sum_congr rfl h1, Finset.sum_ite_eq, if_pos (by simp)]
    have h2 : ((Real.sqrt (blockSize c j) : ℝ) : ℂ) * (((Real.sqrt (blockSize c j) : ℝ) : ℂ) *
        (blockSize c j : ℂ)⁻¹) = 1 := by
      rw [← mul_assoc, ← Complex.ofReal_mul, Real.mul_self_sqrt hm, Complex.ofReal_natCast,
        mul_inv_cancel₀ hm']
    rw [mul_assoc, h2, one_smul]
  rw [Finset.sum_congr rfl (fun p _ => hterm p), Fintype.sum_prod_type]
  simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
  rw [he.2.1, one_mul, mul_one]

/-- The sum `∑ b * x * star b` over the rescaled matrix units. -/
theorem sum_blockUnits_mul_mul_star [DecidableEq κ] (he : IsMatrixUnits e) (c : ι → κ)
    (x : K →L[ℂ] K) :
    ∑ p, blockUnits e c p * x * star (blockUnits e c p)
      = ∑ j, (blockSize c j : ℂ) • ∑ i, e i j * x * e j i := by
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [star_blockUnits he]
  show ((Real.sqrt (blockSize c j) : ℝ) : ℂ) • e i j * x
    * (((Real.sqrt (blockSize c j) : ℝ) : ℂ) • e j i) = _
  rw [smul_mul_assoc, smul_mul_assoc, mul_smul_comm, smul_smul, ← Complex.ofReal_mul,
    Real.mul_self_sqrt (Nat.cast_nonneg _), Complex.ofReal_natCast]

/-- The sum `∑ b * star b` over the rescaled matrix units is the sum of the block sizes. -/
theorem sum_blockUnits_mul_star [DecidableEq κ] (he : IsMatrixUnits e) (c : ι → κ) :
    ∑ p, blockUnits e c p * star (blockUnits e c p)
      = ((∑ j, blockSize c j : ℕ) : ℂ) • (1 : K →L[ℂ] K) := by
  have h := sum_blockUnits_mul_mul_star he c (1 : K →L[ℂ] K)
  simp only [mul_one] at h
  rw [h]
  have h1 : ∀ j, ∑ i, e i j * e j i = (1 : K →L[ℂ] K) := fun j => by
    rw [Finset.sum_congr rfl (fun i _ => he.mul_same i j i), he.2.1]
  simp_rw [h1]
  rw [← Finset.sum_smul]
  push_cast
  rfl

/-- The sum `∑ b * e k k * star b` over the rescaled matrix units is the size of the block
of `k`. -/
theorem sum_blockUnits_mul_unit_mul_star [DecidableEq κ] (he : IsMatrixUnits e) (c : ι → κ)
    (k : ι) :
    ∑ p, blockUnits e c p * e k k * star (blockUnits e c p)
      = (blockSize c k : ℂ) • (1 : K →L[ℂ] K) := by
  rw [sum_blockUnits_mul_mul_star he c]
  have h1 : ∀ j, ∑ i, e i j * e k k * e j i = if j = k then (1 : K →L[ℂ] K) else 0 := by
    intro j
    by_cases hj : j = k
    · subst hj
      rw [if_pos rfl, Finset.sum_congr rfl (fun i _ => by rw [he.mul_same, he.mul_same]),
        he.2.1]
    · rw [if_neg hj]
      exact Finset.sum_eq_zero fun i _ => by rw [he.mul_of_ne i hj, zero_mul]
  simp_rw [h1]
  simp

/-- If the commutant of the units in `M` is a factor and `x` in `M` commutes with it, then
`∑ i j, e i j * x * e j i` is the scalar `card ι * τ x`. -/
theorem sum_unit_mul_mul_unit (he : IsMatrixUnits e) (hM : ∀ i j, e i j ∈ M)
    (hN : (unitsCommutant M e).IsFactorB) {τ : (K →L[ℂ] K) → ℂ} (hτ : M.IsTrace τ)
    {x : K →L[ℂ] K} (hx : x ∈ M) (hxN : x ∈ (unitsCommutant M e).commutant) :
    ∑ j, ∑ i, e i j * x * e j i = ((Fintype.card ι : ℂ) * τ x) • (1 : K →L[ℂ] K) := by
  have hterm : ∀ i j, e i j * x * e j i ∈ M := fun i j => mul_mem (mul_mem (hM i j) hx) (hM j i)
  have hy : ∑ j, ∑ i, e i j * x * e j i ∈ unitsCommutant M e :=
    sum_mem fun j _ => coeff_mem he hM j j hx
  have hy' : ∑ j, ∑ i, e i j * x * e j i ∈ (unitsCommutant M e).commutant := by
    rw [VonNeumannAlgebra.mem_commutant_iff]
    intro g hg
    have hge := ((mem_unitsCommutant_iff he).mp hg).2
    have hgx : g * x = x * g := VonNeumannAlgebra.mem_commutant_iff.mp hxN g hg
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← mul_assoc, ← mul_assoc, ← hge i j, mul_assoc (e i j), hgx,
      mul_assoc (e i j * x) (e j i) g, hge j i]
    simp only [mul_assoc]
  obtain ⟨a, ha⟩ := hN _ hy hy'
  have h1 : τ (∑ j, ∑ i, e i j * x * e j i) = (Fintype.card ι : ℂ) * τ x := by
    rw [hτ.map_sum _ _ (fun j _ => sum_mem fun i _ => hterm i j)]
    have h2 : ∀ j, τ (∑ i, e i j * x * e j i) = (Fintype.card ι : ℂ) * τ (x * e j j) := by
      intro j
      rw [hτ.map_sum _ _ (fun i _ => hterm i j)]
      have h3 : ∀ i, τ (e i j * x * e j i) = τ (x * e j j) := by
        intro i
        rw [mul_assoc, hτ.mul_comm (hM i j) (mul_mem hx (hM j i)), mul_assoc, he.mul_same]
      rw [Finset.sum_congr rfl (fun i _ => h3 i), Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul]
    rw [Finset.sum_congr rfl (fun j _ => h2 j), ← Finset.mul_sum,
      ← hτ.map_sum _ _ (fun j _ => mul_mem hx (hM j j)), ← Finset.mul_sum, he.2.1, mul_one]
  rw [ha, hτ.map_smul _ (one_mem M), hτ.map_one, mul_one] at h1
  rw [ha, h1]

end Block

end MatrixAmplification
