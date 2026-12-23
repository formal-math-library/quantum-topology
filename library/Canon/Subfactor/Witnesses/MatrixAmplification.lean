import Canon.Lemmas.Subfactor.TraceBasic
import Canon.Lemmas.VonNeumann.Basic
import Canon.Subfactor.Witnesses.GroupVonNeumann
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Matrix amplifications: subfactors of index `n ^ 2`

For a von Neumann algebra `M₀` on `H` and a finite index type `ι`, the `ι × ι` matrices over `M₀`
act on the Hilbert sum of `ι` copies of `H` and contain `M₀` as the diagonal operators. This file
shows that this inclusion has Jones index `(card ι) ^ 2`, and that both algebras are factors of
type II₁ when `M₀` is.

* Abstract part: a system of matrix units `e` in a von Neumann algebra `M` (`IsMatrixUnits`), its
  relative commutant `unitsCommutant M e`, the coefficient maps `coeff e i j`, the dual basis
  formed by the units (`isDualBasis_units`), the index (`jonesIndex_unitsCommutant`) and the
  passage of the type II₁ property from the relative commutant to `M`
  (`isIIOneFactor_of_unitsCommutant`).
* Corner part: an isometry family `v i : H → K` (`IsIsometryFamily`) gives matrix units
  `unit v i j`, the algebra `matrices v M₀` of operators with entries in `M₀`, and its diagonal
  subalgebra `diagonal v M₀`, a copy of `M₀`.
* Concrete part: the Hilbert sum `PiLp 2 (fun _ : ι => H)` with its summand embeddings, the
  algebras `diagonalAlgebra ι M₀ ≤ matrixAlgebra ι M₀`, and
  `jonesIndex_diagonalAlgebra_matrixAlgebra`, `exists_subfactor_jonesIndex_eq_sq`,
  `exists_isIIOneFactor_jonesIndex_eq_sq`.
-/

open scoped InnerProductSpace ComplexConjugate ENNReal ComplexOrder

namespace MatrixAmplification

section Abstract

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A system of matrix units in the bounded operators on `K`: operators `e i j` with
`e i j * e k l = e i l` if `j = k` and `0` otherwise, `∑ i, e i i = 1` and `(e i j)⋆ = e j i`. -/
def IsMatrixUnits (e : ι → ι → K →L[ℂ] K) : Prop :=
  (∀ i j k l, e i j * e k l = if j = k then e i l else 0) ∧ (∑ i, e i i = 1) ∧
    ∀ i j, star (e i j) = e j i

/-- The `(i, j)` coefficient of an operator `T` with respect to a system of matrix units, as an
operator commuting with the units: `∑ k, e k i * T * e j k`. -/
def coeff (e : ι → ι → K →L[ℂ] K) (i j : ι) (T : K →L[ℂ] K) : K →L[ℂ] K :=
  ∑ k, e k i * T * e j k

variable {e : ι → ι → K →L[ℂ] K}

/-- Product of two matrix units with matching inner indices. -/
theorem IsMatrixUnits.mul_same (he : IsMatrixUnits e) (i j l : ι) : e i j * e j l = e i l := by
  rw [he.1 i j j l, if_pos rfl]

/-- Product of two matrix units with different inner indices. -/
theorem IsMatrixUnits.mul_of_ne (he : IsMatrixUnits e) (i : ι) {j k : ι} (h : j ≠ k) (l : ι) :
    e i j * e k l = 0 := by
  rw [he.1 i j k l, if_neg h]

/-- The coefficients of an operator commute with the matrix units. -/
theorem coeff_comm (he : IsMatrixUnits e) (a b i j : ι) (T : K →L[ℂ] K) :
    e a b * coeff e i j T = coeff e i j T * e a b := by
  unfold coeff
  rw [Finset.mul_sum, Finset.sum_mul]
  have h1 : ∀ k ∈ Finset.univ, e a b * (e k i * T * e j k)
      = if k = b then e a i * T * e j b else 0 := by
    intro k _
    by_cases hk : k = b
    · subst hk
      rw [if_pos rfl, ← mul_assoc, ← mul_assoc, he.mul_same]
    · rw [if_neg hk, ← mul_assoc, ← mul_assoc, he.mul_of_ne a (Ne.symm hk), zero_mul, zero_mul]
  have h2 : ∀ k ∈ Finset.univ, e k i * T * e j k * e a b
      = if k = a then e a i * T * e j b else 0 := by
    intro k _
    by_cases hk : k = a
    · subst hk
      rw [if_pos rfl, mul_assoc, he.mul_same]
    · rw [if_neg hk, mul_assoc, he.mul_of_ne j hk, mul_zero]
  rw [Finset.sum_congr rfl h1, Finset.sum_congr rfl h2, Finset.sum_ite_eq', Finset.sum_ite_eq']
  simp

/-- An operator is recovered from its coefficients: `T = ∑ i j, coeff e i j T * e i j`. -/
theorem sum_coeff_mul (he : IsMatrixUnits e) (T : K →L[ℂ] K) :
    ∑ i, ∑ j, coeff e i j T * e i j = T := by
  have h1 : ∀ i j, coeff e i j T * e i j = e i i * T * e j j := by
    intro i j
    unfold coeff
    rw [Finset.sum_mul]
    have h2 : ∀ k ∈ Finset.univ, e k i * T * e j k * e i j
        = if k = i then e i i * T * e j j else 0 := by
      intro k _
      by_cases hk : k = i
      · subst hk
        rw [if_pos rfl, mul_assoc, he.mul_same]
      · rw [if_neg hk, mul_assoc, he.mul_of_ne j hk, mul_zero]
    rw [Finset.sum_congr rfl h2, Finset.sum_ite_eq']
    simp
  simp_rw [h1]
  simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
  rw [he.2.1, one_mul, mul_one]

/-- The coefficients of a matrix unit. -/
theorem coeff_unit (he : IsMatrixUnits e) (i j : ι) : coeff e i j (e i j) = 1 := by
  unfold coeff
  have h1 : ∀ k ∈ Finset.univ, e k i * e i j * e j k = e k k := by
    intro k _
    rw [he.mul_same, he.mul_same]
  rw [Finset.sum_congr rfl h1, he.2.1]

omit [CompleteSpace K] [DecidableEq ι] in
/-- Coefficients are additive. -/
theorem coeff_add (i j : ι) (S T : K →L[ℂ] K) :
    coeff e i j (S + T) = coeff e i j S + coeff e i j T := by
  unfold coeff
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [mul_add, add_mul]

omit [CompleteSpace K] [DecidableEq ι] in
/-- Coefficients are homogeneous. -/
theorem coeff_smul (i j : ι) (c : ℂ) (T : K →L[ℂ] K) :
    coeff e i j (c • T) = c • coeff e i j T := by
  unfold coeff
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [mul_smul_comm, smul_mul_assoc]

omit [CompleteSpace K] [DecidableEq ι] in
/-- Coefficients are linear over operators commuting with the units. -/
theorem coeff_mul_left {a : K →L[ℂ] K} (ha : ∀ i j, e i j * a = a * e i j) (i j : ι)
    (T : K →L[ℂ] K) : coeff e i j (a * T) = a * coeff e i j T := by
  unfold coeff
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [← mul_assoc, ← mul_assoc, ← mul_assoc, ha k i]

/-- Coefficients of a product: the matrix product formula. -/
theorem coeff_mul (he : IsMatrixUnits e) (i l : ι) (S T : K →L[ℂ] K) :
    coeff e i l (S * T) = ∑ j, coeff e i j S * coeff e j l T := by
  have h1 : ∀ j, coeff e i j S * coeff e j l T = ∑ k, e k i * S * e j j * T * e l k := by
    intro j
    unfold coeff
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [Finset.mul_sum]
    have h2 : ∀ m ∈ Finset.univ, e k i * S * e j k * (e m j * T * e l m)
        = if m = k then e k i * S * e j j * T * e l k else 0 := by
      intro m _
      by_cases hm : m = k
      · rw [hm, if_pos rfl]
        have : e k i * S * e j k * (e k j * T * e l k)
            = e k i * S * (e j k * e k j) * T * e l k := by
          simp only [mul_assoc]
        rw [this, he.mul_same]
      · rw [if_neg hm]
        have : e k i * S * e j k * (e m j * T * e l m)
            = e k i * S * (e j k * e m j) * T * e l m := by
          simp only [mul_assoc]
        rw [this, he.mul_of_ne j (Ne.symm hm), mul_zero, zero_mul, zero_mul]
    rw [Finset.sum_congr rfl h2, Finset.sum_ite_eq']
    simp
  simp_rw [h1]
  rw [Finset.sum_comm]
  unfold coeff
  refine Finset.sum_congr rfl (fun k _ => ?_)
  have h3 : ∀ j ∈ Finset.univ, e k i * S * e j j * T * e l k
      = e k i * S * (e j j) * (T * e l k) := by
    intro j _
    simp only [mul_assoc]
  rw [Finset.sum_congr rfl h3, ← Finset.sum_mul, ← Finset.mul_sum, he.2.1, mul_one]
  simp only [mul_assoc]

/-- Coefficients of the adjoint. -/
theorem coeff_star (he : IsMatrixUnits e) (i j : ι) (T : K →L[ℂ] K) :
    coeff e i j (star T) = star (coeff e j i T) := by
  unfold coeff
  rw [star_sum]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [star_mul, star_mul, he.2.2, he.2.2, mul_assoc]


omit [CompleteSpace K] in
/-- Merging finitely many vector-sum functionals into a single one: for a square-summable
sequence `ξ` and a finite nonempty family of operators `a k`, the functional
`T ↦ ∑ k, ∑' m, ⟪a k (ξ m), T (a k (ξ m))⟫` is again given by one square-summable sequence. -/
theorem exists_vectors_of_finite_family {κ : Type*} [Fintype κ] [Nonempty κ]
    (a : κ → K →L[ℂ] K) {ξ : ℕ → K} (hξ : Summable (fun m => ‖ξ m‖ ^ 2)) :
    ∃ ξ' : ℕ → K, Summable (fun m => ‖ξ' m‖ ^ 2) ∧
      ∀ T : K →L[ℂ] K, ∑' m, inner ℂ (ξ' m) (T (ξ' m))
        = ∑ k, ∑' m, inner ℂ (a k (ξ m)) (T (a k (ξ m))) := by
  obtain ⟨φ⟩ : Nonempty (ℕ ≃ κ × ℕ) := nonempty_equiv_of_countable
  have hg : Summable (fun p : κ × ℕ => ‖a p.1 (ξ p.2)‖ ^ 2) := by
    rw [summable_prod_of_nonneg (fun p => sq_nonneg _)]
    refine ⟨fun k => ?_, Summable.of_finite⟩
    refine Summable.of_nonneg_of_le (fun m => sq_nonneg _) (fun m => ?_)
      (hξ.mul_left (‖a k‖ ^ 2))
    calc ‖a k (ξ m)‖ ^ 2 ≤ (‖a k‖ * ‖ξ m‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) ((a k).le_opNorm _) 2
      _ = ‖a k‖ ^ 2 * ‖ξ m‖ ^ 2 := mul_pow _ _ _
  refine ⟨fun m => a (φ m).1 (ξ (φ m).2), (Equiv.summable_iff φ).mpr hg, fun T => ?_⟩
  have hF : Summable (fun p : κ × ℕ => inner ℂ (a p.1 (ξ p.2)) (T (a p.1 (ξ p.2)))) := by
    refine Summable.of_norm_bounded (hg.mul_left ‖T‖) (fun p => ?_)
    calc ‖inner ℂ (a p.1 (ξ p.2)) (T (a p.1 (ξ p.2)))‖
        ≤ ‖a p.1 (ξ p.2)‖ * ‖T (a p.1 (ξ p.2))‖ := norm_inner_le_norm _ _
      _ ≤ ‖a p.1 (ξ p.2)‖ * (‖T‖ * ‖a p.1 (ξ p.2)‖) := by gcongr; exact T.le_opNorm _
      _ = ‖T‖ * ‖a p.1 (ξ p.2)‖ ^ 2 := by ring
  calc ∑' m, inner ℂ (a (φ m).1 (ξ (φ m).2)) (T (a (φ m).1 (ξ (φ m).2)))
      = ∑' p : κ × ℕ, inner ℂ (a p.1 (ξ p.2)) (T (a p.1 (ξ p.2))) :=
        Equiv.tsum_eq φ (fun p : κ × ℕ => inner ℂ (a p.1 (ξ p.2)) (T (a p.1 (ξ p.2))))
    _ = ∑' k, ∑' m, inner ℂ (a k (ξ m)) (T (a k (ξ m))) :=
        hF.tsum_prod' (fun k => hF.prod_factor k)
    _ = ∑ k, ∑' m, inner ℂ (a k (ξ m)) (T (a k (ξ m))) := tsum_fintype _

/-- The operators of a von Neumann algebra `M` that commute with a system of matrix units, as a
von Neumann algebra: the commutant of the commutant of `M` together with the units. -/
noncomputable def unitsCommutant (M : VonNeumannAlgebra K) (e : ι → ι → K →L[ℂ] K) :
    VonNeumannAlgebra K where
  toStarSubalgebra := StarSubalgebra.centralizer ℂ
    ((M.commutant : Set (K →L[ℂ] K)) ∪ Set.range (fun p : ι × ι => e p.1 p.2))
  centralizer_centralizer' := Set.centralizer_centralizer_centralizer _

variable {M : VonNeumannAlgebra K}

/-- Membership in the relative commutant of a system of matrix units. -/
theorem mem_unitsCommutant_iff (he : IsMatrixUnits e) {T : K →L[ℂ] K} :
    T ∈ unitsCommutant M e ↔ T ∈ M ∧ ∀ i j, e i j * T = T * e i j := by
  show T ∈ StarSubalgebra.centralizer ℂ
    ((M.commutant : Set (K →L[ℂ] K)) ∪ Set.range (fun p : ι × ι => e p.1 p.2)) ↔ _
  rw [StarSubalgebra.mem_centralizer_iff]
  constructor
  · intro h
    refine ⟨?_, fun i j => (h (e i j) (Or.inr ⟨(i, j), rfl⟩)).1⟩
    rw [← M.commutant_commutant, VonNeumannAlgebra.mem_commutant_iff]
    intro g hg
    exact (h g (Or.inl hg)).1
  · rintro ⟨hT, hcomm⟩ g (hg | ⟨⟨i, j⟩, rfl⟩)
    · have h1 := VonNeumannAlgebra.mem_commutant_iff.mp hg T hT
      have h2 := VonNeumannAlgebra.mem_commutant_iff.mp (star_mem hg) T hT
      exact ⟨h1.symm, h2.symm⟩
    · refine ⟨hcomm i j, ?_⟩
      show star (e i j) * T = T * star (e i j)
      rw [he.2.2]
      exact hcomm j i

/-- The relative commutant of the units is contained in the algebra. -/
theorem unitsCommutant_le (he : IsMatrixUnits e) : unitsCommutant M e ≤ M :=
  fun _ hT => ((mem_unitsCommutant_iff he).mp hT).1

/-- The coefficients of an element of `M` lie in the relative commutant of the units. -/
theorem coeff_mem (he : IsMatrixUnits e) (hM : ∀ i j, e i j ∈ M) (i j : ι) {T : K →L[ℂ] K}
    (hT : T ∈ M) : coeff e i j T ∈ unitsCommutant M e := by
  rw [mem_unitsCommutant_iff he]
  refine ⟨?_, fun a b => coeff_comm he a b i j T⟩
  unfold coeff
  exact sum_mem (fun k _ => mul_mem (mul_mem (hM k i) hT) (hM j k))

/-- If the relative commutant of a system of matrix units in `M` is a factor, so is `M`. -/
theorem isFactor_of_unitsCommutant (he : IsMatrixUnits e) (hM : ∀ i j, e i j ∈ M)
    (hN : (unitsCommutant M e).IsFactorB) : M.IsFactorB := by
  intro z hz hz'
  have hcomm := VonNeumannAlgebra.mem_commutant_iff.mp hz'
  refine hN z ((mem_unitsCommutant_iff he).mpr ⟨hz, fun i j => hcomm _ (hM i j)⟩) ?_
  rw [VonNeumannAlgebra.mem_commutant_iff]
  intro g hg
  exact hcomm g (unitsCommutant_le he hg)

/-- An algebra containing an infinite-dimensional subalgebra is infinite-dimensional. -/
theorem not_finiteDimensional_of_le {N : VonNeumannAlgebra K} (hNM : N ≤ M)
    (hN : ¬ FiniteDimensional ℂ N.toStarSubalgebra) :
    ¬ FiniteDimensional ℂ M.toStarSubalgebra := by
  intro hfin
  apply hN
  let incl : N.toStarSubalgebra →ₗ[ℂ] M.toStarSubalgebra :=
    { toFun := fun x => ⟨x.1, hNM x.2⟩
      map_add' := fun x y => rfl
      map_smul' := fun c x => rfl }
  refine FiniteDimensional.of_injective incl ?_
  intro x y hxy
  exact Subtype.ext (congrArg (fun z : M.toStarSubalgebra => (z : K →L[ℂ] K)) hxy)


/-- The trace of `M` obtained from a trace `τ` of the relative commutant of a system of matrix
units: the normalised sum of the values of `τ` at the diagonal coefficients. -/
noncomputable def ampTrace (e : ι → ι → K →L[ℂ] K) (τ : (K →L[ℂ] K) → ℂ)
    (T : K →L[ℂ] K) : ℂ :=
  (Fintype.card ι : ℂ)⁻¹ * ∑ i, τ (coeff e i i T)

/-- The diagonal coefficients of the identity are the identity. -/
theorem coeff_one (he : IsMatrixUnits e) (i : ι) : coeff e i i (1 : K →L[ℂ] K) = 1 := by
  unfold coeff
  have h1 : ∀ k ∈ Finset.univ, e k i * 1 * e i k = e k k := by
    intro k _
    rw [mul_one, he.mul_same]
  rw [Finset.sum_congr rfl h1, he.2.1]

/-- A system of matrix units in an algebra whose relative commutant has a trace is indexed by a
nonempty type. -/
theorem nonempty_of_isTrace (he : IsMatrixUnits e) {τ : (K →L[ℂ] K) → ℂ}
    (hτ : (unitsCommutant M e).IsTrace τ) : Nonempty ι := by
  by_contra hι
  rw [not_nonempty_iff] at hι
  have h1 : (1 : K →L[ℂ] K) = 0 := by
    rw [← he.2.1]
    exact Finset.sum_of_isEmpty _
  have h2 := hτ.map_one
  rw [h1, hτ.map_zero] at h2
  exact zero_ne_one h2

/-- **The trace of a matrix amplification.** If `M` contains a system of matrix units and `τ` is
a trace of the relative commutant of the units, then `ampTrace e τ` is a trace of `M`. -/
theorem isTrace_ampTrace (he : IsMatrixUnits e) (hM : ∀ i j, e i j ∈ M)
    {τ : (K →L[ℂ] K) → ℂ} (hτ : (unitsCommutant M e).IsTrace τ) :
    M.IsTrace (ampTrace e τ) := by
  have hι : Nonempty ι := nonempty_of_isTrace he hτ
  have hn : (Fintype.card ι : ℂ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  have hn' : (0 : ℝ) < (Fintype.card ι : ℝ) := by
    exact_mod_cast Fintype.card_pos
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- normality
    obtain ⟨⟨ξ, hξ, hτξ⟩, -⟩ := hτ
    obtain ⟨ξ', hξ', hsum⟩ := exists_vectors_of_finite_family
      (fun p : ι × ι => ((Real.sqrt (Fintype.card ι) : ℝ) : ℂ)⁻¹ • e p.1 p.2) hξ
    refine ⟨ξ', hξ', fun T hT => ?_⟩
    rw [hsum T, Fintype.sum_prod_type]
    unfold ampTrace
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [hτξ _ (coeff_mem he hM i i hT)]
    have h1 : ∀ m, inner ℂ (ξ m) (coeff e i i T (ξ m))
        = ∑ k, inner ℂ (ξ m) ((e k i * T * e i k) (ξ m)) := by
      intro m
      unfold coeff
      rw [sum_apply, inner_sum]
    simp_rw [h1]
    rw [Summable.tsum_finsetSum
      (fun k _ => VonNeumannAlgebra.summable_inner_self_apply hξ (e k i * T * e i k)),
      Finset.mul_sum]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [← tsum_mul_left]
    refine tsum_congr (fun m => ?_)
    have h2 : inner ℂ (ξ m) ((e k i * T * e i k) (ξ m))
        = inner ℂ (e i k (ξ m)) (T (e i k (ξ m))) := by
      have : (e k i * T * e i k) (ξ m) = e k i (T (e i k (ξ m))) := rfl
      rw [this, ← he.2.2 i k, ContinuousLinearMap.star_eq_adjoint,
        ContinuousLinearMap.adjoint_inner_right]
    rw [h2]
    show (Fintype.card ι : ℂ)⁻¹ * inner ℂ (e i k (ξ m)) (T (e i k (ξ m)))
      = inner ℂ ((((Real.sqrt (Fintype.card ι) : ℝ) : ℂ)⁻¹ • e i k) (ξ m))
        (T ((((Real.sqrt (Fintype.card ι) : ℝ) : ℂ)⁻¹ • e i k) (ξ m)))
    rw [smul_apply, map_smul, inner_smul_left, inner_smul_right, ← mul_assoc]
    congr 1
    rw [map_inv₀, Complex.conj_ofReal, ← mul_inv, ← Complex.ofReal_mul,
      Real.mul_self_sqrt hn'.le, Complex.ofReal_natCast]
  · -- normalisation
    unfold ampTrace
    simp_rw [coeff_one he, hτ.map_one]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, inv_mul_cancel₀ hn]
  · -- the value at a product does not depend on the order
    intro S hS T hT
    unfold ampTrace
    congr 1
    have h1 : ∀ (S T : K →L[ℂ] K), S ∈ M → T ∈ M →
        ∑ i, τ (coeff e i i (S * T)) = ∑ i, ∑ j, τ (coeff e i j S * coeff e j i T) := by
      intro S T hS hT
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [coeff_mul he, hτ.map_sum Finset.univ _
        (fun j _ => mul_mem (coeff_mem he hM i j hS) (coeff_mem he hM j i hT))]
    rw [h1 S T hS hT, h1 T S hT hS, Finset.sum_comm]
    refine Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun i _ => ?_))
    exact hτ.mul_comm (coeff_mem he hM i j hS) (coeff_mem he hM j i hT)
  · -- faithfulness
    intro T hT h0
    unfold ampTrace at h0
    have h1 : ∑ i, τ (coeff e i i (star T * T))
        = ∑ i, ∑ j, τ (star (coeff e j i T) * coeff e j i T) := by
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [coeff_mul he, hτ.map_sum Finset.univ _
        (fun j _ => mul_mem (coeff_mem he hM i j (star_mem hT)) (coeff_mem he hM j i hT))]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [coeff_star he]
    have hr0 : ∀ i j, 0 ≤ τ (star (coeff e j i T) * coeff e j i T) :=
      fun i j => hτ.star_mul_self_nonneg (coeff_mem he hM j i hT)
    have h3 : ∑ i, ∑ j, τ (star (coeff e j i T) * coeff e j i T) = 0 := by
      rw [← h1]
      rcases mul_eq_zero.mp h0 with h5 | h5
      · exact absurd (inv_eq_zero.mp h5) hn
      · exact h5
    have h5 : ∀ i j, τ (star (coeff e j i T) * coeff e j i T) = 0 := by
      intro i j
      have h6 := (Finset.sum_eq_zero_iff_of_nonneg
        (fun i _ => Finset.sum_nonneg (fun j _ => hr0 i j))).mp h3 i (Finset.mem_univ i)
      exact (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hr0 i j)).mp h6 j (Finset.mem_univ j)
    have h7 : ∀ i j, coeff e j i T = 0 :=
      fun i j => hτ.eq_zero_of_star_mul_self (coeff_mem he hM j i hT) (h5 i j)
    rw [← sum_coeff_mul he T]
    refine Finset.sum_eq_zero (fun i _ => Finset.sum_eq_zero (fun j _ => ?_))
    rw [h7 j i, zero_mul]

/-- **Matrix amplifications of factors of type II₁.** If `M` contains a system of matrix units
whose relative commutant in `M` is a factor of type II₁, then `M` is a factor of type II₁. -/
theorem isIIOneFactor_of_unitsCommutant (he : IsMatrixUnits e) (hM : ∀ i j, e i j ∈ M)
    (hN : (unitsCommutant M e).IsIIOneFactor) : M.IsIIOneFactor := by
  obtain ⟨hfac, hinf, τ, hτ⟩ := hN
  exact ⟨isFactor_of_unitsCommutant he hM hfac,
    not_finiteDimensional_of_le (unitsCommutant_le he) hinf,
    ampTrace e τ, isTrace_ampTrace he hM hτ⟩

/-- **The matrix units form a dual basis.** For a system of matrix units in `M`, the units
`e i j` together with the coefficient maps form a finite dual basis of `M` as a left module over
the relative commutant of the units. -/
theorem isDualBasis_units (he : IsMatrixUnits e) (hM : ∀ i j, e i j ∈ M) {m : ℕ}
    (φ : Fin m ≃ ι × ι) :
    VonNeumannAlgebra.IsDualBasis (unitsCommutant M e) M
      (fun k => e (φ k).1 (φ k).2) (fun k T => coeff e (φ k).1 (φ k).2 T) := by
  refine ⟨fun k => hM _ _, fun k T hT => coeff_mem he hM _ _ hT,
    fun k S _ T _ => coeff_add _ _ S T,
    fun k a ha T _ => coeff_mul_left ((mem_unitsCommutant_iff he).mp ha).2 _ _ T, fun T _ => ?_⟩
  rw [φ.sum_comp (fun p : ι × ι => coeff e p.1 p.2 T * e p.1 p.2), Fintype.sum_prod_type]
  exact sum_coeff_mul he T

/-- **The index of a matrix amplification.** If `M` contains a system of matrix units indexed by
`ι` whose relative commutant `N` in `M` has a trace, then `[M : N] = (card ι) ^ 2`. -/
theorem jonesIndex_unitsCommutant (he : IsMatrixUnits e) (hM : ∀ i j, e i j ∈ M)
    (hN : ∃ τ, (unitsCommutant M e).IsTrace τ) :
    VonNeumannAlgebra.jonesIndex (unitsCommutant M e) M = (Fintype.card ι : ℝ≥0∞) ^ 2 := by
  have h := VonNeumannAlgebra.jonesIndex_eq_of_isDualBasis (unitsCommutant_le he) hN
    (isDualBasis_units he hM (Fintype.equivFin (ι × ι)).symm) ((Fintype.card ι : ℝ) ^ 2) ?_
  · rw [h, ENNReal.ofReal_pow (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  · intro τ hτ
    simp_rw [coeff_unit he, hτ.map_one]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Fintype.card_prod]
    push_cast
    ring

end Abstract

section Corner

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A finite family of isometries `v i : H → K` whose ranges are pairwise orthogonal and add up
to `K`: `(v i)† ∘ v j` is the identity for `i = j` and zero otherwise, and
`∑ i, v i ∘ (v i)† = 1`. Such a family identifies `K` with the direct sum of copies of `H`
indexed by `ι`. -/
def IsIsometryFamily (v : ι → H →L[ℂ] K) : Prop :=
  (∀ i j, ContinuousLinearMap.adjoint (v i) ∘L v j = if i = j then 1 else 0) ∧
    ∑ i, v i ∘L ContinuousLinearMap.adjoint (v i) = 1

/-- The matrix unit `v i ∘ (v j)†` of an isometry family. -/
noncomputable def unit (v : ι → H →L[ℂ] K) (i j : ι) : K →L[ℂ] K :=
  v i ∘L ContinuousLinearMap.adjoint (v j)

/-- The diagonal operator `∑ i, v i ∘ x ∘ (v i)†` on `K`, all of whose diagonal entries are
`x`. -/
noncomputable def diag (v : ι → H →L[ℂ] K) (x : H →L[ℂ] H) : K →L[ℂ] K :=
  ∑ i, v i ∘L x ∘L ContinuousLinearMap.adjoint (v i)

/-- The `(i, j)` matrix entry `(v i)† ∘ T ∘ v j` of an operator `T` on `K`. -/
noncomputable def entry (v : ι → H →L[ℂ] K) (i j : ι) (T : K →L[ℂ] K) : H →L[ℂ] H :=
  ContinuousLinearMap.adjoint (v i) ∘L T ∘L v j

variable {v : ι → H →L[ℂ] K}

omit [Fintype ι] [DecidableEq ι] in
/-- Pointwise formula for a matrix entry. -/
theorem entry_apply (i j : ι) (T : K →L[ℂ] K) (ξ : H) :
    entry v i j T ξ = ContinuousLinearMap.adjoint (v i) (T (v j ξ)) :=
  rfl

/-- Pointwise form of the orthogonality relations of an isometry family. -/
theorem IsIsometryFamily.adjoint_apply (hv : IsIsometryFamily v) (i j : ι) (ξ : H) :
    ContinuousLinearMap.adjoint (v i) (v j ξ) = if i = j then ξ else 0 := by
  have h := congrArg (fun A : H →L[ℂ] H => A ξ) (hv.1 i j)
  by_cases hij : i = j
  · simpa [hij] using h
  · simpa [hij] using h

/-- Pointwise form of the completeness relation of an isometry family. -/
theorem IsIsometryFamily.sum_apply (hv : IsIsometryFamily v) (η : K) :
    ∑ i, v i (ContinuousLinearMap.adjoint (v i) η) = η := by
  have h := congrArg (fun A : K →L[ℂ] K => A η) hv.2
  simpa using h

/-- The diagonal operator acts on the range of `v j` through `x`. -/
theorem diag_apply (hv : IsIsometryFamily v) (x : H →L[ℂ] H) (j : ι) (ξ : H) :
    diag v x (v j ξ) = v j (x ξ) := by
  unfold diag
  simp only [sum_apply, ContinuousLinearMap.comp_apply, hv.adjoint_apply]
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hij
    simp [hij]
  · intro h
    exact absurd (Finset.mem_univ j) h

/-- Compressing a diagonal operator by `(v i)†`. -/
theorem adjoint_diag_apply (hv : IsIsometryFamily v) (x : H →L[ℂ] H) (i : ι) (η : K) :
    ContinuousLinearMap.adjoint (v i) (diag v x η)
      = x (ContinuousLinearMap.adjoint (v i) η) := by
  unfold diag
  simp only [sum_apply, ContinuousLinearMap.comp_apply, map_sum, hv.adjoint_apply]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    simp [Ne.symm hji]
  · intro h
    exact absurd (Finset.mem_univ i) h

/-- Two operators on `K` agreeing on the ranges of an isometry family are equal. -/
theorem IsIsometryFamily.ext (hv : IsIsometryFamily v) {S T : K →L[ℂ] K}
    (h : ∀ j ξ, S (v j ξ) = T (v j ξ)) : S = T := by
  ext η
  rw [← hv.sum_apply η, map_sum, map_sum]
  exact Finset.sum_congr rfl (fun j _ => h j _)

/-- An operator is determined on the range of `v j` by its matrix entries. -/
theorem IsIsometryFamily.apply_eq_sum_entry (hv : IsIsometryFamily v) (T : K →L[ℂ] K) (j : ι)
    (ξ : H) : T (v j ξ) = ∑ i, v i (entry v i j T ξ) :=
  (hv.sum_apply _).symm

/-- The diagonal embedding is multiplicative. -/
theorem diag_mul (hv : IsIsometryFamily v) (x y : H →L[ℂ] H) :
    diag v x * diag v y = diag v (x * y) := by
  refine hv.ext (fun j ξ => ?_)
  show diag v x (diag v y (v j ξ)) = diag v (x * y) (v j ξ)
  rw [diag_apply hv, diag_apply hv, diag_apply hv]
  rfl

/-- The diagonal embedding is unital. -/
theorem diag_one (hv : IsIsometryFamily v) : diag v (1 : H →L[ℂ] H) = 1 := by
  refine hv.ext (fun j ξ => ?_)
  rw [diag_apply hv]
  rfl

/-- The diagonal embedding is additive. -/
theorem diag_add (hv : IsIsometryFamily v) (x y : H →L[ℂ] H) :
    diag v (x + y) = diag v x + diag v y := by
  refine hv.ext (fun j ξ => ?_)
  rw [add_apply, diag_apply hv, diag_apply hv, diag_apply hv, add_apply, map_add]

/-- The diagonal embedding is homogeneous. -/
theorem diag_smul (hv : IsIsometryFamily v) (c : ℂ) (x : H →L[ℂ] H) :
    diag v (c • x) = c • diag v x := by
  refine hv.ext (fun j ξ => ?_)
  rw [smul_apply, diag_apply hv, diag_apply hv, smul_apply, map_smul]

omit [DecidableEq ι] in
/-- The diagonal embedding preserves adjoints. -/
theorem star_diag (x : H →L[ℂ] H) : star (diag v x) = diag v (star x) := by
  unfold diag
  rw [star_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_comp,
    ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint,
    ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.comp_assoc]

/-- The matrix entries of a diagonal operator. -/
theorem entry_diag (hv : IsIsometryFamily v) (i j : ι) (x : H →L[ℂ] H) :
    entry v i j (diag v x) = if i = j then x else 0 := by
  ext ξ
  show ContinuousLinearMap.adjoint (v i) (diag v x (v j ξ)) = _
  rw [diag_apply hv, hv.adjoint_apply]
  by_cases hij : i = j
  · simp [hij]
  · simp [hij]

/-- The action of a matrix unit on the range of `v k`. -/
theorem unit_apply (hv : IsIsometryFamily v) (i j k : ι) (ξ : H) :
    unit v i j (v k ξ) = if j = k then v i ξ else 0 := by
  show v i (ContinuousLinearMap.adjoint (v j) (v k ξ)) = _
  rw [hv.adjoint_apply]
  by_cases hjk : j = k
  · simp [hjk]
  · simp [hjk]

/-- The operators `v i ∘ (v j)†` of an isometry family form a system of matrix units. -/
theorem isMatrixUnits_unit (hv : IsIsometryFamily v) : IsMatrixUnits (unit v) := by
  refine ⟨fun i j k l => hv.ext (fun m ξ => ?_), hv.2, fun i j => ?_⟩
  · show unit v i j (unit v k l (v m ξ)) = _
    rw [unit_apply hv]
    by_cases hlm : l = m
    · by_cases hjk : j = k
      · simp [hlm, hjk, unit_apply hv]
      · simp [hlm, hjk, unit_apply hv]
    · by_cases hjk : j = k
      · simp [hlm, hjk, unit_apply hv]
      · simp [hlm, hjk]
  · unfold unit
    rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_comp,
      ContinuousLinearMap.adjoint_adjoint]

/-- The von Neumann algebra of all operators on `K` whose matrix entries with respect to an
isometry family lie in `M₀`; it is defined as the commutant of the diagonal operators with
entry in the commutant of `M₀`. -/
noncomputable def matrices (v : ι → H →L[ℂ] K) (M₀ : VonNeumannAlgebra H) :
    VonNeumannAlgebra K :=
  VonNeumannAlgebra.ofCommutant (diag v '' (M₀.commutant : Set (H →L[ℂ] H)))

variable {M₀ : VonNeumannAlgebra H}

/-- An operator belongs to `matrices v M₀` exactly when all its matrix entries lie in `M₀`. -/
theorem mem_matrices_iff (hv : IsIsometryFamily v) {T : K →L[ℂ] K} :
    T ∈ matrices v M₀ ↔ ∀ i j, entry v i j T ∈ M₀ := by
  unfold matrices
  rw [VonNeumannAlgebra.mem_ofCommutant_of_star_mem]
  · constructor
    · intro h i j
      rw [← M₀.commutant_commutant, VonNeumannAlgebra.mem_commutant_iff]
      intro y hy
      have hc := h (diag v y) ⟨y, hy, rfl⟩
      ext ξ
      have h1 : (diag v y * T) (v j ξ) = (T * diag v y) (v j ξ) := by rw [hc]
      rw [mul_apply_eq_comp, mul_apply_eq_comp, diag_apply hv] at h1
      have h2 := congrArg (ContinuousLinearMap.adjoint (v i)) h1
      rw [adjoint_diag_apply hv] at h2
      rw [mul_apply_eq_comp, mul_apply_eq_comp, entry_apply, entry_apply]
      exact h2
    · rintro h g ⟨y, hy, rfl⟩
      refine hv.ext (fun j ξ => ?_)
      rw [mul_apply_eq_comp, mul_apply_eq_comp, diag_apply hv, hv.apply_eq_sum_entry T j ξ,
        hv.apply_eq_sum_entry T j (y ξ), map_sum]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [diag_apply hv]
      have hcomm := VonNeumannAlgebra.mem_commutant_iff.mp hy _ (h i j)
      have h3 : (entry v i j T * y) ξ = (y * entry v i j T) ξ := by rw [hcomm]
      rw [mul_apply_eq_comp, mul_apply_eq_comp] at h3
      rw [h3]
  · rintro g ⟨y, hy, rfl⟩
    exact ⟨star y, star_mem hy, (star_diag y).symm⟩

/-- The matrix units belong to the matrices over any von Neumann algebra. -/
theorem unit_mem_matrices (hv : IsIsometryFamily v) (M₀ : VonNeumannAlgebra H) (i j : ι) :
    unit v i j ∈ matrices v M₀ := by
  rw [mem_matrices_iff hv]
  intro k l
  have h : entry v k l (unit v i j) = if k = i ∧ j = l then 1 else 0 := by
    ext ξ
    show ContinuousLinearMap.adjoint (v k) (unit v i j (v l ξ)) = _
    rw [unit_apply hv]
    by_cases hjl : j = l
    · by_cases hki : k = i
      · simp [hjl, hki, hv.adjoint_apply]
      · simp [hjl, hki, hv.adjoint_apply]
    · simp [hjl]
  rw [h]
  split_ifs
  · exact one_mem _
  · exact zero_mem _

/-- Diagonal operators with entry in `M₀` belong to the matrices over `M₀`. -/
theorem diag_mem_matrices (hv : IsIsometryFamily v) {x : H →L[ℂ] H} (hx : x ∈ M₀) :
    diag v x ∈ matrices v M₀ := by
  rw [mem_matrices_iff hv]
  intro i j
  rw [entry_diag hv]
  split_ifs
  · exact hx
  · exact zero_mem _

/-- The diagonal copy of `M₀` inside the matrices over `M₀`: the relative commutant of the matrix
units. -/
noncomputable def diagonal (v : ι → H →L[ℂ] K) (M₀ : VonNeumannAlgebra H) :
    VonNeumannAlgebra K :=
  unitsCommutant (matrices v M₀) (unit v)

/-- Diagonal operators commute with the matrix units. -/
theorem unit_mul_diag (hv : IsIsometryFamily v) (i j : ι) (x : H →L[ℂ] H) :
    unit v i j * diag v x = diag v x * unit v i j := by
  refine hv.ext (fun k ξ => ?_)
  show unit v i j (diag v x (v k ξ)) = diag v x (unit v i j (v k ξ))
  rw [diag_apply hv, unit_apply hv, unit_apply hv]
  by_cases hjk : j = k
  · simp [hjk, diag_apply hv]
  · simp [hjk]

/-- An operator commuting with the matrix units is the diagonal operator of any of its diagonal
entries. -/
theorem eq_diag_of_comm (hv : IsIsometryFamily v) (i₀ : ι) {T : K →L[ℂ] K}
    (hT : ∀ i j, unit v i j * T = T * unit v i j) : T = diag v (entry v i₀ i₀ T) := by
  refine hv.ext (fun j ξ => ?_)
  rw [diag_apply hv]
  have h1 : v j ξ = unit v j i₀ (v i₀ ξ) := by
    rw [unit_apply hv, if_pos rfl]
  have h2 : T (unit v j i₀ (v i₀ ξ)) = unit v j i₀ (T (v i₀ ξ)) :=
    (congrArg (fun A : K →L[ℂ] K => A (v i₀ ξ)) (hT j i₀)).symm
  rw [h1, h2]
  rfl

/-- The diagonal copy of `M₀` consists of the diagonal operators with entry in `M₀`. -/
theorem mem_diagonal_iff (hv : IsIsometryFamily v) [Nonempty ι] {T : K →L[ℂ] K} :
    T ∈ diagonal v M₀ ↔ ∃ x ∈ M₀, T = diag v x := by
  unfold diagonal
  rw [mem_unitsCommutant_iff (isMatrixUnits_unit hv)]
  constructor
  · rintro ⟨hT, hcomm⟩
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    exact ⟨entry v i₀ i₀ T, (mem_matrices_iff hv).mp hT i₀ i₀, eq_diag_of_comm hv i₀ hcomm⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨diag_mem_matrices hv hx, fun i j => unit_mul_diag hv i j x⟩

/-- The diagonal copy of `M₀` is contained in the matrices over `M₀`. -/
theorem diagonal_le_matrices (hv : IsIsometryFamily v) : diagonal v M₀ ≤ matrices v M₀ :=
  unitsCommutant_le (isMatrixUnits_unit hv)

/-- The diagonal embedding is injective. -/
theorem diag_injective (hv : IsIsometryFamily v) [Nonempty ι] {x y : H →L[ℂ] H}
    (h : diag v x = diag v y) : x = y := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have h1 := congrArg (entry v i₀ i₀) h
  rwa [entry_diag hv, entry_diag hv, if_pos rfl, if_pos rfl] at h1

/-- The diagonal copy of a factor is a factor. -/
theorem isFactor_diagonal (hv : IsIsometryFamily v) [Nonempty ι] (hM₀ : M₀.IsFactorB) :
    (diagonal v M₀).IsFactorB := by
  intro z hz hz'
  obtain ⟨x, hx, rfl⟩ := (mem_diagonal_iff hv).mp hz
  have hx' : x ∈ M₀.commutant := by
    rw [VonNeumannAlgebra.mem_commutant_iff]
    intro y hy
    have h1 := VonNeumannAlgebra.mem_commutant_iff.mp hz' (diag v y)
      ((mem_diagonal_iff hv).mpr ⟨y, hy, rfl⟩)
    rw [diag_mul hv, diag_mul hv] at h1
    exact diag_injective hv h1
  obtain ⟨c, hc⟩ := hM₀ x hx hx'
  exact ⟨c, by rw [hc, diag_smul hv, diag_one hv]⟩

/-- The diagonal copy of an infinite-dimensional algebra is infinite-dimensional. -/
theorem not_finiteDimensional_diagonal (hv : IsIsometryFamily v) [Nonempty ι]
    (hM₀ : ¬ FiniteDimensional ℂ M₀.toStarSubalgebra) :
    ¬ FiniteDimensional ℂ (diagonal v M₀).toStarSubalgebra := by
  intro hfin
  apply hM₀
  let incl : M₀.toStarSubalgebra →ₗ[ℂ] (diagonal v M₀).toStarSubalgebra :=
    { toFun := fun x => ⟨diag v x.1, (mem_diagonal_iff hv).mpr ⟨x.1, x.2, rfl⟩⟩
      map_add' := fun x y => Subtype.ext (diag_add hv x.1 y.1)
      map_smul' := fun c x => Subtype.ext (diag_smul hv c x.1) }
  refine FiniteDimensional.of_injective incl ?_
  intro x y hxy
  exact Subtype.ext (diag_injective hv
    (congrArg (fun z : (diagonal v M₀).toStarSubalgebra => (z : K →L[ℂ] K)) hxy))

/-- A trace of `M₀` induces a trace of its diagonal copy: the trace of a diagonal entry. -/
theorem isTrace_diagonal (hv : IsIsometryFamily v) (i₀ : ι) {τ₀ : (H →L[ℂ] H) → ℂ}
    (hτ₀ : M₀.IsTrace τ₀) : (diagonal v M₀).IsTrace (fun T => τ₀ (entry v i₀ i₀ T)) := by
  have hι : Nonempty ι := ⟨i₀⟩
  have hentry : ∀ x : H →L[ℂ] H, entry v i₀ i₀ (diag v x) = x := by
    intro x
    rw [entry_diag hv, if_pos rfl]
  refine ⟨?_, ?_, ?_, ?_⟩
  · obtain ⟨⟨ξ, hξ, hval⟩, -⟩ := hτ₀
    have hnorm : ∀ n, ‖v i₀ (ξ n)‖ = ‖ξ n‖ := by
      intro n
      have h1 : inner ℂ (v i₀ (ξ n)) (v i₀ (ξ n)) = inner ℂ (ξ n) (ξ n) := by
        rw [← ContinuousLinearMap.adjoint_inner_right, hv.adjoint_apply, if_pos rfl]
      rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h1
      have h2 : ‖v i₀ (ξ n)‖ ^ 2 = ‖ξ n‖ ^ 2 := by exact_mod_cast h1
      exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h2
    refine ⟨fun n => v i₀ (ξ n), by simpa only [hnorm] using hξ, fun T hT => ?_⟩
    obtain ⟨x, hx, rfl⟩ := (mem_diagonal_iff hv).mp hT
    show τ₀ (entry v i₀ i₀ (diag v x)) = _
    rw [hentry, hval x hx]
    refine tsum_congr (fun n => ?_)
    rw [diag_apply hv, ← ContinuousLinearMap.adjoint_inner_right, hv.adjoint_apply, if_pos rfl]
  · show τ₀ (entry v i₀ i₀ 1) = 1
    rw [← diag_one hv, hentry, hτ₀.map_one]
  · intro S hS T hT
    obtain ⟨s, hs, rfl⟩ := (mem_diagonal_iff hv).mp hS
    obtain ⟨t, ht, rfl⟩ := (mem_diagonal_iff hv).mp hT
    show τ₀ (entry v i₀ i₀ (diag v s * diag v t)) = τ₀ (entry v i₀ i₀ (diag v t * diag v s))
    rw [diag_mul hv, diag_mul hv, hentry, hentry, hτ₀.mul_comm hs ht]
  · intro T hT h0
    obtain ⟨t, ht, rfl⟩ := (mem_diagonal_iff hv).mp hT
    have h1 : τ₀ (entry v i₀ i₀ (star (diag v t) * diag v t)) = 0 := h0
    rw [star_diag, diag_mul hv, hentry] at h1
    rw [hτ₀.eq_zero_of_star_mul_self ht h1]
    unfold diag
    simp

/-- The diagonal copy of a factor of type II₁ is a factor of type II₁. -/
theorem isIIOneFactor_diagonal (hv : IsIsometryFamily v) [Nonempty ι]
    (hM₀ : M₀.IsIIOneFactor) : (diagonal v M₀).IsIIOneFactor := by
  obtain ⟨hfac, hinf, τ₀, hτ₀⟩ := hM₀
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hι : Nonempty ι := ⟨i₀⟩
  exact ⟨isFactor_diagonal hv hfac, not_finiteDimensional_diagonal hv hinf, _,
    isTrace_diagonal hv i₀ hτ₀⟩

/-- The matrices over a factor of type II₁ form a factor of type II₁. -/
theorem isIIOneFactor_matrices (hv : IsIsometryFamily v) [Nonempty ι]
    (hM₀ : M₀.IsIIOneFactor) : (matrices v M₀).IsIIOneFactor :=
  isIIOneFactor_of_unitsCommutant (isMatrixUnits_unit hv) (unit_mem_matrices hv M₀)
    (isIIOneFactor_diagonal hv hM₀)

/-- **The index of the diagonal copy.** For an algebra `M₀` with a trace, the index of the
diagonal copy of `M₀` inside the `ι × ι` matrices over `M₀` is `(card ι) ^ 2`. -/
theorem jonesIndex_diagonal_matrices (hv : IsIsometryFamily v) [Nonempty ι]
    (hM₀ : ∃ τ₀, M₀.IsTrace τ₀) :
    VonNeumannAlgebra.jonesIndex (diagonal v M₀) (matrices v M₀)
      = (Fintype.card ι : ℝ≥0∞) ^ 2 := by
  obtain ⟨τ₀, hτ₀⟩ := hM₀
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  exact jonesIndex_unitsCommutant (isMatrixUnits_unit hv) (unit_mem_matrices hv M₀)
    ⟨_, isTrace_diagonal hv i₀ hτ₀⟩

end Corner

section Concrete

variable (ι : Type*) [Fintype ι] [DecidableEq ι]
variable (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The embedding of `H` as the `i`-th summand of the Hilbert sum of `ι` copies of `H`. -/
noncomputable def summand (i : ι) : H →L[ℂ] PiLp 2 (fun _ : ι => H) :=
  ((PiLp.continuousLinearEquiv 2 ℂ (fun _ : ι => H)).symm :
    (ι → H) →L[ℂ] PiLp 2 (fun _ : ι => H)) ∘L ContinuousLinearMap.single ℂ (fun _ : ι => H) i

omit [Fintype ι] [CompleteSpace H] in
/-- The coordinates of a vector in the `i`-th summand. -/
theorem summand_apply (i : ι) (ξ : H) (j : ι) :
    summand ι H i ξ j = if j = i then ξ else 0 := by
  show (Pi.single i ξ : ι → H) j = _
  rw [Pi.single_apply]

/-- The adjoint of the embedding of the `i`-th summand is the `i`-th coordinate projection. -/
theorem adjoint_summand (i : ι) :
    ContinuousLinearMap.adjoint (summand ι H i) = PiLp.proj 2 (fun _ : ι => H) i := by
  symm
  rw [ContinuousLinearMap.eq_adjoint_iff]
  intro x y
  rw [PiLp.inner_apply, Finset.sum_eq_single i]
  · rw [summand_apply, if_pos rfl]
    rfl
  · intro j _ hji
    rw [summand_apply, if_neg hji, inner_zero_right]
  · intro h
    exact absurd (Finset.mem_univ i) h

/-- The embeddings of the summands of a finite Hilbert sum form an isometry family. -/
theorem isIsometryFamily_summand : IsIsometryFamily (summand ι H) := by
  refine ⟨fun i j => ?_, ?_⟩
  · rw [adjoint_summand]
    ext ξ
    rw [ContinuousLinearMap.comp_apply, PiLp.proj_apply, summand_apply]
    by_cases hij : i = j
    · rw [if_pos hij, if_pos hij, one_apply_eq_self]
    · rw [if_neg hij, if_neg hij, zero_apply]
  · ext x j
    rw [sum_apply, one_apply_eq_self, WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_eq_single j]
    · rw [ContinuousLinearMap.comp_apply, summand_apply, if_pos rfl, adjoint_summand,
        PiLp.proj_apply]
    · intro i _ hij
      rw [ContinuousLinearMap.comp_apply, summand_apply, if_neg (Ne.symm hij)]
    · intro h
      exact absurd (Finset.mem_univ j) h

variable {H}

/-- The `ι × ι` matrices over a von Neumann algebra `M₀` on `H`, acting on the Hilbert sum of `ι`
copies of `H`. -/
noncomputable def matrixAlgebra (M₀ : VonNeumannAlgebra H) :
    VonNeumannAlgebra (PiLp 2 (fun _ : ι => H)) :=
  matrices (summand ι H) M₀

/-- The diagonal copy of a von Neumann algebra `M₀` on `H`, acting on the Hilbert sum of `ι`
copies of `H`. -/
noncomputable def diagonalAlgebra (M₀ : VonNeumannAlgebra H) :
    VonNeumannAlgebra (PiLp 2 (fun _ : ι => H)) :=
  diagonal (summand ι H) M₀

variable {M₀ : VonNeumannAlgebra H}

/-- The diagonal copy is contained in the matrix algebra. -/
theorem diagonalAlgebra_le_matrixAlgebra : diagonalAlgebra ι M₀ ≤ matrixAlgebra ι M₀ :=
  diagonal_le_matrices (isIsometryFamily_summand ι H)

/-- The diagonal copy of a factor of type II₁ is a factor of type II₁. -/
theorem isIIOneFactor_diagonalAlgebra [Nonempty ι] (hM₀ : M₀.IsIIOneFactor) :
    (diagonalAlgebra ι M₀).IsIIOneFactor :=
  isIIOneFactor_diagonal (isIsometryFamily_summand ι H) hM₀

/-- The matrix algebra over a factor of type II₁ is a factor of type II₁. -/
theorem isIIOneFactor_matrixAlgebra [Nonempty ι] (hM₀ : M₀.IsIIOneFactor) :
    (matrixAlgebra ι M₀).IsIIOneFactor :=
  isIIOneFactor_matrices (isIsometryFamily_summand ι H) hM₀

/-- **The index of `M₀` in the matrices over `M₀`.** For a von Neumann algebra `M₀` with a
trace, the diagonal copy of `M₀` has index `(card ι) ^ 2` in the `ι × ι` matrices over `M₀`. -/
theorem jonesIndex_diagonalAlgebra_matrixAlgebra [Nonempty ι] (hM₀ : ∃ τ₀, M₀.IsTrace τ₀) :
    VonNeumannAlgebra.jonesIndex (diagonalAlgebra ι M₀) (matrixAlgebra ι M₀)
      = (Fintype.card ι : ℝ≥0∞) ^ 2 :=
  jonesIndex_diagonal_matrices (isIsometryFamily_summand ι H) hM₀

/-- **Subfactors of index `n ^ 2`.** Every factor `M₀` of type II₁ on `H` and every `n ≥ 1` give
an inclusion of factors of type II₁ of index `n ^ 2` on the Hilbert sum of `n` copies of `H`. -/
theorem exists_subfactor_jonesIndex_eq_sq (hM₀ : M₀.IsIIOneFactor) (n : ℕ) (hn : n ≠ 0) :
    ∃ N M : VonNeumannAlgebra (PiLp 2 (fun _ : Fin n => H)),
      N.IsIIOneFactor ∧ M.IsIIOneFactor ∧ N ≤ M ∧
        VonNeumannAlgebra.jonesIndex N M = (n : ℝ≥0∞) ^ 2 := by
  have hne : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero hn⟩⟩
  refine ⟨diagonalAlgebra (Fin n) M₀, matrixAlgebra (Fin n) M₀,
    isIIOneFactor_diagonalAlgebra (Fin n) hM₀, isIIOneFactor_matrixAlgebra (Fin n) hM₀,
    diagonalAlgebra_le_matrixAlgebra (Fin n), ?_⟩
  rw [jonesIndex_diagonalAlgebra_matrixAlgebra (Fin n) hM₀.2.2, Fintype.card_fin]

/-- **Concrete subfactors of index `n ^ 2`.** For every `n ≥ 1` there is an inclusion of factors
of type II₁ of index `n ^ 2`: the group von Neumann algebra of the permutations of `ℕ`, sitting
diagonally in the `n × n` matrices over it. -/
theorem exists_isIIOneFactor_jonesIndex_eq_sq (n : ℕ) (hn : n ≠ 0) :
    ∃ N M : VonNeumannAlgebra
        (PiLp 2 (fun _ : Fin n => GroupVonNeumann.GroupL2 (Equiv.Perm ℕ))),
      N.IsIIOneFactor ∧ M.IsIIOneFactor ∧ N ≤ M ∧
        VonNeumannAlgebra.jonesIndex N M = (n : ℝ≥0∞) ^ 2 :=
  exists_subfactor_jonesIndex_eq_sq GroupVonNeumann.isIIOneFactor_groupVN_perm_nat n hn

end Concrete

end MatrixAmplification

