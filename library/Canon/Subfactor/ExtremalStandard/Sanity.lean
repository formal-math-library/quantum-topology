import Mathlib
import Canon.Subfactor.ExtremalStandard
import Canon.Subfactor.Extremal.Sanity
import Canon.Subfactor.PimsnerPopa.Sanity
import Canon.Subfactor.Index.Sanity
import Canon.Lemmas.Subfactor.ExtremalStandard
import Canon.Lemmas.Subfactor.BasicConstructionCommutant
import Canon.Lemmas.VonNeumann.DiagonalOperators

/-!
# Tests for extremal inclusions in standard form

Standard form. An extremal inclusion in standard form has a unit vector `Ω`, the commutant of
`M` has the vector functional of `Ω` as a trace too, and the scalars or all the operators of a
space are in standard form on a line only. The inclusion of `M` in itself is extremal for every
cyclic trace vector, and so is every irreducible inclusion whose commutant has a trace.

The two traces. When `N` is a factor its commutant has at most one trace, so the condition may be
asked of every trace of the commutant; when `M` is a factor the condition does not depend on the
cyclic trace vector.

The source's notion. For factors `N ⊆ M` of type II₁ of finite index, with `M` in standard form,
the commutant of `N` has exactly one trace, and the inclusion is extremal in standard form
exactly when this trace and the trace of `M` coincide on the relative commutant; this is the
case exactly when the inclusion is extremal in the sense of `Subfactor.IsExtremal`, which
computes the trace of the commutant inside `M` from a Pimsner–Popa basis. The conditional expectation of the commutant of `N` onto the commutant of `M` sends the
Jones projection to `[M : N]⁻¹`, and the trace of the commutant of `N` takes this value there.

Examples. The scalars inside the operators diagonal in an orthonormal basis of `n` vectors, an
inclusion `ℂ ⊆ ℂ ⊕ ⋯ ⊕ ℂ` of index `n`, are extremal exactly for the vectors `Ω` all of whose
coordinates have absolute value `1 / √n`: for `Ω = (1, 1) / √2` on `ℂ²`, and not for
`Ω = (3, 4) / 5`. In the von Neumann algebra of the affine group of the rational line, in
standard form on the square-summable functions on the group, the subfactor of index two of the
fixed points of the sign automorphism is extremal. In the factor of the partial translations of
the unit interval, in standard form, the subfactor of index `9 / 2` attached to the subinterval
of length `1 / 3` is not extremal. The order of the two algebras matters.
-/

namespace Subfactor

namespace ExtremalStandardSanity

open scoped InnerProductSpace ENNReal

open VonNeumannAlgebra TracialVector

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {N M : VonNeumannAlgebra H} {Ω Ω' : H}

/-! ### Standard form -/

/-- The vector of an extremal inclusion in standard form is a unit vector. -/
theorem norm_eq_one_of_isExtremalInStandardForm (h : IsExtremalInStandardForm N M Ω) :
    ‖Ω‖ = 1 :=
  h.2.2.1.norm_eq_one_of_inner

/-- In standard form the commutant of `M` has the vector functional of `Ω` as a trace as well:
`Ω` is a cyclic trace vector for the commutant of `M`. -/
theorem isTrace_commutant_of_isExtremalInStandardForm (h : IsExtremalInStandardForm N M Ω) :
    M.commutant.IsTrace (fun x => ⟪Ω, x Ω⟫_ℂ) :=
  isTrace_commutant h.2.2.1.norm_eq_one_of_inner h.2.1 fun _ hx _ hy => h.2.2.1.mul_comm hx hy

/-- An operator of the commutant of `M` that vanishes at `Ω` is zero: in standard form the
cyclic vector of `M` is separating for the commutant of `M`. -/
theorem eq_zero_of_isExtremalInStandardForm_of_apply_eq_zero
    (h : IsExtremalInStandardForm N M Ω) {y : H →L[ℂ] H} (hy : y ∈ M.commutant)
    (h0 : y Ω = 0) : y = 0 :=
  IsCyclic.eq_zero_of_apply_eq_zero (P := M) h.2.1 hy h0

/-- The scalars are in standard form on a line only: if the scalars are the larger algebra of an
extremal inclusion in standard form, every vector orthogonal to `Ω` vanishes. -/
theorem eq_zero_of_isExtremalInStandardForm_scalarOperators
    (h : IsExtremalInStandardForm N (scalarOperators H) Ω) {v : H} (hv : ⟪v, Ω⟫_ℂ = 0) :
    v = 0 := by
  have h1 := isTrace_commutant_of_isExtremalInStandardForm h
  rw [commutant_scalarOperators] at h1
  exact eq_zero_of_isTrace_allOperators h1 (fun _ => rfl) hv

/-- The algebra of all operators is in standard form on a line only: on a space of dimension at
least two the matrices, acting on the vectors, are the larger algebra of no extremal inclusion
in standard form. -/
theorem eq_zero_of_isExtremalInStandardForm_allOperators
    (h : IsExtremalInStandardForm N (allOperators H) Ω) {v : H} (hv : ⟪v, Ω⟫_ℂ = 0) : v = 0 :=
  eq_zero_of_isTrace_allOperators h.2.2.1 (fun _ => rfl) hv

/-- The inclusion of `M` in itself is extremal for every cyclic trace vector of `M`, whether `M`
is a factor or not: the trace of the commutant of `M` is the vector functional again. -/
theorem isExtremalInStandardForm_self_iff :
    IsExtremalInStandardForm M M Ω ↔
      Dense {v : H | ∃ x ∈ M, x Ω = v} ∧ M.IsTrace (fun x => ⟪Ω, x Ω⟫_ℂ) :=
  ⟨fun h => ⟨h.2.1, h.2.2.1⟩, fun h => ⟨le_rfl, h.1, h.2, _,
    isTrace_commutant h.2.norm_eq_one_of_inner h.1 fun _ hx _ hy => h.2.mul_comm hx hy,
    fun _ _ _ => rfl⟩⟩

/-- An irreducible inclusion in standard form is extremal as soon as the commutant of `N` has a
trace: the relative commutant consists of the scalars, where all normalised functionals
agree. -/
theorem isExtremalInStandardForm_of_isIrreducible (h : IsIrreducible N M)
    (hcyc : Dense {v : H | ∃ x ∈ M, x Ω = v}) (hΩ : M.IsTrace (fun x => ⟪Ω, x Ω⟫_ℂ))
    (hσ : ∃ σ, N.commutant.IsTrace σ) : IsExtremalInStandardForm N M Ω := by
  obtain ⟨σ, hσ⟩ := hσ
  refine ⟨h.1, hcyc, hΩ, σ, hσ, fun x hx hxN => ?_⟩
  obtain ⟨c, rfl⟩ := h.2 x hx hxN
  rw [hσ.map_smul c (one_mem _), hσ.map_one, mul_one, smul_apply, one_apply_eq_self,
    inner_smul_right, inner_self_eq_norm_sq_to_K, hΩ.norm_eq_one_of_inner]
  simp

/-! ### The two traces -/

/-- When `N` is a factor, its commutant has at most one trace, and the inclusion is extremal
exactly when the commutant has a trace and every trace of it agrees with the trace of `M` on the
relative commutant. -/
theorem isExtremalInStandardForm_iff_forall_isTrace (hN : N.IsFactorB) :
    IsExtremalInStandardForm N M Ω ↔
      N ≤ M ∧ Dense {v : H | ∃ x ∈ M, x Ω = v} ∧ M.IsTrace (fun x => ⟪Ω, x Ω⟫_ℂ) ∧
        (∃ σ, N.commutant.IsTrace σ) ∧ ∀ σ, N.commutant.IsTrace σ →
          ∀ x ∈ M, x ∈ N.commutant → σ x = ⟪Ω, x Ω⟫_ℂ := by
  constructor
  · rintro ⟨hNM, hcyc, hΩ, σ, hσ, hag⟩
    refine ⟨hNM, hcyc, hΩ, ⟨σ, hσ⟩, fun σ' hσ' x hx hxN => ?_⟩
    rw [hσ.eq_of_isFactor (isFactor_commutant hN) hσ' hxN]
    exact hag x hx hxN
  · rintro ⟨hNM, hcyc, hΩ, ⟨σ, hσ⟩, hall⟩
    exact ⟨hNM, hcyc, hΩ, σ, hσ, hall σ hσ⟩

/-- When `M` is a factor, extremality does not depend on the cyclic trace vector: all of them
give the trace of `M`. -/
theorem isExtremalInStandardForm_of_isFactor (hM : M.IsFactorB)
    (h : IsExtremalInStandardForm N M Ω) (hcyc : Dense {v : H | ∃ x ∈ M, x Ω' = v})
    (hΩ' : M.IsTrace (fun x => ⟪Ω', x Ω'⟫_ℂ)) : IsExtremalInStandardForm N M Ω' := by
  obtain ⟨hNM, -, hΩ, σ, hσ, hag⟩ := h
  exact ⟨hNM, hcyc, hΩ', σ, hσ, fun x hx hxN =>
    (hag x hx hxN).trans (hΩ'.eq_of_isFactor hM hΩ hx)⟩

/-! ### The source's notion: factors of type II₁ of finite index -/

/-- **The source's notion.** For factors `N ⊆ M` of type II₁ of finite index, with `M` in
standard form through the cyclic trace vector `Ω`, the inclusion is extremal in standard form
exactly when it is extremal: the trace of the commutant of `N` on the relative commutant is the
one that `Subfactor.IsExtremal` computes inside `M` from a Pimsner–Popa basis. -/
theorem isExtremalInStandardForm_iff_isExtremal (hN : N.IsIIOneFactor) (hM : M.IsIIOneFactor)
    (hNM : N ≤ M) (hidx : jonesIndex N M ≠ ⊤) (hcyc : Dense {v : H | ∃ x ∈ M, x Ω = v})
    (hΩ : M.IsTrace (fun x => ⟪Ω, x Ω⟫_ℂ)) :
    IsExtremalInStandardForm N M Ω ↔ IsExtremal N M := by
  have hH : Nontrivial H := nontrivial_of_isTrace hΩ
  have hE := hΩ.isExpectation_traceExpectation hNM
  have hτE : ∀ x ∈ M, ⟪Ω, traceExpectation N (fun x => ⟪Ω, x Ω⟫_ℂ) x Ω⟫_ℂ = ⟪Ω, x Ω⟫_ℂ :=
    fun x hx => hΩ.traceExpectation_trace hNM hx
  obtain ⟨n, b, hb⟩ := exists_isQuasiBasis_of_jonesIndex_ne_top hM.1 hNM hΩ hidx
  obtain ⟨r, hr⟩ := hb.exists_sum_eq_smul_one hM.1 hE
  have hr' : ∑ i, b i * star (b i) = (((r : ℝ) : ℂ)) • (1 : H →L[ℂ] H) := hr
  have hr0 : 0 < (r : ℝ) := lt_of_lt_of_le zero_lt_one (hb.one_le hE hr')
  rw [isExtremal_iff_of_isQuasiBasis hN hM hΩ hE hτE hb,
    ← exists_isTrace_commutant_iff_sum_mul_mul_star hN.1 hM.1 hΩ.norm_eq_one_of_inner hcyc
      (fun _ hx _ hy => hΩ.mul_comm hx hy) hE hτE hb hr' hr0]
  exact ⟨fun h => h.2.2.2, fun h => ⟨hNM, hcyc, hΩ, h⟩⟩

/-- **The source's definition, word for word.** For factors `N ⊆ M` of type II₁ of finite index,
with `M` in standard form through the cyclic trace vector `Ω`, the commutant of `N` has a
trace, which is unique, and the inclusion is extremal in standard form exactly when the
normalised traces of the commutant of `N` and of `M` coincide on the relative commutant. -/
theorem isExtremalInStandardForm_iff_of_isIIOneFactor (hN : N.IsIIOneFactor)
    (hM : M.IsIIOneFactor) (hNM : N ≤ M) (hidx : jonesIndex N M ≠ ⊤)
    (hcyc : Dense {v : H | ∃ x ∈ M, x Ω = v}) (hΩ : M.IsTrace (fun x => ⟪Ω, x Ω⟫_ℂ)) :
    (∃ σ, N.commutant.IsTrace σ) ∧
      (∀ σ σ', N.commutant.IsTrace σ → N.commutant.IsTrace σ' →
        ∀ x ∈ N.commutant, σ x = σ' x) ∧
      (IsExtremalInStandardForm N M Ω ↔ ∀ σ, N.commutant.IsTrace σ →
        ∀ x ∈ M, x ∈ N.commutant → σ x = ⟪Ω, x Ω⟫_ℂ) := by
  obtain ⟨n, b, hb⟩ :=
    PimsnerPopaSanity.exists_isPimsnerPopaBasis_traceExpectation hN hM hNM hΩ hidx
  have hex := (PimsnerPopaSanity.isConditionalExpectation_commutant_of_isPimsnerPopaBasis
    hcyc (fun _ _ => rfl) hb).1
  refine ⟨hex, fun σ σ' hσ hσ' x hx => hσ'.eq_of_isFactor (isFactor_commutant hN.1) hσ hx, ?_⟩
  rw [isExtremalInStandardForm_iff_forall_isTrace hN.1]
  exact ⟨fun h => h.2.2.2.2, fun h => ⟨hNM, hcyc, hΩ, hex, h⟩⟩

/-- The identity of the two traces inside `M`: for an extremal inclusion of factors of type II₁
in standard form and a Pimsner–Popa basis `b` of `M` over `N`, every `x` of the relative
commutant has `∑ i, b i * x * star (b i) = tr x • [M : N]`. -/
theorem sum_mul_mul_star_of_isExtremalInStandardForm (h : IsExtremalInStandardForm N M Ω)
    {E : (H →L[ℂ] H) → (H →L[ℂ] H)} {n : ℕ} {b : Fin n → H →L[ℂ] H}
    (hb : IsPimsnerPopaBasis N M (fun x => ⟪Ω, x Ω⟫_ℂ) E b) {x : H →L[ℂ] H} (hx : x ∈ M)
    (hxN : x ∈ N.commutant) :
    ∑ i, b i * x * star (b i) =
      (⟪Ω, x Ω⟫_ℂ * (((jonesIndex N M).toReal : ℝ) : ℂ)) • (1 : H →L[ℂ] H) := by
  obtain ⟨hidx, hsum⟩ := PimsnerPopaSanity.sum_mul_star_eq_jonesIndex hb
  have hext := (isExtremalInStandardForm_iff_isExtremal hb.isIIOneFactor_left
    hb.isIIOneFactor_right h.1 hidx h.2.1 h.2.2.1).mp h
  rw [hext.sum_mul_mul_star h.2.2.1 hb.isExpectation
    (fun _ hy => hb.isConditionalExpectation.map_eq hy) hb.isQuasiBasis hx hxN, hsum, smul_smul]

/-- **The second further fact of the source: `E_{M'}(e₁) = [M : N]⁻¹`.** For an extremal inclusion
of factors of type II₁ of finite index in standard form, the conditional expectation of the
commutant of `N` onto the commutant of `M` that preserves the trace of the commutant of `N`
sends the Jones projection, the orthogonal projection onto the closure of `N Ω`, to the scalar
`[M : N]⁻¹`; the trace of the commutant of `N` takes this value at the Jones projection. Only
the standard form is used. -/
theorem expectation_commutant_expProj_of_isExtremalInStandardForm
    (h : IsExtremalInStandardForm N M Ω) (hN : N.IsIIOneFactor) (hM : M.IsIIOneFactor)
    (hidx : jonesIndex N M ≠ ⊤) {σ : (H →L[ℂ] H) → ℂ} {F : (H →L[ℂ] H) → (H →L[ℂ] H)}
    (hσ : N.commutant.IsTrace σ) (hF : IsConditionalExpectation M.commutant N.commutant σ F) :
    F (expProj N Ω) = ((((jonesIndex N M).toReal)⁻¹ : ℝ) : ℂ) • (1 : H →L[ℂ] H) ∧
      σ (expProj N Ω) = ((((jonesIndex N M).toReal)⁻¹ : ℝ) : ℂ) := by
  obtain ⟨n, b, hb⟩ :=
    PimsnerPopaSanity.exists_isPimsnerPopaBasis_traceExpectation hN hM h.1 h.2.2.1 hidx
  have hG := (PimsnerPopaSanity.isConditionalExpectation_commutant_of_isPimsnerPopaBasis
    h.2.1 (fun _ _ => rfl) hb).2 σ hσ
  have he : expProj N Ω ∈ N.commutant := expProj_mem_commutant N Ω
  have hFe : F (expProj N Ω) = ((((jonesIndex N M).toReal)⁻¹ : ℝ) : ℂ) • (1 : H →L[ℂ] H) := by
    rw [← hG.eq_of_mem hF he]
    show ((((jonesIndex N M).toReal)⁻¹ : ℝ) : ℂ) • ∑ i, b i * expProj N Ω * star (b i) = _
    rw [sum_mul_expProj_mul_star h.2.1 hb.isExpectation
      (fun _ hx => hb.isConditionalExpectation.map_eq hx) hb.isQuasiBasis]
  refine ⟨hFe, ?_⟩
  rw [← hF.map_eq he, hFe, hσ.map_smul _ (one_mem _), hσ.map_one, mul_one]

/-! ### Examples -/

section Diagonal

variable {ι : Type*} [Fintype ι]

/-- **The scalars in the diagonal operators, `ℂ ⊆ ℂ ⊕ ⋯ ⊕ ℂ` on `ℂⁿ`.** The inclusion of the
scalars in the operators diagonal in an orthonormal basis `b` of `n` vectors is extremal, in
standard form with the vector `Ω`, exactly when every coordinate of `Ω` has absolute value
`1 / √n`: the trace of all the operators, the commutant of the scalars, gives the weight `1 / n`
to each projection onto a basis line, and the vector functional gives the square of the absolute
value of the coordinate. -/
theorem isExtremalInStandardForm_scalarOperators_diagonalOperators_iff [Nonempty ι]
    (b : OrthonormalBasis ι ℂ H) (Ω : H) :
    IsExtremalInStandardForm (scalarOperators H) (diagonalOperators b) Ω ↔
      ∀ i, ‖⟪b i, Ω⟫_ℂ‖ ^ 2 = (Fintype.card ι : ℝ)⁻¹ := by
  classical
  have hfd : FiniteDimensional ℂ H := b.toBasis.finiteDimensional_of_finite
  have hnt : Nontrivial H :=
    ⟨⟨b (Classical.arbitrary ι), 0, b.orthonormal.ne_zero _⟩⟩
  have hcard : Module.finrank ℂ H = Fintype.card ι := Module.finrank_eq_card_basis b.toBasis
  have hc0 : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have hσ₀ : (scalarOperators H).commutant.IsTrace (normalizedTrace H) := by
    rw [commutant_scalarOperators]
    exact isTrace_allOperators_normalizedTrace
  constructor
  · rintro ⟨-, -, -, σ, hσ, hag⟩ i
    have hp := rankOne_mem_diagonalOperators b i
    have h1 := hag _ hp (by rw [commutant_scalarOperators]; exact mem_allOperators _)
    rw [commutant_scalarOperators] at hσ
    rw [isTrace_allOperators_normalizedTrace.eq_of_isFactor isFactor_allOperators hσ
      (mem_allOperators _), normalizedTrace_eq_sum b, hcard,
      inner_apply_self_of_mem_diagonalOperators hp Ω] at h1
    simp only [inner_rankOne_apply_self, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
      Finset.mem_univ, if_true] at h1
    refine Complex.ofReal_injective (h1.symm.trans ?_)
    rw [Complex.ofReal_inv, Complex.ofReal_natCast]
  · intro h
    have hne : ∀ i, ⟪b i, Ω⟫_ℂ ≠ 0 := fun i h0 => by
      have h1 := h i
      rw [h0, norm_zero, zero_pow two_ne_zero] at h1
      exact (inv_pos.mpr hc0).ne h1
    have hnorm : ‖Ω‖ = 1 := by
      have h1 : ‖Ω‖ ^ 2 = 1 := by
        rw [← b.sum_sq_norm_inner_right Ω, Finset.sum_congr rfl fun i _ => h i, Finset.sum_const,
          Finset.card_univ, nsmul_eq_mul, mul_inv_cancel₀ hc0.ne']
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg Ω) two_ne_zero).mp h1
    refine ⟨fun x hx => ?_, dense_apply_diagonalOperators b hne,
      isTrace_diagonalOperators_inner b hnorm hne, normalizedTrace H, hσ₀, fun x hx _ => ?_⟩
    · obtain ⟨c, rfl⟩ := mem_scalarOperators.mp hx
      exact smul_one_mem _ c
    · rw [normalizedTrace_eq_sum b, hcard, inner_apply_self_of_mem_diagonalOperators hx Ω,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [h i]
      push_cast
      rfl

/-- **The example `ℂ ⊆ ℂ ⊕ ℂ` on `ℂ²` with `Ω = (1, 1) / √2`.** For an orthonormal basis `b` of
two vectors, the inclusion of the scalars in the diagonal operators is extremal in standard form
with the vector `(b 0 + b 1) / √2`, and its Jones index is `2`. -/
theorem isExtremalInStandardForm_scalarOperators_diagonalOperators_fin_two
    (b : OrthonormalBasis (Fin 2) ℂ H) :
    IsExtremalInStandardForm (scalarOperators H) (diagonalOperators b)
        ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (b 0 + b 1)) ∧
      jonesIndex (scalarOperators H) (diagonalOperators b) = 2 := by
  refine ⟨(isExtremalInStandardForm_scalarOperators_diagonalOperators_iff b _).mpr fun i => ?_,
    ?_⟩
  · rw [inner_inv_sqrt_two_smul_add, Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow,
      Real.sq_sqrt zero_le_two, Fintype.card_fin]
    norm_num
  · exact_mod_cast jonesIndex_scalarOperators_diagonalOperators b

/-- The example on the space `ℂ²` itself: the scalars inside the diagonal matrices, with
`Ω = (1, 1) / √2`. -/
theorem isExtremalInStandardForm_euclideanSpace_fin_two :
    IsExtremalInStandardForm (scalarOperators (EuclideanSpace ℂ (Fin 2)))
      (diagonalOperators (EuclideanSpace.basisFun (Fin 2) ℂ))
      ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) •
        (EuclideanSpace.basisFun (Fin 2) ℂ 0 + EuclideanSpace.basisFun (Fin 2) ℂ 1)) :=
  (isExtremalInStandardForm_scalarOperators_diagonalOperators_fin_two _).1

/-- **The same inclusion with another trace is not extremal.** For `Ω = (3, 4) / 5` the vector
is again a cyclic trace vector of the diagonal operators, but its functional gives the weights
`9 / 25` and `16 / 25` to the two basis projections, while the trace of the matrices gives
`1 / 2` to each. -/
theorem not_isExtremalInStandardForm_scalarOperators_diagonalOperators_fin_two
    (b : OrthonormalBasis (Fin 2) ℂ H) {Ω : H}
    (hΩ : Ω = ((3 / 5 : ℝ) : ℂ) • b 0 + ((4 / 5 : ℝ) : ℂ) • b 1) :
    Dense {v : H | ∃ x ∈ diagonalOperators b, x Ω = v} ∧
      (diagonalOperators b).IsTrace (fun x => ⟪Ω, x Ω⟫_ℂ) ∧
      ¬ IsExtremalInStandardForm (scalarOperators H) (diagonalOperators b) Ω := by
  have h0 : ⟪b 0, Ω⟫_ℂ = ((3 / 5 : ℝ) : ℂ) := by
    rw [hΩ, inner_add_right, inner_smul_right, inner_smul_right, b.inner_eq_one,
      b.inner_eq_zero (by decide : (0 : Fin 2) ≠ 1), mul_one, mul_zero, add_zero]
  have h1 : ⟪b 1, Ω⟫_ℂ = ((4 / 5 : ℝ) : ℂ) := by
    rw [hΩ, inner_add_right, inner_smul_right, inner_smul_right, b.inner_eq_one,
      b.inner_eq_zero (by decide : (1 : Fin 2) ≠ 0), mul_one, mul_zero, zero_add]
  have hne : ∀ i, ⟪b i, Ω⟫_ℂ ≠ 0 := fun i => by
    fin_cases i
    · show ⟪b 0, Ω⟫_ℂ ≠ 0
      rw [h0]
      norm_num
    · show ⟪b 1, Ω⟫_ℂ ≠ 0
      rw [h1]
      norm_num
  have hnorm : ‖Ω‖ = 1 := by
    have h2 : ‖Ω‖ ^ 2 = 1 := by
      rw [← b.sum_sq_norm_inner_right Ω, Fin.sum_univ_two, h0, h1, Complex.norm_real,
        Complex.norm_real]
      norm_num
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg Ω) two_ne_zero).mp h2
  refine ⟨dense_apply_diagonalOperators b hne, isTrace_diagonalOperators_inner b hnorm hne,
    fun h => ?_⟩
  have h3 := (isExtremalInStandardForm_scalarOperators_diagonalOperators_iff b Ω).mp h 0
  rw [h0, Complex.norm_real, Fintype.card_fin] at h3
  norm_num at h3

end Diagonal

/-- Not in standard form: on `ℂ²` the scalars have no cyclic vector, so their inclusion in
themselves is not extremal in standard form, although a basis vector gives their trace and the
matrices, their commutant, have a trace that agrees with it on the scalars. -/
theorem not_isExtremalInStandardForm_scalarOperators_self_fin_two :
    ¬ IsExtremalInStandardForm (scalarOperators (EuclideanSpace ℂ (Fin 2)))
      (scalarOperators (EuclideanSpace ℂ (Fin 2))) (EuclideanSpace.basisFun (Fin 2) ℂ 0) :=
  fun h => (EuclideanSpace.basisFun (Fin 2) ℂ).orthonormal.ne_zero 1
    (eq_zero_of_isExtremalInStandardForm_scalarOperators h
      ((EuclideanSpace.basisFun (Fin 2) ℂ).inner_eq_zero (by decide : (1 : Fin 2) ≠ 0)))

/-- The order of the two algebras matters: the matrices on `ℂ²` are not contained in the diagonal
matrices, so the pair is not an extremal inclusion, although `(1, 1) / √2` is a cyclic trace
vector of the diagonal matrices and the scalars, the commutant of the matrices, have a trace
that agrees with it on the scalars. -/
theorem not_isExtremalInStandardForm_allOperators_diagonalOperators_fin_two :
    ¬ IsExtremalInStandardForm (allOperators (EuclideanSpace ℂ (Fin 2)))
      (diagonalOperators (EuclideanSpace.basisFun (Fin 2) ℂ))
      ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) •
        (EuclideanSpace.basisFun (Fin 2) ℂ 0 + EuclideanSpace.basisFun (Fin 2) ℂ 1)) := by
  intro h
  set b := EuclideanSpace.basisFun (Fin 2) ℂ with hb
  have h1 := mem_diagonalOperators.mp
    (h.1 (mem_allOperators (InnerProductSpace.rankOne ℂ (b 0) (b 1)))) 1
  rw [InnerProductSpace.rankOne_apply, b.inner_eq_one, one_smul,
    b.inner_eq_zero (by decide : (1 : Fin 2) ≠ 0), zero_smul] at h1
  exact b.orthonormal.ne_zero 0 h1

/-- The matrices on `ℂ²`, acting on `ℂ²`, are not in standard form: the inclusion of the scalars
in them is extremal for no vector. In standard form the matrices act on a space of dimension
four. -/
theorem not_isExtremalInStandardForm_scalarOperators_allOperators_fin_two
    (Ω : EuclideanSpace ℂ (Fin 2)) :
    ¬ IsExtremalInStandardForm (scalarOperators (EuclideanSpace ℂ (Fin 2)))
      (allOperators (EuclideanSpace ℂ (Fin 2))) Ω := by
  intro h
  set b := EuclideanSpace.basisFun (Fin 2) ℂ with hb
  have hv : ⟪⟪Ω, b 1⟫_ℂ • b 0 - ⟪Ω, b 0⟫_ℂ • b 1, Ω⟫_ℂ = 0 := by
    rw [inner_sub_left, inner_smul_left, inner_smul_left, inner_conj_symm, inner_conj_symm,
      mul_comm, sub_self]
  have h0 := eq_zero_of_isExtremalInStandardForm_allOperators h hv
  have e0 := congrArg (fun v => ⟪b 0, v⟫_ℂ) h0
  have e1 := congrArg (fun v => ⟪b 1, v⟫_ℂ) h0
  simp only [inner_sub_right, inner_smul_right, b.inner_eq_one, inner_zero_right,
    b.inner_eq_zero (by decide : (0 : Fin 2) ≠ 1), b.inner_eq_zero (by decide : (1 : Fin 2) ≠ 0),
    mul_one, mul_zero, sub_zero, zero_sub, neg_eq_zero] at e0 e1
  have hΩ0 : Ω = 0 := by
    rw [← b.sum_repr' Ω, Fin.sum_univ_two, ← inner_conj_symm (b 0), ← inner_conj_symm (b 1), e0,
      e1, map_zero, zero_smul, zero_smul, add_zero]
  have hn := norm_eq_one_of_isExtremalInStandardForm h
  rw [hΩ0, norm_zero] at hn
  exact zero_ne_one hn

open GroupVonNeumann in
/-- **An extremal subfactor of index two, in standard form.** The von Neumann algebra of the
affine group of the rational line acts on the square-summable functions on the group, its
standard space, with the cyclic trace vector `δ₁`; the fixed points of the automorphism that
changes the sign of the translations by orientation-reversing maps form an extremal subfactor of
type II₁ of index `2`. -/
theorem isExtremalInStandardForm_fixedVN_posAffine :
    IsExtremalInStandardForm (fixedVN posAffine) (groupVN (⊤ : Subgroup (ℚ ≃ᵃ[ℚ] ℚ)))
      (delta 1) :=
  (isExtremalInStandardForm_iff_isExtremal IndexSanity.jonesIndex_fixedVN_posAffine.1
    IndexSanity.jonesIndex_fixedVN_posAffine.2.1 (fixedVN_le _)
    (by rw [IndexSanity.jonesIndex_fixedVN_posAffine.2.2]; exact ENNReal.ofNat_ne_top)
    isCyclic_groupVN_top (isTrace_groupVN ⊤)).mpr isExtremal_fixedVN_posAffine

open GroupVonNeumann in
/-- There is an extremal inclusion of factors of type II₁ of index `2` in standard form. -/
theorem exists_isIIOneFactor_isExtremalInStandardForm :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (N M : VonNeumannAlgebra H) (Ω : H), N.IsIIOneFactor ∧ M.IsIIOneFactor ∧
        jonesIndex N M = 2 ∧ IsExtremalInStandardForm N M Ω :=
  ⟨_, _, _, _, _, _, _, IndexSanity.jonesIndex_fixedVN_posAffine.1,
    IndexSanity.jonesIndex_fixedVN_posAffine.2.1, IndexSanity.jonesIndex_fixedVN_posAffine.2.2,
    isExtremalInStandardForm_fixedVN_posAffine⟩

/-- The standard vector of the factor of the partial translations of the unit interval is
cyclic for it. -/
theorem dense_apply_interval :
    Dense {v : PartialTranslation.intervalData.{0}.Space |
      ∃ x ∈ PartialTranslation.intervalData.{0}.subAlg ⊤,
        x PartialTranslation.intervalData.{0}.Ω = v} := fun ξ =>
  closure_mono (by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨a, rfl⟩ := (TracialData.mem_repAlg_iff _).mp hx
    exact ⟨_, TracialData.rep_mem_subAlg (D := PartialTranslation.intervalData.{0}) (B := ⊤)
      trivial, rfl⟩)
    (PartialTranslation.intervalData.{0}.cyclic_Ω ξ)

/-- **A subfactor of finite index, in standard form, that is not extremal.** In the factor of
type II₁ of the partial translations of the unit interval, in standard form, the subfactor of
index `9 / 2` attached to the subinterval of length `1 / 3` is not extremal: the two traces
differ at the projection of the subinterval, which lies in the relative commutant. -/
theorem not_isExtremalInStandardForm_subalgN_one_third :
    ¬ IsExtremalInStandardForm
      (PartialTranslation.intervalData.{0}.subAlg
        (PartialTranslation.subalgN (1 / 3) (by norm_num) (by norm_num)))
      (PartialTranslation.intervalData.{0}.subAlg ⊤) PartialTranslation.intervalData.{0}.Ω :=
  fun h => not_isExtremal_subalgN_one_third
    ((isExtremalInStandardForm_iff_isExtremal IndexSanity.jonesIndex_subalgN_one_third.1
      IndexSanity.jonesIndex_subalgN_one_third.2.1 h.1
      (by rw [IndexSanity.jonesIndex_subalgN_one_third.2.2]; exact ENNReal.ofReal_ne_top)
      h.2.1 h.2.2.1).mp h)

/-- Among the inclusions of factors of type II₁ of finite index in standard form, some are not
extremal: the condition on the two traces is not implied by the standing assumptions. -/
theorem exists_isIIOneFactor_not_isExtremalInStandardForm :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (N M : VonNeumannAlgebra H) (Ω : H), N.IsIIOneFactor ∧ M.IsIIOneFactor ∧ N ≤ M ∧
        jonesIndex N M ≠ ⊤ ∧ Dense {v : H | ∃ x ∈ M, x Ω = v} ∧
        M.IsTrace (fun x => ⟪Ω, x Ω⟫_ℂ) ∧ ¬ IsExtremalInStandardForm N M Ω := by
  refine ⟨_, _, _, _, _, _, _, IndexSanity.jonesIndex_subalgN_one_third.1,
    IndexSanity.jonesIndex_subalgN_one_third.2.1, TracialData.subAlg_mono le_top, ?_,
    dense_apply_interval, TracialData.isTrace_subAlg _,
    not_isExtremalInStandardForm_subalgN_one_third⟩
  rw [IndexSanity.jonesIndex_subalgN_one_third.2.2]
  exact ENNReal.ofReal_ne_top

/-- An extremal inclusion in standard form need not be an equality: the scalars in the diagonal
matrices on `ℂ²`. -/
theorem exists_isExtremalInStandardForm_ne :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (N M : VonNeumannAlgebra H) (Ω : H), IsExtremalInStandardForm N M Ω ∧ N ≠ M := by
  obtain ⟨h, h2⟩ := isExtremalInStandardForm_scalarOperators_diagonalOperators_fin_two
    (EuclideanSpace.basisFun (Fin 2) ℂ)
  refine ⟨_, _, _, _, _, _, _, h, fun heq => ?_⟩
  rw [heq, jonesIndex_self ⟨_, h.2.2.1⟩] at h2
  norm_num at h2


end ExtremalStandardSanity

end Subfactor
