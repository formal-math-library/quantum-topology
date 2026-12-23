import Canon.Published.Subfactor.TraceBasis
import Canon.Subfactor.PimsnerPopa
import Canon.Subfactor.TraceExpectation.Sanity
import Canon.Lemmas.Subfactor.JonesTowerBasis

/-!
# Tests for Pimsner–Popa bases of a star-algebra over a star-subalgebra

* The expansion on the other side, and the composition of bases along `S ⊆ Q ⊆ R`.
* The index `∑ i, b i * star (b i)` is central and does not depend on the basis.
* For von Neumann algebras with a trace, the setting of the source, the notion is its expansion, and
  for factors of type II₁ it is the Pimsner–Popa basis of a subfactor.
* In a Jones tower the bases are the families with `∑ i, b i * e * star (b i) = 1`, for the Jones
  projection `e`.
* The scalars, the diagonal matrices and all two by two matrices: a basis of each over each smaller
  one, and a family that is no basis.
-/

namespace Published.Subfactor

section General

open _root_.Subfactor

variable {B : Type*} [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B]
  {tr : B →ₗ[ℂ] ℂ} {S Q R : StarSubalgebra ℂ B} {E F : B → B}
  {ι κ : Type*} [Fintype ι] [Fintype κ] {b : ι → B} {c : κ → B}

/-- The expansion on the other side: every `x` in `R` is also equal to
`∑ i, E (x * b i) * star (b i)`. -/
theorem IsTraceBasis.sum_apply_mul (h : IsTraceBasis tr S R E b) {x : B} (hx : x ∈ R) :
    ∑ i, E (x * b i) * star (b i) = x := by
  have h1 := congrArg star (h.sum_mul_apply _ (star_mem hx))
  rw [star_star, star_sum] at h1
  conv_rhs => rw [← h1]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [star_mul, ← h.isTraceExpectation.apply_star (mul_mem (star_mem (h.mem i)) (star_mem hx)),
    star_mul, star_star, star_star]

/-- The elements of a basis of `R` over `S` generate `R` as a right module over `S`. -/
theorem IsTraceBasis.exists_sum_mul_eq (h : IsTraceBasis tr S R E b) {x : B} (hx : x ∈ R) :
    ∃ s : ι → S, ∑ i, b i * s i = x :=
  ⟨fun i => ⟨E (star (b i) * x),
    (h.isTraceExpectation.apply_mem _ (mul_mem (star_mem (h.mem i)) hx)).1⟩, h.sum_mul_apply x hx⟩

/-- Being a basis does not depend on the values of the expectation outside `R`. -/
theorem IsTraceBasis.of_isTraceExpectation (h : IsTraceBasis tr S R E b)
    (hF : IsTraceExpectation tr S R F) : IsTraceBasis tr S R F b where
  isTraceExpectation := hF
  mem := h.mem
  sum_mul_apply x hx := (Finset.sum_congr rfl fun i _ => by
    rw [hF.apply_eq_apply h.isTraceExpectation (mul_mem (star_mem (h.mem i)) hx)]).trans
      (h.sum_mul_apply x hx)

/-- The index `∑ i, b i * star (b i)` does not depend on the basis. -/
theorem IsTraceBasis.sum_mul_star_eq (h : IsTraceBasis tr S R E b) (hF : IsTraceBasis tr S R F c) :
    ∑ i, b i * star (b i) = ∑ j, c j * star (c j) := by
  have h' := hF.of_isTraceExpectation h.isTraceExpectation
  calc ∑ i, b i * star (b i) = ∑ i, ∑ j, b i * E (star (b i) * c j) * star (c j) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        conv_lhs => rw [← h'.sum_apply_mul (star_mem (h.mem i))]
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => (mul_assoc _ _ _).symm
    _ = ∑ j, c j * star (c j) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← Finset.sum_mul, h.sum_mul_apply _ (h'.mem j)]

/-- The index `∑ i, b i * star (b i)` commutes with `R`. -/
theorem IsTraceBasis.mul_sum_mul_star (h : IsTraceBasis tr S R E b) {x : B} (hx : x ∈ R) :
    x * ∑ i, b i * star (b i) = (∑ i, b i * star (b i)) * x := by
  calc x * ∑ i, b i * star (b i) =
      ∑ i, ∑ j, b j * E (star (b j) * (x * b i)) * star (b i) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_mul, h.sum_mul_apply _ (mul_mem hx (h.mem i)), mul_assoc]
    _ = (∑ i, b i * star (b i)) * x := by
        rw [Finset.sum_comm, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [mul_assoc (b j), ← h.sum_apply_mul (mul_mem (star_mem (h.mem j)) hx), Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by rw [← mul_assoc (star (b j)), mul_assoc]

/-- Bases compose: the products of a basis of `R` over `Q` and a basis of `Q` over `S` form a basis
of `R` over `S`. -/
theorem IsTraceBasis.mul_basis (h : IsTraceBasis tr Q R F c) (h' : IsTraceBasis tr S Q E b) :
    IsTraceBasis tr S R (E ∘ F) fun p : κ × ι => c p.1 * b p.2 where
  isTraceExpectation := h'.isTraceExpectation.comp h.isTraceExpectation
  mem p := mul_mem (h.mem p.1) (h.isTraceExpectation.le (h'.mem p.2))
  sum_mul_apply x hx := by
    rw [Fintype.sum_prod_type]
    calc ∑ j, ∑ i, c j * b i * (E ∘ F) (star (c j * b i) * x) =
        ∑ j, c j * F (star (c j) * x) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          have hdx : star (c j) * x ∈ R := mul_mem (star_mem (h.mem j)) hx
          conv_rhs => rw [← h'.sum_mul_apply _ (h.isTraceExpectation.apply_mem _ hdx).1]
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => by
            rw [Function.comp_apply, star_mul, mul_assoc (star (b i)),
              h.isTraceExpectation.apply_mul_left (star_mem (h'.mem i)) hdx, mul_assoc]
      _ = x := h.sum_mul_apply x hx

end General

section VonNeumann

open _root_.Subfactor

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {N M : VonNeumannAlgebra H} {τ : (H →L[ℂ] H) → ℂ} {E : (H →L[ℂ] H) → (H →L[ℂ] H)}
  {ι : Type*} [Fintype ι] {b : ι → H →L[ℂ] H}

/-- The setting of the source: for von Neumann algebras `N ≤ M` with a trace `τ` of `M`, the family
`b` in `M` is a basis of `M` over `N` exactly when every `x` in `M` is equal to
`∑ i, b i * E (star (b i) * x)` for the conditional expectation `E` that preserves `τ`. -/
theorem isTraceBasis_iff_isQuasiBasis (hNM : N ≤ M) (hτ : M.IsTrace τ)
    (tr : (H →L[ℂ] H) →ₗ[ℂ] ℂ) (htr : ∀ x ∈ M, tr x = τ x) :
    IsTraceBasis tr N.toStarSubalgebra M.toStarSubalgebra E b ↔
      IsConditionalExpectation N M τ E ∧ IsQuasiBasis M E b := by
  have hE := isTraceExpectation_iff_isConditionalExpectation hNM hτ tr htr E
  exact ⟨fun h => ⟨hE.1 h.isTraceExpectation, h.mem, h.sum_mul_apply⟩,
    fun h => ⟨hE.2 h.1, h.2.1, h.2.2⟩⟩

/-- For factors `N ≤ M` of type II₁ of finite index the notion is the Pimsner–Popa basis of the
subfactor. -/
theorem isTraceBasis_iff_isPimsnerPopaBasis (hN : N.IsIIOneFactor) (hM : M.IsIIOneFactor)
    (hNM : N ≤ M) (hi : VonNeumannAlgebra.jonesIndex N M ≠ ⊤) (hτ : M.IsTrace τ)
    (tr : (H →L[ℂ] H) →ₗ[ℂ] ℂ) (htr : ∀ x ∈ M, tr x = τ x) :
    IsTraceBasis tr N.toStarSubalgebra M.toStarSubalgebra E b ↔ IsPimsnerPopaBasis N M τ E b := by
  rw [isTraceBasis_iff_isQuasiBasis hNM hτ tr htr]
  exact ⟨fun h => ⟨hN, hM, hNM, hi, h⟩, fun h => h.2.2.2.2⟩

end VonNeumann

section JonesTower

open _root_.Subfactor

variable {B : Type*} [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B]
  {T : ℕ → StarSubalgebra ℂ B} {e : ℕ → B} {tr : B →ₗ[ℂ] ℂ} {E : B → B}
  {ι : Type*} [Fintype ι] {b : ι → B}

/-- In a Jones tower a family in `T (k + 1)` is a basis over `T k` exactly when
`∑ i, b i * e * star (b i) = 1`, for the Jones projection `e` of the two levels. -/
theorem isTraceBasis_iff_sum_mul_jones_mul (hT : IsAlgebraicJonesTower T e tr) {k : ℕ}
    (hE : IsTraceExpectation tr (T k) (T (k + 1)) E) (hb : ∀ i, b i ∈ T (k + 1)) :
    IsTraceBasis tr (T k) (T (k + 1)) E b ↔ ∑ i, b i * e (k + 1) * star (b i) = 1 := by
  constructor
  · intro h
    exact hT.sum_mul_e_mul_star_eq_one k hb (fun x hx => (hE.apply_mem x hx).1)
      (fun x hx z hz => by
        rw [hT.tr_mul_comm (k + 1) _ (hT.mono k (hE.apply_mem x hx).1) _ (hT.mono k hz),
          (hE.apply_mem x hx).2 z hz, hT.tr_mul_comm (k + 1) _ (hT.mono k hz) _ hx])
      h.sum_mul_apply
  · refine fun h => ⟨hE, hb, fun x hx => ?_⟩
    have hbx : ∀ i, star (b i) * x ∈ T (k + 1) := fun i => mul_mem (star_mem (hb i)) hx
    have hs : ∑ i, b i * E (star (b i) * x) ∈ T (k + 1) := sum_mem fun i _ =>
      mul_mem (hb i) (hT.mono k (hE.apply_mem _ (hbx i)).1)
    refine sub_eq_zero.1 (hT.eq_zero_of_mul_e k (sub_mem hs hx) ?_)
    have h1 : (∑ i, b i * e (k + 1) * star (b i)) * (x * e (k + 1)) =
        (∑ i, b i * E (star (b i) * x)) * e (k + 1) := by
      rw [Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [mul_assoc (b i) (E _), ← hE.jones_mul_mul_jones hT (hbx i)]
      simp only [mul_assoc]
    rw [sub_mul, ← h1, h, one_mul, sub_self]

end JonesTower

section Matrix

open _root_.Subfactor

/-- One term of the expansion of a two by two matrix along multiples of the matrix units, for the
expectation onto the scalars. -/
theorem single_mul_trace_smul (c : ℂ) (x : Matrix (Fin 2) (Fin 2) ℂ) (i j : Fin 2) :
    Matrix.single i j c * (((2 : ℂ)⁻¹ • Matrix.traceLinearMap (Fin 2) ℂ ℂ)
      (star (Matrix.single i j c) * x) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) =
      Matrix.single i j ((2 : ℂ)⁻¹ * (c * star c) * x i j) := by
  rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_single, LinearMap.smul_apply,
    Matrix.traceLinearMap_apply, Matrix.trace_single_mul, Matrix.mul_smul, mul_one,
    Matrix.smul_single, smul_eq_mul, smul_eq_mul]
  congr 1
  simp
  ring

/-- The two by two matrices over the scalars, with the normalised trace: the matrix units times the
complex number `c` form a basis exactly when `c` has absolute value `√2`. -/
theorem isTraceBasis_matrix_iff (c : ℂ) :
    IsTraceBasis ((2 : ℂ)⁻¹ • Matrix.traceLinearMap (Fin 2) ℂ ℂ) ⊥ ⊤
      (fun x => ((2 : ℂ)⁻¹ • Matrix.traceLinearMap (Fin 2) ℂ ℂ) x •
        (1 : Matrix (Fin 2) (Fin 2) ℂ))
      (fun p : Fin 2 × Fin 2 => Matrix.single p.1 p.2 c) ↔ c * star c = 2 := by
  constructor
  · intro h
    have h1 := congrFun (congrFun (h.sum_mul_apply 1 trivial) 0) 0
    simp_rw [Fintype.sum_prod_type, single_mul_trace_smul] at h1
    simp [Fin.sum_univ_two, Matrix.single] at h1
    rw [inv_mul_eq_one₀ two_ne_zero] at h1
    exact h1.symm
  · refine fun hc => ⟨isTraceExpectation_matrix_bot, fun _ => trivial, fun x _ => ?_⟩
    simp_rw [Fintype.sum_prod_type, single_mul_trace_smul, hc, inv_mul_cancel₀ (two_ne_zero' ℂ),
      one_mul]
    exact (Matrix.matrix_eq_sum_single x).symm

/-- The diagonal matrices, which are no factor and lie between the scalars and all two by two
matrices: the diagonal matrix units times a number of absolute value `√2` form a basis over the
scalars. -/
theorem isTraceBasis_diagonal {c : ℂ} (hc : c * star c = 2) :
    IsTraceBasis ((2 : ℂ)⁻¹ • Matrix.traceLinearMap (Fin 2) ℂ ℂ) ⊥
      (StarSubalgebra.centralizer ℂ {(Matrix.single 0 0 1 : Matrix (Fin 2) (Fin 2) ℂ)})
      (fun x => ((2 : ℂ)⁻¹ • Matrix.traceLinearMap (Fin 2) ℂ ℂ) x •
        (1 : Matrix (Fin 2) (Fin 2) ℂ))
      fun i : Fin 2 => Matrix.single i i c := by
  refine ⟨⟨bot_le, fun x _ => isTraceExpectation_matrix_bot.apply_mem x trivial,
    fun x _ y _ => isTraceExpectation_matrix_bot.tr_mul_comm x trivial y trivial,
    fun y _ => isTraceExpectation_matrix_bot.tr_star_mul_self_pos y trivial⟩, fun i => ?_,
    fun x hx => ?_⟩
  · rw [StarSubalgebra.mem_centralizer_iff]
    rintro g rfl
    fin_cases i <;> simp [Matrix.star_eq_conjTranspose]
  · rw [StarSubalgebra.mem_centralizer_iff] at hx
    have h := (hx _ rfl).1
    have h01 := congrFun (congrFun h 0) 1
    have h10 := congrFun (congrFun h 1) 0
    simp [Matrix.mul_apply, Matrix.single] at h01 h10
    simp_rw [single_mul_trace_smul, hc, inv_mul_cancel₀ (two_ne_zero' ℂ), one_mul]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_two, Matrix.single, h01, h10]

/-- The two by two matrices over the diagonal matrices: the identity and the matrix that exchanges
the two coordinates form a basis. -/
theorem isTraceBasis_matrix_diagonal :
    IsTraceBasis ((2 : ℂ)⁻¹ • Matrix.traceLinearMap (Fin 2) ℂ ℂ)
      (StarSubalgebra.centralizer ℂ {(Matrix.single 0 0 1 : Matrix (Fin 2) (Fin 2) ℂ)}) ⊤
      (fun x => Matrix.diagonal fun i => x i i)
      fun k : Fin 2 => Matrix.of fun i j => if j = i + k then 1 else 0 := by
  refine ⟨isTraceExpectation_matrix_diagonal, fun _ => trivial, fun x _ => ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Fin.sum_univ_two, Matrix.mul_apply, Matrix.diagonal, Matrix.star_apply]

end Matrix

end Published.Subfactor
