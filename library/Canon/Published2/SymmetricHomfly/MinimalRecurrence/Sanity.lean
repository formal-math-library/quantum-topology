import Canon.Lemmas.Homfly.SymmetricColoured.Reduced
import Canon.Lemmas.Links2.SymmetricHomfly.KnotRecurrence
import Canon.Published2.SymmetricHomfly.MinimalRecurrence

/-!
# Tests of the minimal recurrence of the symmetrically coloured HOMFLY-PT invariants

* A sequence with a recurrence has exactly one minimal recurrence up to the sign, and so has every
  knot.
* The recurrences of the unknot, the right-handed trefoil and the figure-eight knot.
* Recurrences of other sequences, and a sequence that has none.
-/

namespace Published2.SymmetricHomflySanity.MinimalRecurrence

open Homfly Homfly.SymColour MvPolynomial SymmetricHomfly
open scoped LaurentPolynomial Manifold

variable {f : ℕ → AQField} {P Q : MvPolynomial (Fin 4) ℤ}

/-! ### Existence and uniqueness -/

/-- The minimal recurrences are one polynomial and its negative. -/
theorem isMinimalRecurrence_iff (hQ : IsMinimalRecurrence f Q) :
    IsMinimalRecurrence f P ↔ P = Q ∨ P = -Q := by
  refine ⟨hQ.eq_or_eq_neg, ?_⟩
  rintro (rfl | rfl)
  exacts [hQ, hQ.neg]

/-- A sequence with a recurrence that is not zero has a minimal one. -/
theorem exists_isMinimalRecurrence_iff :
    (∃ P, IsMinimalRecurrence f P) ↔ ∃ P, P ≠ 0 ∧ IsRecurrence f P :=
  ⟨fun ⟨P, h⟩ => ⟨P, h.ne_zero, h.isRecurrence⟩, fun ⟨_, h0, h⟩ => exists_isMinimalRecurrence h0 h⟩

/-- The recurrences of a knot are one polynomial and its negative. -/
theorem isKnotRecurrence_iff {K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}
    (hQ : IsKnotRecurrence K Q) : IsKnotRecurrence K P ↔ P = Q ∨ P = -Q := by
  obtain ⟨f, hf, hQ⟩ := hQ
  rw [← isMinimalRecurrence_iff hQ]
  refine ⟨fun ⟨g, hg, h⟩ => ?_, fun h => ⟨f, hf, h⟩⟩
  have e : f = g := funext fun r => by
    obtain ⟨_, h₁, hs₁, hy₁⟩ := hf r
    obtain ⟨_, h₂, hs₂, hy₂⟩ := hg r
    exact isSatelliteValue_unique h₁ h₂ (hs₁ 0 _ rfl rfl) (hs₂ 0 _ rfl rfl) hy₁ hy₂
  rwa [e]

/-- Every knot has a recurrence. -/
theorem exists_isKnotRecurrence (K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) :
    ∃ P, IsKnotRecurrence K P := by
  obtain ⟨f, hf, -⟩ := existsUnique_isReduced K
  obtain ⟨α, hα, hrec⟩ := exists_recursion_reduced hf
  have hs : (unknotLead AQField.q).comp (Polynomial.X ^ 2) ≠ 0 := fun h => by
    simpa [unknotLead] using congrArg (Polynomial.coeff · 0) h
  obtain ⟨β, hβ, h⟩ := exists_isRecursion_mul (u := symmetricUnknotValue)
    (r := (unknotConst AQField.a).comp (Polynomial.X ^ 2)) AQField.q.ne_zero hα hrec hs fun n => by
      simpa [symmetricUnknotValue_eq, pow_mul, mul_comm 2 n, Polynomial.eval_comp] using
        unknotValue_recurrence independent_AQField n
  obtain ⟨P, h0, hP⟩ := exists_isRecurrence hβ h
  obtain ⟨Q, hQ⟩ := exists_isMinimalRecurrence h0 hP
  exact ⟨Q, _, hf, hQ⟩

/-! ### Knots -/

/-- The recurrence of the unknot, of order one. -/
theorem isKnotRecurrence_unknot : IsKnotRecurrence Knot.unknot
    (X 2 * (1 - X 3 ^ 2 * X 1 ^ 2) * X 0 - X 3 * (1 - X 2 ^ 2 * X 1 ^ 2)) :=
  ⟨_, isSymmetricColouredHomfly_unknot, isMinimalRecurrence_unknotPoly⟩

/-- The recurrence of the right-handed trefoil with framing zero. The coefficients in the paper
belong to the invariants times `(x ^ 3 q ^ (-6)) ^ n`, not to the invariants of framing zero. -/
noncomputable def trefoilRecurrence : MvPolynomial (Fin 4) ℤ :=
  let L : MvPolynomial (Fin 4) ℤ := X 0
  let M : MvPolynomial (Fin 4) ℤ := X 1
  let x : MvPolynomial (Fin 4) ℤ := X 2
  let q : MvPolynomial (Fin 4) ℤ := X 3
  x * (x ^ 2 * M ^ 2 - 1) * (q ^ 6 * x ^ 2 * M ^ 4 - 1) +
    q * (q ^ 4 * x ^ 2 * M ^ 4 - 1) *
      (q ^ 8 * x ^ 4 * M ^ 8 - q ^ 4 * x ^ 4 * M ^ 6 + q ^ 2 * x ^ 4 * M ^ 4 + x ^ 4 * M ^ 4 -
        q ^ 6 * x ^ 2 * M ^ 4 - q ^ 2 * x ^ 2 * M ^ 4 - x ^ 2 * M ^ 2 + 1) * L -
    q ^ 6 * x ^ 5 * M ^ 6 * (q ^ 4 * M ^ 2 - 1) * (q ^ 2 * x ^ 2 * M ^ 4 - 1) * L ^ 2

private theorem trefoilRecurrence_eq : trefoilRecurrence = trefoilPoly := by
  simp only [trefoilRecurrence, trefoilPoly, trefoilC₀, trefoilC₁, trefoilC₂]
  ring

/-- The recurrence of the right-handed trefoil, of order two. -/
theorem isKnotRecurrence_rightTrefoil :
    IsKnotRecurrence Knot.rightTrefoil trefoilRecurrence := by
  obtain ⟨f, hf, -⟩ := existsUnique_isSymmetricColouredHomfly_rightTrefoil
  refine ⟨f, hf, ?_⟩
  rw [eq_trefoilSeq hf, trefoilRecurrence_eq]
  exact isMinimalRecurrence_trefoilPoly

/-- The recurrence of the figure-eight knot. -/
noncomputable def figureEightRecurrence : MvPolynomial (Fin 4) ℤ :=
  let L : MvPolynomial (Fin 4) ℤ := X 0
  let M : MvPolynomial (Fin 4) ℤ := X 1
  let x : MvPolynomial (Fin 4) ℤ := X 2
  let q : MvPolynomial (Fin 4) ℤ := X 3
  let t : MvPolynomial (Fin 4) ℤ := (1 - q ^ 2) * (1 - q ^ 4)
  x ^ 2 * q ^ 5 * M ^ 4 * (1 - x ^ 2 * M ^ 2) *
      (1 - x ^ 2 * q ^ 8 * M ^ 4) * (1 - x ^ 2 * q ^ 10 * M ^ 4) -
    x * (1 - 2 * q ^ 4 * M ^ 2 - x ^ 2 * q ^ 2 * t * M ^ 4 + x ^ 2 * q ^ 6 * t * M ^ 6 +
        2 * x ^ 4 * q ^ 10 * M ^ 8 - x ^ 4 * q ^ 14 * M ^ 10) *
      (1 - x ^ 2 * q ^ 4 * M ^ 4) * (1 - x ^ 2 * q ^ 10 * M ^ 4) * L +
    q * (1 - 2 * x ^ 2 * q ^ 2 * M ^ 2 - x ^ 2 * q ^ 4 * t * M ^ 4 + x ^ 4 * q ^ 6 * t * M ^ 6 +
        2 * x ^ 4 * q ^ 14 * M ^ 8 - x ^ 6 * q ^ 16 * M ^ 10) *
      (1 - x ^ 2 * q ^ 2 * M ^ 4) * (1 - x ^ 2 * q ^ 8 * M ^ 4) * L ^ 2 -
    x ^ 3 * q ^ 8 * M ^ 4 * (1 - q ^ 6 * M ^ 2) *
      (1 - x ^ 2 * q ^ 2 * M ^ 4) * (1 - x ^ 2 * q ^ 4 * M ^ 4) * L ^ 3

private theorem figureEightRecurrence_eq : figureEightRecurrence = -figureEightPoly := by
  simp only [figureEightRecurrence, figureEightPoly, figureEightCoeff, Finset.sum_range_succ,
    Finset.sum_range_zero]
  ring

/-- The recurrence of the figure-eight knot, of order three. -/
theorem isKnotRecurrence_figureEight :
    IsKnotRecurrence Knot.figureEight figureEightRecurrence := by
  obtain ⟨f, hf, -⟩ := existsUnique_isSymmetricColouredHomfly_figureEight
  refine ⟨f, hf, ?_⟩
  rw [eq_figureEightSeq hf, figureEightRecurrence_eq]
  exact isMinimalRecurrence_figureEightPoly.neg

/-- At `q = 1` the recurrences of the two knots are their `Q`-deformed A-polynomials, with the
square of `M` for the inner variable. -/
theorem exists_isQDeformedAPolynomial :
    (∃ f A, IsSymmetricColouredHomfly Knot.rightTrefoil f ∧ IsQDeformedAPolynomial f A ∧
      recurrenceOperator (LaurentPolynomial.T 1 : ℤ[T;T⁻¹]) 1 trefoilRecurrence =
        A.map (Polynomial.expand ℤ[T;T⁻¹] 2 : Polynomial ℤ[T;T⁻¹] →+* Polynomial ℤ[T;T⁻¹])) ∧
    ∃ f A, IsSymmetricColouredHomfly Knot.figureEight f ∧ IsQDeformedAPolynomial f A ∧
      recurrenceOperator (LaurentPolynomial.T 1 : ℤ[T;T⁻¹]) 1 (-figureEightRecurrence) =
        A.map (Polynomial.expand ℤ[T;T⁻¹] 2 : Polynomial ℤ[T;T⁻¹] →+* Polynomial ℤ[T;T⁻¹]) := by
  obtain ⟨f, hf, -⟩ := existsUnique_isSymmetricColouredHomfly_rightTrefoil
  obtain ⟨g, hg, -⟩ := existsUnique_isSymmetricColouredHomfly_figureEight
  refine ⟨⟨f, trefoilA, hf, eq_trefoilSeq hf ▸ isQDeformedAPolynomial_trefoilSeq, ?_⟩,
    g, figureEightA, hg, eq_figureEightSeq hg ▸ isQDeformedAPolynomial_figureEightSeq, ?_⟩
  · rw [trefoilRecurrence_eq, recurrenceOperator_trefoilPoly, trefoilA]
  · rw [figureEightRecurrence_eq, neg_neg, recurrenceOperator_figureEightPoly, figureEightOp_one,
      figureEightA, figureEightCubic]

/-! ### Other sequences -/

/-- Everything is a recurrence of the zero sequence, and `1` is the minimal one. -/
theorem isMinimalRecurrence_zero_iff : IsMinimalRecurrence 0 P ↔ P = 1 ∨ P = -1 :=
  isMinimalRecurrence_iff ⟨isRecursion_iff.2 fun n => by simp [opValue, Polynomial.sum_def],
    fun _ _ _ => by simp, fun _ _ _ _ => by simp, fun d hd => by
      simpa using (isUnit_of_dvd_one hd).map (constantCoeff (R := ℤ) (σ := Fin 4))⟩

/-- A sequence with `f (n + 1) = q ^ n f n`. -/
theorem isMinimalRecurrence_choose :
    IsMinimalRecurrence (fun n => (AQField.q : AQField) ^ n.choose 2) (X 0 - X 1) := by
  refine isMinimalRecurrence_of_linear (c₀ := -X 0) (c₁ := 1) ?_ ?_ (fun n => ?_)
    isRelPrime_one_right
  · simpa using Set.infinite_univ
  · simp only [map_sub, finSuccEquiv_X_zero, finSuccEquiv_X_one, map_neg, map_one]
    ring
  · simp [coeffHom, Nat.choose_succ_succ', pow_add]

/-- A sequence with `q ^ n f (n + 1) = f n`: the multiplication comes after the shift. -/
theorem isMinimalRecurrence_inv_choose :
    IsMinimalRecurrence (fun n => ((AQField.q : AQField) ^ n.choose 2)⁻¹) (X 1 * X 0 - 1) := by
  refine isMinimalRecurrence_of_linear (c₀ := -1) (c₁ := X 0) ?_ ?_ (fun n => ?_)
    (IsRelPrime.neg_left isRelPrime_one_left)
  · simpa using Set.infinite_univ
  · simp only [map_sub, map_mul, finSuccEquiv_X_zero, finSuccEquiv_X_one, map_neg, map_one]
    ring
  · have hq := AQField.q.ne_zero
    simp [coeffHom, Nat.choose_succ_succ', pow_add]
    field_simp
    simp

/-- A sequence with `f (n + 1) = a f n`: the variable `x` is `a`. -/
theorem isMinimalRecurrence_pow :
    IsMinimalRecurrence (fun n => (AQField.a : AQField) ^ n) (X 0 - X 2) := by
  refine isMinimalRecurrence_of_linear (c₀ := -X 1) (c₁ := 1) ?_ ?_ (fun n => ?_)
    isRelPrime_one_right
  · simpa using Set.infinite_univ
  · simp only [map_sub, finSuccEquiv_X_zero, finSuccEquiv_X_two, map_neg, map_one]
    ring
  · simp [coeffHom, pow_succ']

/-- The least degree in `L` comes before the least total degree: the sequence `q ^ (2 n) - 1` also
has the recurrence `(L - 1) (L - q ^ 2)`, of smaller total degree. -/
theorem isMinimalRecurrence_sub_one :
    IsMinimalRecurrence (fun n => (AQField.q : AQField) ^ (2 * n) - 1)
      ((X 1 ^ 2 - 1) * X 0 - (X 3 ^ 2 * X 1 ^ 2 - 1)) ∧
    IsRecurrence (fun n => (AQField.q : AQField) ^ (2 * n) - 1)
      ((X 0 - 1) * (X 0 - X 3 ^ 2)) := by
  constructor
  · refine isMinimalRecurrence_of_linear (c₀ := -(X 2 ^ 2 * X 0 ^ 2 - 1)) (c₁ := X 0 ^ 2 - 1) ?_ ?_
      (fun n => ?_) fun r h0 h1 => ?_
    · refine Set.infinite_of_injective_forall_mem (f := Nat.succ) Nat.succ_injective fun n h => ?_
      have := pow_q_injective (a₁ := 2 * (n + 1)) (a₂ := 0) (by simpa [sub_eq_zero] using h)
      omega
    · simp only [map_sub, map_mul, map_pow, finSuccEquiv_X_zero, finSuccEquiv_X_one,
        finSuccEquiv_X_three, map_neg, map_one]
      ring
    · simp [coeffHom]
      ring
    · have h2 : r ∣ 1 - X 2 ^ 2 :=
        (dvd_add (h1.mul_left (X 2 ^ 2)) h0).trans (dvd_of_eq (by ring))
      have h3 := map_dvd (finSuccEquiv ℤ 2) h2
      have h4 := map_dvd (finSuccEquiv ℤ 2) h1
      rw [map_sub, map_one, map_pow, finSuccEquiv_X_two, ← map_one Polynomial.C, ← map_pow,
        ← map_sub] at h3
      have h5 : (1 - X 1 ^ 2 : MvPolynomial (Fin 2) ℤ) ≠ 0 := fun h => by
        simpa using congrArg (eval 0) h
      have h6 := (Polynomial.natDegree_le_of_dvd h3 (Polynomial.C_ne_zero.2 h5)).trans
        (Polynomial.natDegree_C _).le
      rw [Polynomial.eq_C_of_natDegree_le_zero h6, Polynomial.C_dvd_iff_dvd_coeff] at h4
      rw [← MulEquiv.isUnit_map (finSuccEquiv ℤ 2), Polynomial.eq_C_of_natDegree_le_zero h6]
      refine Polynomial.isUnit_C.2 (isUnit_of_dvd_one ?_)
      simpa [finSuccEquiv_X_zero, Polynomial.coeff_one] using h4 2
  · refine isRecursion_iff.2 fun n => ?_
    have e : recurrenceOperator (AQField.a : AQField) AQField.q ((X 0 - 1) * (X 0 - X 3 ^ 2)) =
        Polynomial.C (Polynomial.C ((AQField.q : AQField) ^ 2)) +
          Polynomial.C (Polynomial.C (-(1 + (AQField.q : AQField) ^ 2))) * Polynomial.X +
          Polynomial.C 1 * Polynomial.X ^ 2 := by
      rw [recurrenceOperator, ← coe_eval₂Hom]
      simp
      ring
    rw [e, opValue_quadratic]
    simp
    ring

/-- A sequence without a recurrence: it is `1` at the squares and `0` elsewhere. -/
theorem not_isMinimalRecurrence_isSquare :
    ¬ IsMinimalRecurrence (fun n => if IsSquare n then 1 else 0) P := by
  intro h
  set α := recurrenceOperator (AQField.a : AQField) AQField.q P
  have hα : α.leadingCoeff ≠ 0 :=
    Polynomial.leadingCoeff_ne_zero.2 (recurrenceOperator_ne_zero h.ne_zero)
  refine hα (Polynomial.eq_zero_of_infinite_isRoot _ (Set.infinite_of_injective_forall_mem
    (f := fun k => (AQField.q : AQField) ^ ((k + α.natDegree + 1) ^ 2 - α.natDegree)) ?_ ?_))
  · refine pow_q_injective.comp (StrictMono.injective fun k l hkl => ?_)
    have : k + α.natDegree + 1 < l + α.natDegree + 1 := by omega
    have := Nat.pow_lt_pow_left this two_ne_zero
    have := Nat.le_self_pow two_ne_zero (k + α.natDegree + 1)
    omega
  · intro k
    set m := (k + α.natDegree + 1) ^ 2 - α.natDegree with hm
    have h1 : m + α.natDegree = (k + α.natDegree + 1) ^ 2 :=
      Nat.sub_add_cancel (by have := Nat.le_self_pow two_ne_zero (k + α.natDegree + 1); omega)
    have h2 : opValue (AQField.q : AQField) _ m α = 0 := isRecursion_iff.1 h.isRecurrence m
    rw [opValue, Polynomial.sum_over_range _ (by simp), Finset.sum_eq_single α.natDegree] at h2
    · simpa [h1, IsSquare.sq] using h2
    · intro i hi hne
      have hi' : i < α.natDegree := by have := Finset.mem_range.1 hi; omega
      rw [if_neg, smul_zero]
      rintro ⟨r, hr⟩
      have h3 : r < k + α.natDegree + 1 := by nlinarith
      have h4 : k + α.natDegree < r := by nlinarith
      omega
    · simp

end Published2.SymmetricHomflySanity.MinimalRecurrence
