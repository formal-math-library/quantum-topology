/-
Tests for the screens of points that run together.
-/
import Canon.Jacobi.KnotCompactification
import Canon.Published3.Jacobi.UnitScreen

/-!
# Tests for `Canon.Published3.Jacobi.UnitScreen`

* two opposite vectors with squares of norms `1/2` are a normalised representative; vectors with
  another sum, another total square or a value outside `A` are none;
* the screen of points of `A` is such a representative exactly when they are not all equal;
* two tuples have one screen exactly when they differ by a translation and a positive dilation;
* a normalised representative is its own screen;
* the screen of two points on a line; one point has no screen;
* for points of `ℝ⁴` it is the direction used in the compactification `Jacobi.knotBlowupMap`.
-/

noncomputable section

namespace Published3.UnitScreenSanity

variable {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {A : Finset ι} {p q u : ι → E}

theorem centroid_eq (hA : A.Nonempty) (p : ι → E) :
    A.centroid ℝ p = (A.card : ℝ)⁻¹ • ∑ i ∈ A, p i := by
  rw [Finset.centroid_def, Finset.affineCombination_eq_linear_combination _ _ _
    (Finset.sum_centroidWeights_eq_one_of_nonempty ℝ A hA), Finset.smul_sum]
  rfl

theorem sum_sub_centroid (A : Finset ι) (p : ι → E) :
    ∑ i ∈ A, (p i - A.centroid ℝ p) = 0 := by
  rcases A.eq_empty_or_nonempty with rfl | hA
  · simp
  have h : (A.card : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hA.card_ne_zero
  rw [Finset.sum_sub_distrib, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ, centroid_eq hA,
    smul_smul, mul_inv_cancel₀ h, one_smul, sub_self]

theorem unitScreen_of_mem {i : ι} (hi : i ∈ A) : unitScreen A p i =
    (Real.sqrt (∑ j ∈ A, ‖p j - A.centroid ℝ p‖ ^ 2))⁻¹ • (p i - A.centroid ℝ p) :=
  Set.indicator_of_mem (Finset.mem_coe.2 hi) _

theorem unitScreen_of_notMem {i : ι} (hi : i ∉ A) : unitScreen A p i = 0 :=
  Set.indicator_of_notMem (fun h => hi (Finset.mem_coe.1 h)) _

theorem centroid_of_forall_eq {a : E} (hA : A.Nonempty) (h : ∀ i ∈ A, p i = a) :
    A.centroid ℝ p = a := by
  rw [centroid_eq hA, Finset.sum_congr rfl h, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ,
    smul_smul, inv_mul_cancel₀ (Nat.cast_ne_zero.2 hA.card_ne_zero), one_smul]

theorem size_pos (h : ∃ i ∈ A, ∃ j ∈ A, p i ≠ p j) :
    0 < ∑ j ∈ A, ‖p j - A.centroid ℝ p‖ ^ 2 := by
  obtain ⟨i, hi, j, hj, hij⟩ := h
  refine (Finset.sum_nonneg fun _ _ => sq_nonneg _).lt_of_ne fun h0 => hij ?_
  have h := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).1 h0.symm
  have hz : ∀ k ∈ A, p k = A.centroid ℝ p := fun k hk =>
    sub_eq_zero.1 (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (h k hk)))
  rw [hz i hi, hz j hj]

/-- Property: the screen of the points of `A` is a normalised representative exactly when the
points are not all equal. -/
theorem isUnitScreen_unitScreen_iff :
    IsUnitScreen A (unitScreen A p) ↔ ∃ i ∈ A, ∃ j ∈ A, p i ≠ p j := by
  constructor
  · intro ⟨_, _, h⟩
    by_contra! hp
    rcases A.eq_empty_or_nonempty with rfl | hA
    · simp at h
    obtain ⟨k, hk⟩ := hA
    have hb := centroid_of_forall_eq ⟨k, hk⟩ (fun i hi => hp i hi k hk)
    refine one_ne_zero (h.symm.trans (Finset.sum_eq_zero fun i hi => ?_))
    rw [unitScreen_of_mem hi, hb, hp i hi k hk, sub_self, smul_zero, norm_zero, zero_pow two_ne_zero]
  · intro h
    have h0 := size_pos h
    refine ⟨fun i hi => unitScreen_of_notMem hi, ?_, ?_⟩
    · rw [Finset.sum_congr rfl fun i hi => unitScreen_of_mem hi, ← Finset.smul_sum,
        sum_sub_centroid, smul_zero]
    · rw [Finset.sum_congr rfl fun i hi => by rw [unitScreen_of_mem hi, norm_smul, mul_pow],
        ← Finset.mul_sum, norm_inv, Real.norm_of_nonneg (Real.sqrt_nonneg _), inv_pow,
        Real.sq_sqrt h0.le, inv_mul_cancel₀ h0.ne']

/-- Property: two tuples of points, each not constant on `A`, have the same screen exactly when a
translation and a positive dilation take one to the other. -/
theorem unitScreen_eq_iff (hp : ∃ i ∈ A, ∃ j ∈ A, p i ≠ p j) (hq : ∃ i ∈ A, ∃ j ∈ A, q i ≠ q j) :
    unitScreen A p = unitScreen A q ↔ ∃ r : ℝ, 0 < r ∧ ∃ a : E, ∀ i ∈ A, q i = a + r • p i := by
  have hA : A.Nonempty := ⟨_, hp.choose_spec.1⟩
  have hp0 := Real.sqrt_pos.2 (size_pos hp)
  have hq0 := Real.sqrt_pos.2 (size_pos hq)
  constructor
  · intro h
    refine ⟨_, div_pos hq0 hp0, A.centroid ℝ q - (Real.sqrt (∑ j ∈ A, ‖q j - A.centroid ℝ q‖ ^ 2) /
      Real.sqrt (∑ j ∈ A, ‖p j - A.centroid ℝ p‖ ^ 2)) • A.centroid ℝ p, fun i hi => ?_⟩
    have hi' := congrFun h i
    rw [unitScreen_of_mem hi, unitScreen_of_mem hi] at hi'
    have hi'' := congrArg (fun x => Real.sqrt (∑ j ∈ A, ‖q j - A.centroid ℝ q‖ ^ 2) • x) hi'
    simp only [smul_smul, mul_inv_cancel₀ hq0.ne', one_smul, ← div_eq_mul_inv] at hi''
    rw [sub_add, ← smul_sub, ← neg_sub (p i), smul_neg, sub_neg_eq_add, hi'', add_sub_cancel]
  · rintro ⟨r, hr, a, h⟩
    have hb : A.centroid ℝ q = a + r • A.centroid ℝ p := by
      rw [centroid_eq hA, centroid_eq hA, Finset.sum_congr rfl h, Finset.sum_add_distrib,
        Finset.sum_const, ← Finset.smul_sum, smul_add, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
        inv_mul_cancel₀ (Nat.cast_ne_zero.2 hA.card_ne_zero), one_smul, smul_comm]
    have hd : ∀ i ∈ A, q i - A.centroid ℝ q = r • (p i - A.centroid ℝ p) := fun i hi => by
      rw [h i hi, hb, add_sub_add_left_eq_sub, smul_sub]
    have hs : Real.sqrt (∑ j ∈ A, ‖q j - A.centroid ℝ q‖ ^ 2) =
        r * Real.sqrt (∑ j ∈ A, ‖p j - A.centroid ℝ p‖ ^ 2) := by
      rw [Finset.sum_congr rfl fun i hi => by rw [hd i hi, norm_smul, mul_pow], ← Finset.mul_sum,
        Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg r), Real.norm_of_nonneg hr.le]
    funext i
    by_cases hi : i ∈ A
    · rw [unitScreen_of_mem hi, unitScreen_of_mem hi, hs, hd i hi, smul_smul, mul_inv,
        mul_comm r⁻¹, mul_assoc, inv_mul_cancel₀ hr.ne', mul_one]
    · rw [unitScreen_of_notMem hi, unitScreen_of_notMem hi]

/-- Property: a normalised representative is the screen of its own vectors. -/
theorem unitScreen_of_isUnitScreen (h : IsUnitScreen A u) : unitScreen A u = u := by
  obtain ⟨h0, h1, h2⟩ := h
  have hA : A.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    rintro rfl
    simp at h2
  have hb : A.centroid ℝ u = 0 := by rw [centroid_eq hA, h1, smul_zero]
  funext i
  by_cases hi : i ∈ A
  · rw [unitScreen_of_mem hi, hb]
    simp [h2]
  · rw [unitScreen_of_notMem hi, h0 i hi]

/-- Property: every tuple that is not constant on `A` is a translate of a positive multiple of
exactly one normalised representative. -/
theorem existsUnique_isUnitScreen (hp : ∃ i ∈ A, ∃ j ∈ A, p i ≠ p j) :
    ∃! u : ι → E, IsUnitScreen A u ∧
      ∃ r : ℝ, 0 < r ∧ ∃ a : E, ∀ i ∈ A, p i = a + r • u i := by
  have h1 := isUnitScreen_unitScreen_iff.2 hp
  have h2 : ∀ {v : ι → E}, IsUnitScreen A v → ∃ i ∈ A, ∃ j ∈ A, v i ≠ v j := fun {v} hv =>
    isUnitScreen_unitScreen_iff.1 (by rwa [unitScreen_of_isUnitScreen hv])
  refine ⟨unitScreen A p, ⟨h1, (unitScreen_eq_iff (h2 h1) hp).1 (unitScreen_of_isUnitScreen h1)⟩,
    fun v ⟨hv, hr⟩ => ?_⟩
  rw [← unitScreen_of_isUnitScreen hv, (unitScreen_eq_iff (h2 hv) hp).2 hr]

/-- Example: two opposite numbers with squares `1/2` are a normalised representative. -/
theorem isUnitScreen_pair :
    IsUnitScreen Finset.univ ![-(Real.sqrt 2)⁻¹, (Real.sqrt 2)⁻¹] := by
  refine ⟨fun i hi => absurd (Finset.mem_univ i) hi, by simp, ?_⟩
  simp
  norm_num

/-- Non-example: `-1` and `1` have sum zero and sum of squares two. -/
theorem not_isUnitScreen_large : ¬ IsUnitScreen Finset.univ ![(-1 : ℝ), 1] := by
  rintro ⟨_, _, h⟩
  norm_num at h

/-- Non-example: `0` and `1` have sum of squares one and sum one. -/
theorem not_isUnitScreen_shifted : ¬ IsUnitScreen Finset.univ ![(0 : ℝ), 1] := by
  rintro ⟨_, h, _⟩
  norm_num at h

/-- Non-example: a point outside `A` has the vector zero. -/
theorem not_isUnitScreen_outside :
    ¬ IsUnitScreen {0, 1} ![-(Real.sqrt 2)⁻¹, (Real.sqrt 2)⁻¹, 1] := fun h => by
  simpa using h.1 2 (by decide)

/-- Value: the screen of the points `3` and `7` of the line is `(-1/√2, 1/√2)`. -/
theorem unitScreen_line : unitScreen Finset.univ ![(3 : ℝ), 7] =
    ![-(Real.sqrt 2)⁻¹, (Real.sqrt 2)⁻¹] := by
  rw [← unitScreen_of_isUnitScreen isUnitScreen_pair, eq_comm]
  have h : 0 < Real.sqrt 2 := Real.sqrt_pos.2 two_pos
  refine (unitScreen_eq_iff ⟨0, by simp, 1, by simp, ?_⟩ ⟨0, by simp, 1, by simp, ?_⟩).2
    ⟨2 * Real.sqrt 2, by positivity, 5, fun i _ => ?_⟩
  · have := inv_pos.2 h
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    linarith
  · norm_num
  · have h2 : 2 * Real.sqrt 2 * (Real.sqrt 2)⁻¹ = 2 := mul_inv_cancel_right₀ h.ne' 2
    fin_cases i
    · change (3 : ℝ) = 5 + 2 * Real.sqrt 2 * -(Real.sqrt 2)⁻¹
      rw [mul_neg, h2]
      norm_num
    · change (7 : ℝ) = 5 + 2 * Real.sqrt 2 * (Real.sqrt 2)⁻¹
      rw [h2]
      norm_num

/-- Non-example: turning the order of two points round gives the opposite screen. -/
theorem unitScreen_line_reversed :
    unitScreen Finset.univ ![(7 : ℝ), 3] ≠ unitScreen Finset.univ ![(3 : ℝ), 7] := fun h => by
  obtain ⟨r, hr, a, h⟩ := (unitScreen_eq_iff ⟨0, by simp, 1, by simp, by norm_num⟩
    ⟨0, by simp, 1, by simp, by norm_num⟩).1 h
  have h0 := h 0 (Finset.mem_univ _)
  have h1 := h 1 (Finset.mem_univ _)
  simp at h0 h1
  linarith

/-- Degenerate case: one point alone, and equal points, get the zero tuple. -/
theorem unitScreen_of_forall_eq {a : E} (h : ∀ i ∈ A, p i = a) : unitScreen A p = 0 := by
  funext i
  by_cases hi : i ∈ A
  · rw [unitScreen_of_mem hi, centroid_of_forall_eq ⟨i, hi⟩ h, h i hi, sub_self, smul_zero]
    rfl
  · exact unitScreen_of_notMem hi

/-- Property: in `ℝ⁴` it is the direction of a diagonal used in the compactified configuration
space of a diagram on a knot. -/
theorem diagonalDirection_eq (A : Finset ι) (p : ι → EuclideanSpace ℝ (Fin 4)) :
    Jacobi.diagonalDirection A p = unitScreen A p := by
  funext i
  by_cases hi : i ∈ A
  · rw [unitScreen_of_mem hi, centroid_eq ⟨i, hi⟩]
    exact if_pos hi
  · rw [unitScreen_of_notMem hi]
    exact if_neg hi

end Published3.UnitScreenSanity

end
