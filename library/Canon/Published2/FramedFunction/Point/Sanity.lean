import Canon.Lemmas.Links2.FramedFunction.Coordinates
import Canon.Lemmas.Links2.FramedFunction.Frame
import Canon.Lemmas.Links2.Morse.BirthDeathNormalForm
import Canon.Manifold.Morse.Sanity
import Canon.Published2.FramedFunction.Point

/-!
# Tests for framed critical points

On the line the maximum of `-x²` is framed by a unit vector, the minimum of `x²` by the empty frame
and the inflection point of `x³` by the vectors that point upwards; the minimum of `x⁴` has no
frame. Every non-degenerate critical point and every birth–death singularity has one. A frame is
linearly independent, its length is the index or one more, and it may be read in any coordinates.
The vectors of a `Manifold.FramedFunction` are such frames, at a birth–death singularity with one
more vector.
-/

namespace Published2.FramedFunction.PointSanity

open scoped Manifold ContDiff

/-- The maximum of `-x²` is framed by the two unit vectors. -/
theorem isFramedMorsePoint_neg_sq_iff (v : Fin 1 → ℝ) :
    IsFramedMorsePoint 𝓘(ℝ, ℝ) (fun x : ℝ => -x ^ 2) 0 v ↔ v 0 = 1 ∨ v 0 = -1 := by
  have h1 : deriv (fun x : ℝ => -x ^ 2) = fun x => -(2 * x) := by
    ext x
    simp
  have h2 (u w : ℝ) :
      Manifold.chartHessianB 𝓘(ℝ, ℝ) (fun x : ℝ => -x ^ 2) 0 u w = u * w * -2 := by
    rw [Morse.chartHessian_real, h1]
    simp
  unfold IsFramedMorsePoint
  rw [Morse.isNondegenerateCriticalPointB_real_iff, Manifold.morseIndex_eq_finrank_of_neg
    BoundarylessManifold.isInteriorPoint fun u hu => by
      rw [h2]
      nlinarith [mul_self_pos.2 hu]]
  simp [h1, h2, Fin.forall_fin_one, mul_self_eq_one_iff]

/-- The minimum of `x²` is framed by the empty frame. -/
theorem isFramedMorsePoint_sq (v : Fin 0 → ℝ) :
    IsFramedMorsePoint 𝓘(ℝ, ℝ) (fun x : ℝ => x ^ 2) 0 v := by
  have h1 : deriv (fun x : ℝ => x ^ 2) = fun x => 2 * x := by
    ext x
    simp
  refine ⟨Morse.isNondegenerateCriticalPointB_real_iff.2 ⟨by fun_prop, by simp, by simp [h1]⟩,
    Manifold.morseIndex_eq_zero_of_nonneg fun u => ?_, fun i => i.elim0⟩
  rw [Morse.chartHessian_real, h1]
  simp [mul_self_nonneg]

/-- The inflection point of `x³` is framed by the vectors that point upwards. -/
theorem isFramedBirthDeathPoint_cube_iff (v : Fin 1 → ℝ) :
    IsFramedBirthDeathPoint 𝓘(ℝ, ℝ) (fun x : ℝ => x ^ 3) 0 v ↔ 0 < v 0 := by
  have h1 : BirthDeath.IsSingularity 𝓘(ℝ, ℝ) (fun x : ℝ => x ^ 3) 0 0 :=
    ⟨0, ((ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ).symm.trans
      (EuclideanSpace.equiv (Fin 1) ℝ).symm).toDiffeomorph.toPartialDiffeomorph, le_rfl,
      Set.mem_univ _, by ext; simp [Diffeomorph.toPartialDiffeomorph], fun x _ => by
        simp [BirthDeath.unfolding, Diffeomorph.toPartialDiffeomorph]⟩
  have h2 : deriv (fun x : ℝ => x ^ 3) = fun x => 3 * x ^ 2 := by
    ext x
    simp
  have h3 (u w : ℝ) : Manifold.chartHessianB 𝓘(ℝ, ℝ) (fun x : ℝ => x ^ 3) 0 u w = 0 := by
    rw [Morse.chartHessian_real, h2]
    simp
  have h4 (w : ℝ) : thirdDerivative 𝓘(ℝ, ℝ) (fun x : ℝ => x ^ 3) 0 w = 6 * w ^ 3 := by
    rw [thirdDerivative_real (by fun_prop)]
    simp [mul_comm]
  have h5 : 0 < v 0 ^ 3 ↔ 0 < v 0 := Odd.pow_pos_iff (by decide)
  unfold IsFramedBirthDeathPoint
  simp [h1, h3, h4, h5]

/-- A maximum on the line is a framed critical point with the same frames. -/
theorem isFramedPoint_neg_sq_iff (v : Fin 1 → ℝ) :
    IsFramedPoint 𝓘(ℝ, ℝ) (fun x : ℝ => -x ^ 2) 0 v ↔ v 0 = 1 ∨ v 0 = -1 := by
  refine (or_iff_left fun h => ?_).trans (isFramedMorsePoint_neg_sq_iff v)
  have h1 := h.2.2.2
  rw [thirdDerivative_real (by fun_prop)] at h1
  simp [iteratedDeriv_fun_neg] at h1

/-- So is an inflection point. -/
theorem isFramedPoint_cube_iff (v : Fin 1 → ℝ) :
    IsFramedPoint 𝓘(ℝ, ℝ) (fun x : ℝ => x ^ 3) 0 v ↔ 0 < v 0 := by
  refine (or_iff_right fun h => ?_).trans (isFramedBirthDeathPoint_cube_iff v)
  have h2 : deriv (fun x : ℝ => x ^ 3) = fun x => 3 * x ^ 2 := by
    ext x
    simp
  have h1 := (Morse.isNondegenerateCriticalPointB_real_iff.1 h.1).2.2
  simp [h2] at h1

/-- The minimum of `x⁴` has no frame. -/
theorem not_isFramedPoint_quartic {k : ℕ} (v : Fin k → ℝ) :
    ¬ IsFramedPoint 𝓘(ℝ, ℝ) (fun x : ℝ => x ^ 4) 0 v := by
  have h1 (v : Fin k → ℝ) : ¬ IsFramedMorsePoint 𝓘(ℝ, ℝ) (fun x : ℝ => x ^ 4) 0 v := fun h => by
    have h2 : deriv (fun x : ℝ => x ^ 4) = fun x => 4 * x ^ 3 := by
      ext x
      simp
    have h3 := (Morse.isNondegenerateCriticalPointB_real_iff.1 h.1).2.2
    simp [h2] at h3
  cases k with
  | zero => exact h1 v
  | succ k =>
    refine not_or.2 ⟨h1 v, fun h => ?_⟩
    have h2 := h.2.2.2
    rw [thirdDerivative_real (by fun_prop)] at h2
    simp at h2

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {f : M → ℝ} {p : M}

/-- Every non-degenerate critical point of a smooth function has a frame. -/
theorem exists_isFramedMorsePoint (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f)
    (h : Manifold.IsNondegenerateCriticalPointB I f p) :
    ∃ v : Fin (Manifold.morseIndexB I f p) → TangentSpace I p, IsFramedMorsePoint I f p v :=
  FramedFunction.exists_isFramedMorsePoint h hf.contMDiffAt

/-- Every birth–death singularity has a frame, which is longer by one vector than the index. -/
theorem exists_isFramedBirthDeathPoint {m : ℕ} (h : BirthDeath.IsSingularity I f p m) :
    ∃ v : Fin (m + 1) → TangentSpace I p, IsFramedBirthDeathPoint I f p v :=
  FramedFunction.exists_isFramedBirthDeathPoint h

variable {k l : ℕ}

/-- The vectors of a frame are linearly independent. -/
theorem linearIndependent {v : Fin k → E} (h : IsFramedPoint I f p v) : LinearIndependent ℝ v := by
  cases k with
  | zero => exact linearIndependent_empty_type
  | succ k => exact h.elim (fun h => linearIndependent_of_frame h.2.2) fun h => h.linearIndependent

/-- All frames of a critical point have one length. -/
theorem length_eq {v : Fin k → E} {w : Fin l → E} (hv : IsFramedPoint I f p v)
    (hw : IsFramedPoint I f p w) : k = l := by
  classical
  have h1 {k : ℕ} {v : Fin k → E} (h : IsFramedPoint I f p v) : k = Manifold.morseIndexB I f p +
      if Manifold.IsNondegenerateCriticalPointB I f p then 0 else 1 := by
    cases k with
    | zero => rw [if_pos h.1, h.2.1]
    | succ k =>
      rcases h with h | h
      · rw [if_pos h.1, h.2.1]
      · rw [h.1.morseIndexB_eq, if_neg fun h1 => ?_]
        obtain ⟨w, hw⟩ := h1.2.2 _ (h.linearIndependent.ne_zero (Fin.last k))
        exact hw (h.2.2.1 w)
  rw [h1 hv, h1 hw]

/-- At a birth–death singularity the last vector of a frame is unique up to a positive factor. -/
theorem exists_last_eq_smul {v : Fin (k + 1) → E} {w : Fin (k + 1) → E}
    (hv : IsFramedBirthDeathPoint I f p v) (hw : IsFramedBirthDeathPoint I f p w) :
    ∃ c : ℝ, 0 < c ∧ w (Fin.last k) = c • v (Fin.last k) := by
  obtain ⟨-, u, -, hu, -⟩ := hv.1.exists_ker_eq_span
  have h1 {v : Fin (k + 1) → E} (h : IsFramedBirthDeathPoint I f p v) :
      ∃ a : ℝ, a • u = v (Fin.last k) ∧ 0 < a ^ 3 * thirdDerivative I f p u := by
    have h2 : v (Fin.last k) ∈ ℝ ∙ u := hu ▸ ContinuousLinearMap.ext h.2.2.1
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 h2
    exact ⟨a, ha, by rw [← thirdDerivative_smul, ha]; exact h.2.2.2⟩
  obtain ⟨a, ha, h2⟩ := h1 hv
  obtain ⟨b, hb, h3⟩ := h1 hw
  have ha0 : a ≠ 0 := by
    rintro rfl
    simp at h2
  have h4 : 0 < b / a := by
    have h5 : 0 < (b / a) ^ 3 := by
      rw [div_pow, ← mul_div_mul_right _ _ (right_ne_zero_of_mul h2.ne')]
      exact div_pos h3 h2
    exact (Odd.pow_pos_iff (by decide)).1 h5
  exact ⟨b / a, h4, by rw [← ha, ← hb, smul_smul, div_mul_cancel₀ _ ha0]⟩

/-- A frame may be read in any coordinates. -/
theorem isFramedPoint_coord_iff {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {φ : PartialDiffeomorph I 𝓘(ℝ, V) M V ∞} {g : V → ℝ}
    (hg : ContDiff ℝ ∞ g) (hf : ∀ x ∈ φ.source, f x = g (φ x)) (hp : p ∈ φ.source)
    (v : Fin k → TangentSpace I p) :
    IsFramedPoint I f p v ↔
      IsFramedPoint 𝓘(ℝ, V) g (φ p) fun i => mfderiv I 𝓘(ℝ, V) φ p (v i) :=
  FramedFunction.isFramedPoint_coord_iff hp hf hg.contDiffAt v

section Frame

variable [I.Boundaryless] (F : Manifold.FramedFunction I M)
  (hr : ¬ Manifold.IsRegularPoint I 𝓘(ℝ) F.toFun p)

omit [IsManifold I ∞ M] [I.Boundaryless] in
/-- The values of the Hessian on the vectors of `Manifold.FramedFunction`. -/
theorem chartHessianB_frame (i j) :
    Manifold.chartHessianB I F.toFun p (F.frame p hr i) (F.frame p hr j) =
      if i = j then -2 else 0 := by
  rw [← F.hessian_frame p hr, Manifold.hessian, Manifold.chartHessianB,
    Manifold.writtenInExtChartAt_real]

omit [IsManifold I ∞ M] in
/-- The number of the vectors of `Manifold.FramedFunction`. -/
theorem morseIndexB_eq_morseIndex :
    Manifold.morseIndexB I F.toFun p = Manifold.morseIndex I F.toFun p := by
  have h : Manifold.secondDerivInChart I F.toFun p = Manifold.chartHessianB I F.toFun p := by
    simp only [Manifold.secondDerivInChart, Manifold.chartHessianB, I.range_eq_univ,
      fderivWithin_univ]
  rw [Manifold.morseIndex_eq_sSup_of_isInteriorPoint _ BoundarylessManifold.isInteriorPoint,
    Manifold.morseIndex, h]
  congr 1
  ext n
  exact ⟨fun h => h.2, fun h => ⟨h.elim fun V hV => hV.1 ▸ V.finrank_le, h⟩⟩

/-- The vectors of `Manifold.FramedFunction` frame its non-degenerate critical points. -/
theorem isFramedMorsePoint_frame (hp : Manifold.IsNondegenerateCriticalPointB I F.toFun p) :
    IsFramedMorsePoint I F.toFun p (F.frame p hr) :=
  ⟨hp, morseIndexB_eq_morseIndex F, chartHessianB_frame F hr⟩

/-- With one more vector they frame its birth–death singularities. -/
theorem exists_isFramedBirthDeathPoint_frame {m : ℕ}
    (hp : Manifold.IsBirthDeathPoint I F.toFun p m) :
    ∃ w, IsFramedBirthDeathPoint I F.toFun p (Fin.snoc (F.frame p hr) w :
      Fin (Manifold.morseIndex I F.toFun p + 1) → E) := by
  have hs := BirthDeath.isSingularity_iff_isBirthDeathPoint.2 hp
  obtain rfl : m = Manifold.morseIndex I F.toFun p :=
    hs.morseIndexB_eq.symm.trans (morseIndexB_eq_morseIndex F)
  obtain ⟨v, -, -, h1, h2⟩ := FramedFunction.exists_isFramedBirthDeathPoint hs
  have h3 := Fin.snoc_last (α := fun _ => E) (v (Fin.last _)) (F.frame p hr)
  have h4 := Fin.snoc_castSucc (α := fun _ => E) (v (Fin.last _)) (F.frame p hr)
  refine ⟨v (Fin.last _), hs, fun i j => ?_, fun w => ?_, ?_⟩
  · rw [h4, h4, chartHessianB_frame]
  · rw [h3, h1]
  · rwa [h3]

end Frame

/-- The first `m` unit vectors frame the critical point of `-x₁² - ⋯ - xₘ² + xₘ₊₁² + ⋯ + xₙ²`. -/
theorem isFramedMorsePoint_normalForm {n m : ℕ} (hm : m ≤ n) :
    IsFramedMorsePoint 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (fun x : EuclideanSpace ℝ (Fin n) =>
      0 - ∑ i : Fin n with i.1 < m, x i ^ 2 + ∑ i : Fin n with m ≤ i.1, x i ^ 2) 0
      fun i : Fin m => EuclideanSpace.single (i.castLE hm) (1 : ℝ) := by
  have h := Manifold.MorseSanity.morseIndex_normalForm hm 0
  refine ⟨h.1, h.2, fun i j => ?_⟩
  obtain ⟨ε, hε⟩ : ∃ ε : Fin n → ℝ, ∀ i, ε i = if i.1 < m then -1 else 1 := ⟨_, fun _ => rfl⟩
  let B : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
    ∑ i : Fin n, ε i • (EuclideanSpace.proj i).smulRight (EuclideanSpace.proj i)
  have hB (u v : EuclideanSpace ℝ (Fin n)) : B u v = ∑ i : Fin n, ε i * (u i * v i) := by
    simp [B, sum_apply]
  have hf : (fun x : EuclideanSpace ℝ (Fin n) =>
      0 - ∑ i : Fin n with i.1 < m, x i ^ 2 + ∑ i : Fin n with m ≤ i.1, x i ^ 2) =
        fun v => B v v := by
    funext x
    rw [hB, Finset.sum_filter, Finset.sum_filter, zero_sub, ← Finset.sum_neg_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : i.1 < m
    · simp [hε, hi, sq]
    · simp [hε, hi, not_lt.1 hi, sq]
  rw [hf, Manifold.chartHessian_eq_fderiv_fderiv, SecondDerivative.fderiv_fderiv_bilin_self]
  change B _ _ + B _ _ = _
  rw [hB, hB]
  by_cases h0 : i = j
  · subst h0
    simp [hε]
    norm_num
  · simp [h0, Ne.symm h0]

end Published2.FramedFunction.PointSanity
