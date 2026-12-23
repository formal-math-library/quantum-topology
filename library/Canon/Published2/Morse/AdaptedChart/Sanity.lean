import Canon.Published2.Morse.AdaptedChart
import Canon.Published2.Morse.GradientLike.Sanity
import Canon.Lemmas.Export.Manifold.DiagonalQuadratic
import Canon.Lemmas.Manifold.MorseInvariance

/-!
# Tests of charts adapted to a critical point

* A Morse chart is adapted, with the same index.
* The centre of an adapted chart of a smooth function is a non-degenerate critical point whose
  index is that of the chart.
* The coordinate of the line is adapted to `x² + x³`, with index zero, and is no Morse chart of this
  function.
* The coordinate `2x` of the line is not adapted to `x²`: its scale is wrong.
-/

namespace Published2.Morse.AdaptedChartTest

open Set Filter Manifold
open scoped Manifold ContDiff Topology

open Export.Manifold.DiagQuadratic

/-- The signs of the standard form of index `k`. -/
private def sign (n k : ℕ) (i : Fin n) : ℝ := if (i : ℕ) < k then -1 else 1

private theorem sum_sign {n k : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    (∑ i : Fin n, if (i : ℕ) < k then -v i ^ 2 else v i ^ 2) = quad (sign n k) v := by
  rw [quad_apply]
  exact Finset.sum_congr rfl fun i _ => by simp only [sign]; split <;> ring

private theorem fderiv_fderiv_quad {n k : ℕ} (x v : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (fderiv ℝ (quad (sign n k))) x v v = 2 * quad (sign n k) v := by
  rw [show quad (sign n k) = fun v => form (sign n k) v v from rfl,
    SecondDerivative.fderiv_fderiv_bilin_self]
  simp only [add_apply, ContinuousLinearMap.flip_apply]
  ring

section Charts

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {n k : ℕ} {p : M} {φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))} {f : M → ℝ}

/-- A Morse chart is adapted, with the same index. -/
theorem isAdaptedChart_of_isMorseChart [FiniteDimensional ℝ E] (h : IsMorseChart I f p k φ) :
    IsAdaptedChart I f p k φ := by
  refine ⟨h.toIsCentredChart, h.index_le,
    (GradientLikeSanity.isNondegenerateCriticalPointB h).2.1, fun v => ?_⟩
  have h0 : (0 : EuclideanSpace ℝ (Fin n)) ∈ φ.target := by
    rw [← h.apply_eq_zero]
    exact φ.map_source h.mem_source
  have e : f ∘ φ.symm =ᶠ[𝓝 0] fun v => f p + quad (sign n k) v := by
    filter_upwards [φ.open_target.mem_nhds h0] with y hy
    rw [← sum_sign, Function.comp_apply, h.apply_eq _ (φ.map_target hy), φ.right_inv hy]
  rw [sum_sign, ← fderiv_fderiv_quad 0 v, e.fderiv.fderiv_eq,
    show fderiv ℝ (fun v => f p + quad (sign n k) v) = fderiv ℝ (quad (sign n k)) from
      funext fun v => fderiv_const_add _]

end Charts

section Index

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] {k : ℕ} {p : M}
  {φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))} {f : M → ℝ}

private theorem isLocalDiffeomorphAt_symm (h : IsCentredChart (𝓡 n) p φ) :
    IsLocalDiffeomorphAt (𝓡 n) (𝓡 n) ∞ φ.symm 0 ∧ φ.symm 0 = p := by
  have h0 : (0 : EuclideanSpace ℝ (Fin n)) ∈ φ.target := by
    rw [← h.apply_eq_zero]
    exact φ.map_source h.mem_source
  refine ⟨PartialDiffeomorph.isLocalDiffeomorphAt (𝓡 n) (𝓡 n) ∞
    ⟨φ.symm.toPartialEquiv, φ.open_target, φ.open_source, h.contMDiffOn_symm, h.contMDiffOn⟩ h0, ?_⟩
  rw [← h.apply_eq_zero, φ.left_inv h.mem_source]

private theorem hessian_self (h : IsAdaptedChart (𝓡 n) f p k φ)
    (v : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (fderiv ℝ (f ∘ φ.symm)) 0 v v = fderiv ℝ (fderiv ℝ (quad (sign n k))) 0 v v := by
  rw [h.hessian_apply, sum_sign, fderiv_fderiv_quad]

private theorem morseIndexB_quad_sign (hk : k ≤ n) :
    morseIndexB (𝓡 n) (quad (sign n k)) 0 = k := by
  rw [morseIndexB_quad]
  have : {i | sign n k i < 0} = {i : Fin n | (i : ℕ) < k} := by
    ext i
    simp only [sign, mem_ofPred_eq]
    split_ifs with h <;> simp [h]
  rw [this, Set.ncard_eq_toFinset_card']
  simp [Fin.card_filter_val_lt, hk]

/-- The index of an adapted chart of a smooth function is the index of the function at the centre of
the chart. -/
theorem morseIndexB_eq (h : IsAdaptedChart (𝓡 n) f p k φ) (hf : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ f) :
    morseIndexB (𝓡 n) f p = k := by
  obtain ⟨hφ, hp⟩ := isLocalDiffeomorphAt_symm h.toIsCentredChart
  have h1 : morseIndexB (𝓡 n) (f ∘ φ.symm) 0 = morseIndexB (𝓡 n) f (φ.symm 0) :=
    morseIndex_comp_of_isLocalDiffeomorphAt hφ hf.contMDiffAt (hp.symm ▸ h.isCriticalPoint)
      BoundarylessManifold.isInteriorPoint BoundarylessManifold.isInteriorPoint
  rw [hp] at h1
  rw [← h1, morseIndex_eq_sigNeg_fderiv]
  refine (congrArg sigNeg (QuadraticMap.ext fun v => ?_)).trans
    ((morseIndex_eq_sigNeg_fderiv (quad (sign n k)) 0).symm.trans
      (morseIndexB_quad_sign h.index_le))
  exact hessian_self h v

/-- The centre of an adapted chart of a smooth function is a non-degenerate critical point. -/
theorem isNondegenerateCriticalPointB (h : IsAdaptedChart (𝓡 n) f p k φ)
    (hf : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ f) : IsNondegenerateCriticalPointB (𝓡 n) f p := by
  obtain ⟨hφ, hp⟩ := isLocalDiffeomorphAt_symm h.toIsCentredChart
  have hg : ContDiffAt ℝ ∞ (f ∘ φ.symm) 0 :=
    (hf.contMDiffAt.comp (0 : EuclideanSpace ℝ (Fin n)) hφ.contMDiffAt).contDiffAt
  have hs : IsSymmSndFDerivAt ℝ (f ∘ φ.symm) 0 :=
    hg.isSymmSndFDerivAt (by
      rw [minSmoothness_of_isRCLikeNormedField]
      norm_cast)
  have hcrit : IsCriticalPoint (𝓡 n) f (φ.symm 0) := hp.symm ▸ h.isCriticalPoint
  rw [← hp]
  refine (isNondegenerateCriticalPoint_iff_comp_of_isLocalDiffeomorphAt hφ
    (Eventually.of_forall fun _ => hf.contMDiffAt)).2
    ⟨(isCriticalPoint_iff_comp_of_isLocalDiffeomorphAt hφ hcrit.1).1 hcrit, fun u hu => ?_⟩
  obtain ⟨i, hi⟩ : ∃ i, u i ≠ 0 := by
    by_contra! h
    exact hu (by ext i; simpa using h i)
  by_contra! hv
  set B := fderiv ℝ (fderiv ℝ (f ∘ φ.symm)) 0 with hB
  set e : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single i 1 with he
  have h1 : B (u + e) (u + e) - B u u - B e e = 0 := by
    have h2 : B e u = 0 := (hs e u).trans (hv e)
    simp [hv, h2]
  rw [hB, hessian_self h, hessian_self h, hessian_self h, fderiv_fderiv_quad, fderiv_fderiv_quad,
    fderiv_fderiv_quad] at h1
  have h3 : quad (sign n k) (u + e) - quad (sign n k) u - quad (sign n k) e =
      2 * (sign n k i * u i) := by
    simp only [quad, map_add, add_apply, form_apply, he]
    simp
    ring
  have h4 : sign n k i ≠ 0 := by
    rw [sign]
    split <;> simp
  exact mul_ne_zero h4 hi (by linarith)

end Index

section Line

/-- The function `x² + x³` on the line. -/
private def cubic (x : EuclideanSpace ℝ (Fin 1)) : ℝ := x 0 ^ 2 + x 0 ^ 3

private theorem hasFDerivAt_cubic (x : EuclideanSpace ℝ (Fin 1)) :
    HasFDerivAt cubic ((2 * x 0 + 3 * x 0 ^ 2) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)) x := by
  have h : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 1) => x 0)
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).hasFDerivAt
  refine ((h.pow 2).add (h.pow 3)).congr_fderiv ?_
  ext v
  simp
  ring

private theorem hasFDerivAt_fderiv_cubic :
    HasFDerivAt (fderiv ℝ cubic) ((2 : ℝ) • (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).smulRight
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1))) 0 := by
  have h : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 1) => x 0)
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)) 0 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).hasFDerivAt
  rw [show fderiv ℝ cubic = fun x => (2 * x 0 + 3 * x 0 ^ 2) •
    EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1) from funext fun x => (hasFDerivAt_cubic x).fderiv]
  have h2 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 1) => 2 * x 0 + 3 * x 0 ^ 2)
      ((2 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)) 0 := by
    refine ((h.const_mul 2).add ((h.pow 2).const_mul 3)).congr_fderiv ?_
    ext v
    simp
  refine (h2.smul_const (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1))).congr_fderiv ?_
  ext v w
  simp [mul_assoc]

/-- The coordinate of the line is adapted to the function `x² + x³`, with index zero. -/
theorem isAdaptedChart_cubic : IsAdaptedChart (𝓡 1) (fun x : EuclideanSpace ℝ (Fin 1) =>
    x 0 ^ 2 + x 0 ^ 3) 0 0 (OpenPartialHomeomorph.refl _) where
  contMDiffOn := contMDiffOn_id
  contMDiffOn_symm := contMDiffOn_id
  mem_source := mem_univ _
  apply_eq_zero := rfl
  index_le := zero_le_one
  isCriticalPoint := by
    refine isCriticalPoint_iff_fderiv.2 ⟨(hasFDerivAt_cubic 0).differentiableAt, ?_⟩
    refine (hasFDerivAt_cubic 0).fderiv.trans ?_
    simp
  hessian_apply v := by
    have h : fderiv ℝ (fderiv ℝ cubic) 0 v v = 2 * v 0 ^ 2 := by
      rw [hasFDerivAt_fderiv_cubic.fderiv]
      simp
      ring
    refine h.trans ?_
    simp

/-- The coordinate of the line is no Morse chart of the function `x² + x³`. -/
theorem not_isMorseChart_cubic : ¬ IsMorseChart (𝓡 1) (fun x : EuclideanSpace ℝ (Fin 1) =>
    x 0 ^ 2 + x 0 ^ 3) 0 0 (OpenPartialHomeomorph.refl _) := by
  intro h
  have h1 := h.apply_eq (EuclideanSpace.single 0 1) (mem_univ _)
  simp at h1

/-- The coordinate `2x` of the line is not adapted to the function `x²`. -/
theorem not_isAdaptedChart_double (k : ℕ) : ¬ IsAdaptedChart (𝓡 1)
    (fun x : EuclideanSpace ℝ (Fin 1) => x 0 ^ 2) 0 k
    (Homeomorph.smulOfNeZero (2 : ℝ) two_ne_zero).toOpenPartialHomeomorph := by
  intro h
  have h1 := h.hessian_apply (EuclideanSpace.single 0 1)
  have e : (fun x : EuclideanSpace ℝ (Fin 1) => x 0 ^ 2) ∘
      (Homeomorph.smulOfNeZero (2 : ℝ) two_ne_zero).toOpenPartialHomeomorph.symm =
      fun v : EuclideanSpace ℝ (Fin 1) => form (fun _ => (1 / 4 : ℝ)) v v := by
    funext v
    rw [form_apply]
    change ((2 : ℝ)⁻¹ • v) 0 ^ 2 = _
    simp
    ring
  rw [e, SecondDerivative.fderiv_fderiv_bilin_self] at h1
  simp only [add_apply, ContinuousLinearMap.flip_apply, form_apply] at h1
  by_cases hk : k = 0
  · subst hk
    norm_num at h1
  · have hk' : 0 < k := Nat.pos_of_ne_zero hk
    norm_num [hk'] at h1

end Line

end Published2.Morse.AdaptedChartTest
