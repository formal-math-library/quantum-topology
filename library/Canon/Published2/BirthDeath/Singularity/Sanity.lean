import Canon.Lemmas.Links2.Morse.BirthDeathNormalForm
import Canon.Lemmas.Links2.Morse.Line
import Canon.Lemmas.Links2.Morse.NormalForm
import Canon.Published2.BirthDeath.Elementary
import Canon.Published2.BirthDeath.Singularity

/-!
# Tests for birth–death singularities

The standard function has a birth–death singularity at the origin, and so has the middle function of
an elementary path of death.  A critical point is a birth–death singularity exactly if the kernel of
the Hessian is a line along which the third derivative does not vanish; so the functions `x²` and
`x⁴` have none.  The index is the index of the Hessian.  The normal form of
`Manifold.IsBirthDeathPoint`, which has the cube in the last coordinate, gives the same points.
-/

namespace Published2.BirthDeath.SingularitySanity

open Set
open scoped Manifold ContDiff

/-- The standard function with the parameter `0`. -/
theorem isSingularity_unfolding {n m : ℕ} (h : m ≤ n) :
    IsSingularity (𝓡 (n + 1)) (unfolding n m 0) 0 m :=
  ⟨n, (Diffeomorph.refl (𝓡 (n + 1)) _ ∞).toPartialDiffeomorph, h, mem_univ _, rfl, fun x _ => by
    simp [unfolding, Diffeomorph.toPartialDiffeomorph]⟩

/-- On the line the first two derivatives vanish at a birth–death singularity and the third one does
not. -/
theorem iteratedDeriv_ne_zero {f : ℝ → ℝ} {x : ℝ} {m : ℕ} (hf : ContDiff ℝ 3 f)
    (h : IsSingularity 𝓘(ℝ, ℝ) f x m) :
    deriv f x = 0 ∧ iteratedDeriv 2 f x = 0 ∧ iteratedDeriv 3 f x ≠ 0 := by
  obtain ⟨h1, v, hv, h2, h3⟩ := h.exists_ker_eq_span
  simp only [extChartAt_model_space_eq_id, PartialEquiv.refl_coe, PartialEquiv.refl_symm, id,
    Morse.iteratedDeriv_three_line hf] at h3
  refine ⟨(Morse.isCriticalPoint_real_iff.1 h1).2, ?_, right_ne_zero_of_mul h3⟩
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  exact (Morse.ker_chartHessian_real_eq_span_iff f x hv).1 h2

/-- The function `x⁴` has a critical point that is too degenerate. -/
theorem not_isSingularity_quartic (m : ℕ) : ¬ IsSingularity 𝓘(ℝ, ℝ) (fun x => x ^ 4) 0 m :=
  fun h => (iteratedDeriv_ne_zero (by fun_prop) h).2.2 (by simp)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {f : M → ℝ} {p : M}

/-- The function in which the two critical points of an elementary path of death meet. -/
theorem exists_isSingularity {n k : ℕ} {a b : ℝ} {F : ℝ → M → ℝ}
    (h : IsElementaryDeath I n k a b F) : ∃ p, IsSingularity I (F 0) p k := by
  obtain ⟨hk, ha, hb, -, φ, ψ, h0, -, -, h1⟩ := h
  exact ⟨φ.symm 0, n, φ, hk, φ.symm.map_source h0, φ.right_inv h0,
    (h1 0 ⟨ha.le, hb.le⟩).2.1⟩

/-- The index of the singularity is the index of the Hessian, so that it is unique. -/
theorem morseIndexB_eq {m : ℕ} (h : IsSingularity I f p m) : Manifold.morseIndexB I f p = m :=
  h.morseIndexB_eq

variable [FiniteDimensional ℝ E]

/-- The normal form with the cube in the last coordinate gives the same points. -/
theorem isSingularity_iff_isBirthDeathPoint {m : ℕ} :
    IsSingularity I f p m ↔ Manifold.IsBirthDeathPoint I f p m :=
  BirthDeath.isSingularity_iff_isBirthDeathPoint

/-- The kernel of the Hessian is a line, along which the third derivative does not vanish. -/
theorem exists_ker_eq_span {m : ℕ} (h : IsSingularity I f p m) :
    Manifold.IsCriticalPoint I f p ∧ ∃ v : E, v ≠ 0 ∧
      LinearMap.ker (Manifold.chartHessianB I f p : E →ₗ[ℝ] E →L[ℝ] ℝ) = ℝ ∙ v ∧
      iteratedDeriv 3 (fun r : ℝ => f ((extChartAt I p).symm (extChartAt I p p + r • v))) 0 ≠ 0 :=
  h.exists_ker_eq_span

/-- A smooth function has a birth–death singularity of the index `m` at an interior point exactly if
the point is critical, the kernel of the Hessian is a line along which the third derivative does not
vanish, and the Hessian has the index `m`. -/
theorem isSingularity_iff (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (hp : I.IsInteriorPoint p) {m : ℕ} :
    IsSingularity I f p m ↔
      Manifold.IsCriticalPoint I f p ∧ Manifold.morseIndexB I f p = m ∧ ∃ v : E, v ≠ 0 ∧
        LinearMap.ker (Manifold.chartHessianB I f p : E →ₗ[ℝ] E →L[ℝ] ℝ) = ℝ ∙ v ∧
        iteratedDeriv 3
          (fun r : ℝ => f ((extChartAt I p).symm (extChartAt I p p + r • v))) 0 ≠ 0 :=
  BirthDeath.isSingularity_iff (.of_forall fun y => hf y) hp

/-- A non-degenerate critical point is no birth–death singularity. -/
theorem not_isNondegenerateCriticalPointB {m : ℕ} (h : IsSingularity I f p m) :
    ¬ Manifold.IsNondegenerateCriticalPointB I f p := fun h1 => by
  obtain ⟨-, v, hv, h2, -⟩ := h.exists_ker_eq_span
  obtain ⟨w, hw⟩ := h1.2.2 v hv
  have h3 : v ∈ ℝ ∙ v := Submodule.mem_span_singleton_self v
  rw [← h2] at h3
  exact hw (DFunLike.congr_fun h3 w)

end Published2.BirthDeath.SingularitySanity
