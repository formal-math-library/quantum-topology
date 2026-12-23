import Canon.Lemmas.Links2.Morse.Line
import Canon.Lemmas.Links2.Morse.Path
import Canon.Published2.Morse.Path

/-!
# Tests for paths of Morse functions

To be joined by a path of Morse functions is an equivalence relation on the Morse functions.  A
generic path of functions without birth–death points is a path of Morse functions; the path
`x³ + (t - 1/2) x`, in which two critical points die, is not.
-/

namespace Published2.Morse.PathSanity

open Set
open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [FiniteDimensional ℝ E] [IsManifold I ∞ M] {f₀ f₁ f₂ : M → ℝ} {f g : ℝ → M → ℝ}

/-- The constant path at a function is a path of Morse functions exactly if the function is a Morse
function. -/
theorem isMorsePath_const_iff {f : M → ℝ} : IsMorsePath I f f (fun _ => f) ↔
    ContMDiff I 𝓘(ℝ, ℝ) ∞ f ∧ Manifold.AllCriticalPointsNondegenerate I f := by
  refine ⟨fun h => ⟨?_, h.nondegenerate 0 (by simp)⟩, fun h =>
    ⟨⟨(h.1.comp contMDiff_fst).contMDiffOn, rfl, rfl⟩, fun _ _ => h.2⟩⟩
  rw [← contMDiffOn_univ]
  exact h.isFunctionPath.1.comp (contMDiff_id.prodMk contMDiff_const).contMDiffOn
    fun x _ => ⟨mem_univ x, left_mem_Icc.2 zero_le_one⟩

/-- A path of Morse functions may be run backwards. -/
theorem isMorsePath_symm (h : IsMorsePath I f₀ f₁ f) : IsMorsePath I f₁ f₀ fun t => f (1 - t) := by
  have h1 (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : 1 - t ∈ Icc (0 : ℝ) 1 :=
    ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have h2 : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ fun t : ℝ => 1 - t :=
    (contDiff_const.sub contDiff_id).contMDiff
  refine ⟨⟨?_, by simp [h.isFunctionPath.2.2], by simp [h.isFunctionPath.2.1]⟩, fun t ht =>
    h.nondegenerate _ (h1 t ht)⟩
  exact h.isFunctionPath.1.comp (contMDiff_fst.prodMk (h2.comp contMDiff_snd)).contMDiffOn
    fun p hp => ⟨mem_univ _, h1 p.2 hp.2⟩

/-- Two paths of Morse functions with a common end may be joined. -/
theorem exists_isMorsePath_trans (h : IsMorsePath I f₀ f₁ f) (h' : IsMorsePath I f₁ f₂ g) :
    ∃ F, IsMorsePath I f₀ f₂ F :=
  (h.exists_trans h').imp fun _ => And.left

/-- The ends of a path of Morse functions are Morse functions. -/
theorem allCriticalPointsNondegenerate_ends (h : IsMorsePath I f₀ f₁ f) :
    Manifold.AllCriticalPointsNondegenerate I f₀ ∧ Manifold.AllCriticalPointsNondegenerate I f₁ :=
  ⟨h.isFunctionPath.2.1 ▸ h.nondegenerate 0 (by simp),
    h.isFunctionPath.2.2 ▸ h.nondegenerate 1 (by simp)⟩

/-- A generic path of functions in which no critical points are born or die is a path of Morse
functions. -/
theorem isMorsePath_of_isGenericMorsePath [T2Space M] [CompactSpace M] [BoundarylessManifold I M]
    (h : Manifold.IsGenericMorsePath I f₀ f₁ f)
    (h' : ∀ t, 0 < t → t < 1 → ¬ Manifold.IsBirthDeathTime I f t) : IsMorsePath I f₀ f₁ f := by
  obtain ⟨h0, h1, hf, T, -, hT, hT'⟩ := h
  refine ⟨hf, fun t ht => ?_⟩
  rcases ht.1.eq_or_lt with rfl | ht0
  · rwa [hf.2.1]
  rcases ht.2.eq_or_lt with rfl | ht1
  · rwa [hf.2.2]
  by_cases h2 : t ∈ T
  · exact ((hT' t h2).or.resolve_left (h' t ht0 ht1)).1
  · exact (hT t ht0 ht1 h2).1

/-- A path from `x²` to `2 x²`. -/
theorem isMorsePath_sq :
    IsMorsePath 𝓘(ℝ, ℝ) (fun x => x ^ 2) (fun x => 2 * x ^ 2) fun t x => (1 + t) * x ^ 2 := by
  refine ⟨⟨?_, by simp, by norm_num⟩, fun t ht x hx => ?_⟩
  · refine ContMDiff.contMDiffOn ?_
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod, contMDiff_iff_contDiff]
    fun_prop
  · have h1 : deriv (fun x : ℝ => (1 + t) * x ^ 2) = fun x => (1 + t) * (2 * x) := by
      funext x
      simp
    rw [isNondegenerateCriticalPointB_real_iff]
    refine ⟨by fun_prop, (isCriticalPoint_real_iff.1 hx).2, ?_⟩
    have : 1 + t ≠ 0 := by linarith [ht.1]
    simpa [h1] using this

/-- The constant path at `x²` does not lead to `2 x²`. -/
theorem not_isMorsePath_const :
    ¬ IsMorsePath 𝓘(ℝ, ℝ) (fun x => x ^ 2) (fun x => 2 * x ^ 2) fun _ x => x ^ 2 := fun h => by
  have := congrFun h.isFunctionPath.2.2 1
  norm_num at this

/-- The path in which the two critical points of `x³ - x / 2` cancel. -/
theorem not_isMorsePath_cubic (f₀ f₁ : ℝ → ℝ) :
    ¬ IsMorsePath 𝓘(ℝ, ℝ) f₀ f₁ fun t x => x ^ 3 + (t - 1 / 2) * x := fun h => by
  have h1 : (fun x : ℝ => x ^ 3 + (1 / 2 - 1 / 2) * x) = fun x => x ^ 3 := by simp
  have h2 : deriv (fun x : ℝ => x ^ 3) = fun x => 3 * x ^ 2 := by
    funext x
    simp
  have h3 := h.nondegenerate (1 / 2) (by norm_num) 0
  simp only [h1, isCriticalPoint_real_iff, isNondegenerateCriticalPointB_real_iff, h2] at h3
  simp at h3

end Published2.Morse.PathSanity
