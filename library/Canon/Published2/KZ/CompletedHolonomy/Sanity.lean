import Canon.KZ.Holonomy.Sanity
import Canon.Lemmas.Links2.KZ.CompletedHolonomy
import Canon.Published2.KZ.CompletedHolonomy

/-!
# Tests for the holonomy on the completed group algebra of loops

There is exactly one extension of the holonomy. Two points that turn round each other once give a
series that begins with one chord.
-/

namespace Published2.KZ.CompletedHolonomyTests

open ChordDiagram.DrinfeldKohnoLieAlgebra Group.GroupAlgebraCompletion

/-- There is exactly one extension of the holonomy to the completed group algebra of loops. -/
theorem existsUnique {n : ℕ} (p : TopCat.configurationSpace (Fin n) ℂ) :
    ∃! φ : Group.GroupAlgebraCompletion ℂ
        (FundamentalGroup (TopCat.configurationSpace (Fin n) ℂ) p)ᵐᵒᵖ →ₐ[ℂ]
      GradedCompletion (envelopingPart ℂ n), IsCompletedHolonomy φ :=
  existsUnique_isCompletedHolonomy p

/-- A homomorphism is the extension if it respects the filtrations and has the holonomy of piecewise
smooth loops as values. -/
theorem isCompletedHolonomy_iff {n : ℕ} {p : TopCat.configurationSpace (Fin n) ℂ}
    {φ : Group.GroupAlgebraCompletion ℂ
        (FundamentalGroup (TopCat.configurationSpace (Fin n) ℂ) p)ᵐᵒᵖ →ₐ[ℂ]
      GradedCompletion (envelopingPart ℂ n)} : IsCompletedHolonomy φ ↔
      (∀ m, ∀ x ∈ filtration ℂ _ m, φ x ∈ GradedCompletion.degreeGE (envelopingPart ℂ n) m) ∧
      ∀ γ : Path p p, _root_.KZ.IsPiecewiseSmooth (fun t => (γ.extend t).1) 0 1 →
        φ (of ℂ _ (.single (.op (.fromPath (.mk γ))) 1)) =
          _root_.KZ.holonomySeries n fun t => (γ.extend t).1 :=
  KZ.isCompletedHolonomy_iff

/-- If the second of two points turns once round the first, then the term of degree one of the value
is the chord between the two strands. -/
theorem exists_component_one_turn {p : TopCat.configurationSpace (Fin 2) ℂ} (γ : Path p p)
    (hγ : ∀ t, (γ t).1 = ![0, Complex.exp (2 * Real.pi * Complex.I * t)]) :
    ∃ φ : Group.GroupAlgebraCompletion ℂ
        (FundamentalGroup (TopCat.configurationSpace (Fin 2) ℂ) p)ᵐᵒᵖ →ₐ[ℂ]
      GradedCompletion (envelopingPart ℂ 2), IsCompletedHolonomy φ ∧
        GradedCompletion.component (envelopingPart ℂ 2) 1
            (φ (of ℂ _ (.single (.op (.fromPath (.mk γ))) 1))) =
          UniversalEnvelopingAlgebra.ι ℂ (gen ℂ (0 : Fin 2) 1 (by decide)) := by
  obtain ⟨φ, hφ, -⟩ := existsUnique_isCompletedHolonomy p
  refine ⟨φ, hφ, ?_⟩
  have h : Set.EqOn (fun t => (γ.extend t).1) _root_.KZ.HolonomySanity.circle (Set.Icc 0 1) :=
    fun t ht => (congrArg Subtype.val (γ.extend_apply ht)).trans (hγ ⟨t, ht⟩)
  have hs : ContDiff ℝ (↑(⊤ : ℕ∞)) _root_.KZ.HolonomySanity.circle := by
    refine contDiff_pi.2 fun i => ?_
    fin_cases i
    · exact contDiff_const
    · exact (contDiff_const.mul Complex.ofRealCLM.contDiff).cexp
  have hv (c : ℝ → Fin 2 → ℂ) : GradedCompletion.component (envelopingPart ℂ 2) 1
      (_root_.KZ.holonomySeries 2 c) =
      _root_.KZ.seriesTerm (_root_.KZ.pullbackCoeff 2 c) (_root_.KZ.pairGen 2) 0 1 1 := by
    rw [GradedCompletion.component_apply]
    exact PowerSeries.coeff_mk 1 (_root_.KZ.seriesTerm (_root_.KZ.pullbackCoeff 2 c)
      (_root_.KZ.pairGen 2) 0 1)
  have hp (q) (t) (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
      _root_.KZ.pullbackCoeff 2 (fun t => (γ.extend t).1) q t =
        _root_.KZ.pullbackCoeff 2 _root_.KZ.HolonomySanity.circle q t := by
    have hd := (h.eventuallyEq_of_mem (Icc_mem_nhds ht.1 ht.2)).deriv_eq
    simp only [_root_.KZ.pullbackCoeff, hd]
    rw [show (γ.extend t).1 = _ from h (Set.Ioo_subset_Icc_self ht)]
  rw [(KZ.isCompletedHolonomy_iff.1 hφ).2 γ ⟨1, ![0, 1], ?_, rfl, rfl, fun i => ?_⟩,
    ← _root_.KZ.HolonomySanity.component_one_circle, hv, hv]
  · exact Finset.sum_congr rfl fun w _ => congrArg (· • _) <|
      intervalIntegral.integral_congr_Ioo_of_le zero_le_one fun t ht => congrArg (1 * ·) (hp _ t ht)
  · exact Fin.monotone_iff_le_succ.2 fun i => by fin_cases i; exact zero_le_one
  · fin_cases i
    exact hs.contDiffOn.congr h

end Published2.KZ.CompletedHolonomyTests
