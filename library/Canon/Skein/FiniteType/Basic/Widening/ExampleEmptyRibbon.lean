import Canon.Skein.FiniteType.Basic


noncomputable section

open Set
open scoped Manifold ContDiff

variable {E₃ H₃ : Type*} [NormedAddCommGroup E₃] [NormedSpace ℝ E₃] [FiniteDimensional ℝ E₃]
  [TopologicalSpace H₃] {𝓜 : ModelWithCorners ℝ E₃ H₃}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H₃ M] [IsManifold 𝓜 ∞ M]
  [SecondCountableTopology M] [Fact (Module.finrank ℝ E₃ = 3)]

namespace FramedLinkClass.EmptyRibbonExample

open Classical in
def emptyRibbonIndicator (X : Type*) [TopologicalSpace X] : FramedLinkClass X → ℂ :=
  Quot.lift (fun L : FramedLink X => if L.ribbon = ∅ then 1 else 0) fun L L' ⟨φ, _, h⟩ => by
    simp only [← h, image_eq_empty]

theorem topPoint_mem :
    (⟨(0, 0, 1 / 2), by constructor <;> simp only [Prod.le_def] <;> norm_num⟩ : SkeinCube) ∈
      Kauffman.crossingRibbon ∩ SkeinCube.mirrorCrossingRibbon := by
  simp only [mem_inter_iff, SkeinCube.mirrorCrossingRibbon, Kauffman.crossingRibbon,
    mem_preimage, mem_ofPred_eq, SkeinCube.reflect, ContinuousMap.coe_mk]
  norm_num

theorem resolution_ribbon_nonempty {o : ManifoldOrientation 𝓜 M} {n : ℕ}
    (K : SingularFramedLink o (n + 1)) (ε : Fin (n + 1) → Bool) :
    (K.resolution ε).ribbon.Nonempty := by
  obtain ⟨p, hp⟩ : ∃ p : SkeinCube, p ∈ Kauffman.crossingRibbon ∩ SkeinCube.mirrorCrossingRibbon :=
    ⟨_, topPoint_mem⟩
  have hq : p ∈ K.ball 0 ⁻¹' (K.resolution ε).ribbon := by
    rw [K.preimage_resolution ε 0]
    split_ifs
    exacts [hp.1, hp.2]
  exact ⟨_, hq⟩

theorem vassilievFiltration_one_le_ker (o : ManifoldOrientation 𝓜 M) :
    vassilievFiltration o (0 + 1) ≤
      LinearMap.ker (Finsupp.linearCombination ℂ (emptyRibbonIndicator M)) := by
  rw [vassilievFiltration, Submodule.span_le]
  rintro _ ⟨K, d, rfl⟩
  rw [SetLike.mem_coe, LinearMap.mem_ker, SingularFramedLink.combination, map_sum]
  refine Finset.sum_eq_zero fun ε _ => ?_
  rw [Finsupp.linearCombination_single]
  have h : emptyRibbonIndicator M (Quot.mk _ (K.resolution ε)) = 0 :=
    if_neg (resolution_ribbon_nonempty K ε).ne_empty
  rw [h, smul_zero]

def flatAnnulusLink : FramedLink (ℝ × ℝ × ℝ) where
  ι := Unit
  toFun _ := ⟨fun x => ((2 + (x.2.1 : ℝ)) * (x.1 : ℂ).re, (2 + (x.2.1 : ℝ)) * (x.1 : ℂ).im,
    (x.2.2 : ℝ)), by fun_prop⟩
  injective := by
    rintro ⟨⟨⟩, θ, s, u⟩ ⟨⟨⟩, θ', s', u'⟩ h
    simp only [ContinuousMap.coe_mk, Prod.mk.injEq] at h
    obtain ⟨h1, h2, h3⟩ := h
    have hs0 : (0 : ℝ) ≤ s := s.2.1
    have hs0' : (0 : ℝ) ≤ s' := s'.2.1
    have hc : (Complex.ofReal (2 + (s : ℝ))) * (θ : ℂ) =
        (Complex.ofReal (2 + (s' : ℝ))) * (θ' : ℂ) := by
      apply Complex.ext
      · simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
        exact h1
      · simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
        exact h2
    have hn := congrArg (‖·‖) hc
    simp only [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real] at hn
    rw [Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg (by linarith)] at hn
    have hss : s = s' := Subtype.ext (by linarith)
    subst hss
    have hθ : (θ : ℂ) = θ' :=
      mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (by linarith)) hc
    rw [Circle.ext hθ, Subtype.ext h3]

theorem emptyRibbonIndicator_empty_ne_flatAnnulus :
    emptyRibbonIndicator (ℝ × ℝ × ℝ) (Quot.mk _ (FramedLink.empty _)) = 1 ∧
      emptyRibbonIndicator (ℝ × ℝ × ℝ) (Quot.mk _ flatAnnulusLink) = 0 := by
  refine ⟨if_pos ?_, if_neg ?_⟩
  · ext x
    simp only [FramedLink.ribbon, mem_ofPred_eq, mem_empty_iff_false, iff_false]
    rintro ⟨k, -⟩
    cases k
  · exact Nonempty.ne_empty ⟨_, (), 1, 0, rfl⟩

end FramedLinkClass.EmptyRibbonExample
